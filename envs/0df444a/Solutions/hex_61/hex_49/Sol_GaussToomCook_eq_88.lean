-- Prove2me | solution 1 for GaussToomCook.eq_88
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:49:23.375692+00:00
-- url     : https://prove2.me/submissions/16b78c10-c51f-4a2f-9030-9a9462af461e

import Mathlib
import Definitions.hex_b8.hex_bc.Def_GaussToomCook_Nr
import Definitions.hex_b1.hex_ed.Def_GaussToomCook_Step
import Definitions.hex_16.hex_87.Def_GaussToomCook_lattice

open GaussToomCook Module

namespace P2M_61496e22

def gEquiv : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z.re, z.im]
  invFun f := ⟨f 0, f 1⟩
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv z := by simp
  right_inv f := by ext i; fin_cases i <;> simp

noncomputable def gBasis : Basis (Fin 2) ℤ GaussianInt := Basis.ofEquivFun gEquiv

lemma gBasis_repr (x : GaussianInt) (i : Fin 2) : gBasis.repr x i = ![x.re, x.im] i := by
  simp [gBasis, Basis.ofEquivFun_repr_apply, gEquiv]

lemma gBasis_zero : gBasis 0 = 1 := by
  rw [gBasis, Basis.coe_ofEquivFun]
  ext <;> simp [gEquiv]

lemma gBasis_one : gBasis 1 = (⟨0, 1⟩ : GaussianInt) := by
  rw [gBasis, Basis.coe_ofEquivFun]
  ext <;> simp [gEquiv]

lemma index_span (l : GaussianInt) (hl : l ≠ 0) :
    (AddMonoidHom.mulLeft l).range.index = Nr l := by
  have hinj : Function.Injective (AddMonoidHom.mulLeft l) := fun x y h => mul_left_cancel₀ hl h
  let eN : GaussianInt ≃ₗ[ℤ] (AddMonoidHom.mulLeft l).range :=
    (AddMonoidHom.ofInjective hinj).toIntLinearEquiv
  rw [AddSubgroup.index_eq_natAbs_det gBasis _ (gBasis.map eN)]
  have hcoe : ∀ i, ((gBasis.map eN) i : GaussianInt) = l * gBasis i := by
    intro i
    rw [Basis.map_apply]
    rfl
  simp only [hcoe]
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, gBasis_repr, gBasis_zero, gBasis_one]
  simp [Nr, Zsqrtd.norm_def]

lemma gen_mem {n : ℕ} (W : List (Fin n → ℂ)) (c : GaussianInt) {w : Fin n → ℂ} (hw : w ∈ W) :
    GaussianInt.toComplex c • w ∈ lattice W :=
  AddSubgroup.subset_closure ⟨c, w, hw, rfl⟩

lemma smul_mem_lattice {n : ℕ} (W : List (Fin n → ℂ)) (t : GaussianInt) {x : Fin n → ℂ}
    (hx : x ∈ lattice W) : GaussianInt.toComplex t • x ∈ lattice W := by
  unfold lattice at hx
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨c, w, hw, rfl⟩ := hy
    rw [smul_smul, ← map_mul]
    exact gen_mem W (t * c) hw
  | zero => rw [smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | neg y _ hy => rw [smul_neg]; exact neg_mem hy

lemma lattice_mono {n : ℕ} (W : List (Fin n → ℂ)) (w : Fin n → ℂ) :
    lattice W ≤ lattice (W ++ [w]) := by
  apply AddSubgroup.closure_mono
  rintro x ⟨c, w', hw', rfl⟩
  exact ⟨c, w', List.mem_append_left _ hw', rfl⟩

lemma decomp {n : ℕ} (W : List (Fin n → ℂ)) (w : Fin n → ℂ) {x : Fin n → ℂ}
    (hx : x ∈ lattice (W ++ [w])) :
    ∃ c : GaussianInt, x - GaussianInt.toComplex c • w ∈ lattice W := by
  unfold lattice at hx
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨c, w', hw', rfl⟩ := hy
    rcases List.mem_append.mp hw' with h | h
    · exact ⟨0, by simpa using gen_mem W c h⟩
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨c, by simpa using zero_mem (lattice W)⟩
  | zero => exact ⟨0, by simpa using zero_mem (lattice W)⟩
  | add y z _ _ hy hz =>
    obtain ⟨c1, h1⟩ := hy
    obtain ⟨c2, h2⟩ := hz
    refine ⟨c1 + c2, ?_⟩
    have : y + z - GaussianInt.toComplex (c1 + c2) • w =
        (y - GaussianInt.toComplex c1 • w) + (z - GaussianInt.toComplex c2 • w) := by
      rw [map_add, add_smul]; abel
    rw [this]; exact add_mem h1 h2
  | neg y _ hy =>
    obtain ⟨c, h⟩ := hy
    refine ⟨-c, ?_⟩
    have : -y - GaussianInt.toComplex (-c) • w = -(y - GaussianInt.toComplex c • w) := by
      rw [map_neg, neg_smul]; abel
    rw [this]; exact neg_mem h

lemma lin_spec {n : ℕ} {W : List (Fin n → ℂ)} {a b : ℕ} {l m : GaussianInt} {w : Fin n → ℂ}
    (hw : (Step.lin a b l m).apply W = some w) :
    ∃ v ∈ W, ∃ u ∈ W, w = GaussianInt.toComplex l • v + GaussianInt.toComplex m • u := by
  cases ha : W[a]? with
  | none => simp [Step.apply, ha] at hw
  | some v =>
    cases hb : W[b]? with
    | none => simp [Step.apply, ha, hb] at hw
    | some u =>
      simp only [Step.apply, ha, hb, Option.some.injEq] at hw
      exact ⟨v, List.mem_of_getElem? ha, u, List.mem_of_getElem? hb, hw.symm⟩

lemma div_spec {n : ℕ} {W : List (Fin n → ℂ)} {a : ℕ} {l : GaussianInt} {w : Fin n → ℂ}
    (hw : (Step.div a l).apply W = some w) :
    l ≠ 0 ∧ ∃ v ∈ W, w = (GaussianInt.toComplex l)⁻¹ • v := by
  by_cases hl : l = 0
  · simp [Step.apply, hl] at hw
  · refine ⟨hl, ?_⟩
    cases ha : W[a]? with
    | none => simp [Step.apply, hl, ha] at hw
    | some v =>
      simp only [Step.apply, hl, ha, if_false, Option.some.injEq] at hw
      exact ⟨v, List.mem_of_getElem? ha, hw.symm⟩

end P2M_61496e22

open P2M_61496e22

theorem solution {n : ℕ} (W : List (Fin n → ℂ)) (s : Step) (w : Fin n → ℂ) (hw : s.apply W = some w)
    (p : GaussianInt) (hp : Prime p) :
    lattice W ≤ lattice (W ++ [w]) ∧
    (∀ a b l m, s = Step.lin a b l m → lattice (W ++ [w]) = lattice W) ∧
    (∀ a l, s = Step.div a l → (lattice W).relIndex (lattice (W ++ [w])) ∣ Nr l) ∧
    (∀ a l, s = Step.div a l → ¬ p ∣ l → ∀ x ∈ lattice (W ++ [w]),
      ∃ t : GaussianInt, ¬ p ∣ t ∧ GaussianInt.toComplex t • x ∈ lattice W) := by
  refine ⟨lattice_mono W w, ?_, ?_, ?_⟩
  · rintro a b l m rfl
    obtain ⟨v, hv, u, hu, rfl⟩ := lin_spec hw
    refine le_antisymm ?_ (lattice_mono W _)
    apply AddSubgroup.closure_le _ |>.mpr
    rintro x ⟨c, w', hw', rfl⟩
    rcases List.mem_append.mp hw' with h | h
    · exact gen_mem W c h
    · rw [List.mem_singleton] at h
      subst h
      rw [smul_add, smul_smul, smul_smul, ← map_mul, ← map_mul]
      exact add_mem (gen_mem W _ hv) (gen_mem W _ hu)
  · rintro a l rfl
    obtain ⟨hl, v, hv, rfl⟩ := div_spec hw
    have hlC : GaussianInt.toComplex l ≠ 0 := by
      intro h
      apply hl
      apply GaussianInt.toComplex_injective
      rw [h, map_zero]
    set w := (GaussianInt.toComplex l)⁻¹ • v with hwdef
    have hwK : ∀ c : GaussianInt, GaussianInt.toComplex c • w ∈ lattice (W ++ [w]) := fun c =>
      gen_mem _ c (List.mem_append_right _ (List.mem_singleton_self _))
    let φ : GaussianInt →+ lattice (W ++ [w]) :=
      { toFun := fun c => ⟨GaussianInt.toComplex c • w, hwK c⟩
        map_zero' := by ext1; simp
        map_add' := by intro x y; ext1; simp [add_smul] }
    let ψ := (QuotientAddGroup.mk' ((lattice W).addSubgroupOf (lattice (W ++ [w])))).comp φ
    have hsurj : Function.Surjective ψ := by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H y =>
        obtain ⟨c, hc⟩ := decomp W w y.2
        refine ⟨c, ?_⟩
        simp only [ψ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
        rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
        have : ((-(φ c) + y : lattice (W ++ [w])) : Fin n → ℂ) = y - GaussianInt.toComplex c • w := by
          simp [φ, sub_eq_neg_add]
        rw [this]
        exact hc
    have hker : (AddMonoidHom.mulLeft l).range ≤ ψ.ker := by
      rintro _ ⟨z, rfl⟩
      rw [AddMonoidHom.mem_ker]
      simp only [ψ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      have : ((φ (l * z) : lattice (W ++ [w])) : Fin n → ℂ) = GaussianInt.toComplex z • v := by
        simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hwdef]
        rw [smul_smul, map_mul, mul_assoc, mul_comm (GaussianInt.toComplex z), ← mul_assoc,
          mul_inv_cancel₀ hlC, one_mul]
      change ((φ (l * z) : lattice (W ++ [w])) : Fin n → ℂ) ∈ lattice W
      rw [this]
      exact gen_mem W z hv
    have h1 : (lattice W).relIndex (lattice (W ++ [w])) = ψ.ker.index := by
      rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
        AddSubgroup.relIndex, AddSubgroup.index]
    rw [h1, ← index_span l hl]
    exact AddSubgroup.index_dvd_of_le hker
  · rintro a l rfl hpl x hx
    obtain ⟨hl, v, hv, rfl⟩ := div_spec hw
    have hlC : GaussianInt.toComplex l ≠ 0 := by
      intro h
      apply hl
      apply GaussianInt.toComplex_injective
      rw [h, map_zero]
    refine ⟨l, hpl, ?_⟩
    obtain ⟨c, hc⟩ := decomp W _ hx
    have : GaussianInt.toComplex l • x =
        GaussianInt.toComplex l • (x - GaussianInt.toComplex c • (GaussianInt.toComplex l)⁻¹ • v) +
          GaussianInt.toComplex c • v := by
      rw [smul_sub, smul_smul, smul_smul, mul_comm (GaussianInt.toComplex l), mul_assoc,
        mul_inv_cancel₀ hlC, mul_one, sub_add_cancel]
    rw [this]
    exact add_mem (smul_mem_lattice W l hc) (gen_mem W c hv)
