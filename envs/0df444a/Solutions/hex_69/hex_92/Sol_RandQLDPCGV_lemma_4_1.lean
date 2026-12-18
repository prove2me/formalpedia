-- Prove2me | solution 1 for RandQLDPCGV.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:55:52.105717+00:00
-- url     : https://prove2.me/submissions/8c4f5987-5354-42b6-99df-170998528636

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

open RandQLDPCGV
namespace P32

variable {p : ℕ}

lemma symp_apply {ι : Type*} [Fintype ι] (v w : QV p ι) :
    symp v w = ∑ i, ((v i).1 * (w i).2 - (v i).2 * (w i).1) := rfl

lemma symp_antisymm {ι : Type*} [Fintype ι] (v w : QV p ι) : symp v w = - symp w v := by
  rw [symp_apply, symp_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma symp_self {ι : Type*} [Fintype ι] (v : QV p ι) : symp v v = 0 := by
  rw [symp_apply]
  exact Finset.sum_eq_zero fun _ _ => by ring

lemma symp_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : QV p ι) (i : ι)
    (x : ZMod p × ZMod p) : symp v (Pi.single i x) = (v i).1 * x.2 - (v i).2 * x.1 := by
  rw [symp_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma symp_left {ι : Type*} [Fintype ι] (v : QV p ι) (hv : ∀ w, symp v w = 0) : v = 0 := by
  classical
  funext i
  have h1 := hv (Pi.single i (0, 1))
  have h2 := hv (Pi.single i (1, 0))
  rw [symp_single] at h1 h2
  simp only [mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
  ext
  · simpa using h1
  · simpa using h2

lemma symp_right {ι : Type*} [Fintype ι] (w : QV p ι) (hw : ∀ v, symp v w = 0) : w = 0 := by
  apply symp_left w
  intro v
  rw [symp_antisymm, hw v, neg_zero]

lemma mem_sympPerp {ι : Type*} [Fintype ι] (L : Submodule (ZMod p) (QV p ι)) (v : QV p ι) :
    v ∈ sympPerp L ↔ ∀ u ∈ L, symp u v = 0 := Iff.rfl

lemma symp_blocks {κ ν : Type*} [Fintype κ] [Fintype ν] (w z : QV p (κ × ν)) :
    symp w z = ∑ i, symp (block w i) (block z i) := by
  rw [symp_apply, Fintype.sum_prod_type]
  rfl

lemma block_Phi {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
    (φ : κ → (QV p μ →ₗ[ZMod p] QV p ν)) (u : QV p (κ × μ)) (i : κ) :
    block (PhiMap φ u) i = φ i (block u i) := by
  funext t
  simp [PhiMap, block, blockMap]
  rfl

lemma symplectic_injective {μ : Type*} [Fintype μ] (φ : QV p μ →ₗ[ZMod p] QV p μ)
    (hφ : IsSymplectic φ) : Function.Injective φ := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker] at hy
  apply symp_right y
  intro u
  rw [← hφ u y, hy, map_zero]

lemma symplectic_comp {μ : Type*} [Fintype μ] (φ ψ : QV p μ →ₗ[ZMod p] QV p μ)
    (hφ : IsSymplectic φ) (hψ : IsSymplectic ψ) : IsSymplectic (ψ ∘ₗ φ) := by
  intro u v
  simp only [LinearMap.comp_apply]
  rw [hψ, hφ]

/-- The symplectic transvection `x ↦ x + c ⟨w, x⟩ w`. -/
noncomputable def tv {μ : Type*} [Fintype μ] (w : QV p μ) (c : ZMod p) :
    QV p μ →ₗ[ZMod p] QV p μ :=
  LinearMap.id + (c • (symp w : QV p μ →ₗ[ZMod p] ZMod p)).smulRight w

lemma tv_apply {μ : Type*} [Fintype μ] (w : QV p μ) (c : ZMod p) (x : QV p μ) :
    tv w c x = x + (c * symp w x) • w := by
  simp [tv, LinearMap.smulRight_apply]

lemma tv_symplectic {μ : Type*} [Fintype μ] (w : QV p μ) (c : ZMod p) : IsSymplectic (tv w c) := by
  intro x y
  rw [tv_apply, tv_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [symp_self w, symp_antisymm x w]
  ring

/-- The symplectic group acts transitively on nonzero vectors. -/
lemma exists_symplectic {μ : Type*} [Fintype μ] [Fact p.Prime] (u v : QV p μ) (hu : u ≠ 0)
    (hv : v ≠ 0) : ∃ ψ : QV p μ →ₗ[ZMod p] QV p μ, IsSymplectic ψ ∧ ψ u = v := by
  -- one transvection when `⟨u, v⟩ ≠ 0`
  have one : ∀ a b : QV p μ, symp a b ≠ 0 →
      ∃ ψ : QV p μ →ₗ[ZMod p] QV p μ, IsSymplectic ψ ∧ ψ a = b := by
    intro a b hab
    refine ⟨tv (b - a) (-(symp a b)⁻¹), tv_symplectic _ _, ?_⟩
    rw [tv_apply]
    have e1 : symp (b - a) a = - symp a b := by
      rw [map_sub, LinearMap.sub_apply, symp_self, sub_zero, symp_antisymm]
    rw [e1]
    have e2 : -(symp a b)⁻¹ * -symp a b = 1 := by
      rw [neg_mul_neg, inv_mul_cancel₀ hab]
    rw [e2, one_smul]
    abel
  by_cases huv : symp u v = 0
  · -- go through an intermediate vector
    obtain ⟨x1, hx1⟩ : ∃ x, symp u x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hu (symp_left u h)
    obtain ⟨x2, hx2⟩ : ∃ x, symp v x ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (symp_left v h)
    obtain ⟨x, hux, hvx⟩ : ∃ x, symp u x ≠ 0 ∧ symp v x ≠ 0 := by
      by_cases h1 : symp v x1 = 0
      · by_cases h2 : symp u x2 = 0
        · refine ⟨x1 + x2, ?_, ?_⟩
          · rw [map_add, h2, add_zero]
            exact hx1
          · rw [map_add, h1, zero_add]
            exact hx2
        · exact ⟨x2, h2, hx2⟩
      · exact ⟨x1, hx1, h1⟩
    obtain ⟨ψ1, hψ1, h1⟩ := one u x hux
    have hxv : symp x v ≠ 0 := by
      rw [symp_antisymm]
      exact neg_ne_zero.mpr hvx
    obtain ⟨ψ2, hψ2, h2⟩ := one x v hxv
    refine ⟨ψ2 ∘ₗ ψ1, symplectic_comp ψ1 ψ2 hψ1 hψ2, ?_⟩
    simp [h1, h2]
  · exact one u v huv

end P32

/-- Lemma 4.1 (arXiv:2610.02648v1, p. 16): for `L ⩽ F_p^{2n_inn}` uniformly random isotropic of
dimension `n_inn − m` and `φ` a uniformly random symplectic isomorphism `F_p^{2m} → L^{⊥sym}/L`
(here: a uniformly random inner encoding `(L, φ)`), for all fixed nonzero `y ∈ F_p^{2m}` and
`z ∈ F_p^{2n_inn}`,
`Pr[z ∈ L + φ(y)] = p^{n_inn − m}/(p^{2n_inn} − 1) = p^{−(n_inn+m)}/(1 − p^{−2n_inn})`. -/
theorem solution {p : ℕ} [Fact p.Prime] {m ninn : ℕ} (hm : m ≤ ninn)
    (y : QV p (Fin m)) (hy : y ≠ 0) (z : QV p (Fin ninn)) (hz : z ≠ 0) :
    unifProb (innerEncodings p (Fin m) (Fin ninn)) (fun x => z - x.2 y ∈ x.1) =
        (p : ℝ) ^ (ninn - m) / ((p : ℝ) ^ (2 * ninn) - 1) ∧
      (p : ℝ) ^ (ninn - m) / ((p : ℝ) ^ (2 * ninn) - 1) =
        (p : ℝ) ^ (-((ninn + m : ℕ) : ℤ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℤ))) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hninn : 0 < ninn := by
    rcases Nat.eq_zero_or_pos ninn with h | h
    · exfalso
      apply hz
      funext i
      exact absurd i.isLt (by omega)
    · exact h
  have hden : (p : ℝ) ^ (2 * ninn) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) ^ (2 * ninn) := one_lt_pow₀ hp1 (by omega)
    linarith
  have halg : (p : ℝ) ^ (ninn - m) / ((p : ℝ) ^ (2 * ninn) - 1) =
      (p : ℝ) ^ (-((ninn + m : ℕ) : ℤ)) / (1 - (p : ℝ) ^ (-((2 * ninn : ℕ) : ℤ))) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have hpow : (p : ℝ) ^ (2 * ninn) = (p : ℝ) ^ (ninn - m) * (p : ℝ) ^ (ninn + m) := by
      rw [← pow_add]
      congr 1
      omega
    have hpne : (p : ℝ) ^ (2 * ninn) ≠ 0 := by positivity
    have hpne2 : (p : ℝ) ^ (ninn + m) ≠ 0 := by positivity
    have h1 : 1 - ((p : ℝ) ^ (2 * ninn))⁻¹ ≠ 0 := by
      have h2 : (1 : ℝ) < (p : ℝ) ^ (2 * ninn) := one_lt_pow₀ hp1 (by omega)
      have h3 : ((p : ℝ) ^ (2 * ninn))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
      linarith
    field_simp
    rw [hpow]
  refine ⟨?_, halg⟩
  haveI hfinS : Finite (Submodule (ZMod p) (QV p (Fin ninn))) :=
    Finite.of_injective (fun L : Submodule (ZMod p) (QV p (Fin ninn)) => (L : Set (QV p (Fin ninn))))
      SetLike.coe_injective
  haveI hfinL : Finite (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)) := Module.finite_of_finite (ZMod p)
  letI : Fintype (Submodule (ZMod p) (QV p (Fin ninn)) × (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn))) :=
    Fintype.ofFinite _
  set IE : Finset (Submodule (ZMod p) (QV p (Fin ninn)) × (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn))) :=
    Finset.univ.filter fun x => IsInnerEncoding x.1 x.2 with hIE
  set E : QV p (Fin ninn) → Finset (Submodule (ZMod p) (QV p (Fin ninn)) ×
      (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn))) :=
    fun w => IE.filter fun x => w - x.2 y ∈ x.1 with hE
  have hIEset : innerEncodings p (Fin m) (Fin ninn) = ↑IE := by
    ext x
    simp [innerEncodings, hIE]
  have hEset : {x | x ∈ innerEncodings p (Fin m) (Fin ninn) ∧ z - x.2 y ∈ x.1} = ↑(E z) := by
    ext x
    simp [innerEncodings, hE, hIE]
  unfold unifProb
  rw [hEset, hIEset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  -- transport of inner encodings by symplectic automorphisms
  have htrans : ∀ g : QV p (Fin ninn) →ₗ[ZMod p] QV p (Fin ninn), IsSymplectic g →
      ∀ (L : Submodule (ZMod p) (QV p (Fin ninn))) (φ : QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)),
      IsInnerEncoding L φ → IsInnerEncoding (L.map g) (g ∘ₗ φ) := by
    intro g hg L φ ⟨hiso, hdim, hsym, himg, hint⟩
    have hginj := P32.symplectic_injective g hg
    refine ⟨?_, ?_, fun u v => by simp only [LinearMap.comp_apply]; rw [hg, hsym], ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      rw [P32.mem_sympPerp]
      rintro _ ⟨v, hv, rfl⟩
      rw [hg]
      exact (P32.mem_sympPerp _ _).mp (hiso hu) v hv
    · rw [← hdim]
      congr 1
      exact (Submodule.equivMapOfInjective g hginj L).finrank_eq.symm
    · intro u
      rw [P32.mem_sympPerp]
      rintro _ ⟨v, hv, rfl⟩
      simp only [LinearMap.comp_apply]
      rw [hg]
      exact (P32.mem_sympPerp _ _).mp (himg u) v hv
    · intro u hu
      obtain ⟨v, hv, hEq⟩ := Submodule.mem_map.mp hu
      simp only [LinearMap.comp_apply] at hEq
      rw [hginj hEq] at hv
      exact hint u hv
  have hEle : ∀ w w' : QV p (Fin ninn), w ≠ 0 → w' ≠ 0 → (E w).card ≤ (E w').card := by
    intro w w' hw hw'
    obtain ⟨g, hg, hgw⟩ := P32.exists_symplectic w w' hw hw'
    have hginj := P32.symplectic_injective g hg
    apply Finset.card_le_card_of_injOn (fun x => (x.1.map g, g ∘ₗ x.2))
    · intro x hx
      simp only [hE, hIE, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at hx ⊢
      refine ⟨htrans g hg x.1 x.2 hx.1, ?_⟩
      simp only [LinearMap.comp_apply]
      rw [← hgw, ← map_sub]
      exact Submodule.mem_map_of_mem hx.2
    · intro x _ x' _ hxx'
      simp only [Prod.mk.injEq] at hxx'
      obtain ⟨h1, h2⟩ := hxx'
      have hL : x.1 = x'.1 := Submodule.map_injective_of_injective hginj h1
      have hφ : x.2 = x'.2 := by
        apply LinearMap.ext
        intro u
        exact hginj (LinearMap.congr_fun h2 u)
      exact Prod.ext hL hφ
  -- double counting
  set NZ : Finset (QV p (Fin ninn)) := Finset.univ.filter (· ≠ 0) with hNZ
  have hcardV : NZ.card = p ^ (2 * ninn) - 1 := by
    rw [hNZ, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    congr 1
    simp [QV, Fintype.card_fun, Fintype.card_prod, ZMod.card]
    ring
  have hfiber : ∀ x ∈ IE, (NZ.filter fun w => w - x.2 y ∈ x.1).card = p ^ (ninn - m) := by
    intro x hx
    simp only [hIE, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hiso, hdim, hsym, himg, hint⟩ := hx
    have h1 : (NZ.filter fun w => w - x.2 y ∈ x.1) = Finset.univ.filter fun w => w - x.2 y ∈ x.1 := by
      ext w
      simp only [hNZ, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rintro rfl
        apply hy
        apply hint
        have := x.1.neg_mem h
        simpa using this
    rw [h1]
    have h2 : (Finset.univ.filter fun w => w - x.2 y ∈ x.1).card =
        (Finset.univ.filter fun w => w ∈ x.1).card := by
      apply Finset.card_nbij' (fun w => w - x.2 y) (fun v => v + x.2 y)
      · intro w hw
        simpa using hw
      · intro v hv
        simpa using hv
      · intro w _
        simp
      · intro v _
        simp
    rw [h2]
    have h3 : (Finset.univ.filter fun w => w ∈ x.1).card = Fintype.card x.1 := by
      rw [Fintype.card_subtype]
    rw [h3, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card p]
    congr 1
    simp only [Fintype.card_fin] at hdim
    omega
  have hsum : ∑ w ∈ NZ, (E w).card = IE.card * p ^ (ninn - m) := by
    have h1 : ∑ w ∈ NZ, (E w).card = ∑ x ∈ IE, (NZ.filter fun w => w - x.2 y ∈ x.1).card := by
      simp only [hE, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hall : ∀ w ∈ NZ, (E w).card = (E z).card := by
    intro w hw
    have hw0 : w ≠ 0 := by simpa [hNZ] using hw
    exact le_antisymm (hEle w z hw0 hz) (hEle z w hz hw0)
  rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, hcardV] at hsum
  -- existence of an inner encoding
  have hex : ∃ x : Submodule (ZMod p) (QV p (Fin ninn)) × (QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn)),
      IsInnerEncoding x.1 x.2 := by
    let ι : (Fin (ninn - m) → ZMod p) →ₗ[ZMod p] QV p (Fin ninn) :=
      { toFun := fun a i => if h : m ≤ i.val then (a ⟨i.val - m, by omega⟩, 0) else 0
        map_add' := by
          intro a b
          funext i
          by_cases h : m ≤ i.val <;> simp [h]
        map_smul' := by
          intro c a
          funext i
          by_cases h : m ≤ i.val <;> simp [h] }
    let φ : QV p (Fin m) →ₗ[ZMod p] QV p (Fin ninn) :=
      { toFun := fun u i => if h : i.val < m then u ⟨i.val, h⟩ else 0
        map_add' := by
          intro a b
          funext i
          by_cases h : i.val < m <;> simp [h]
        map_smul' := by
          intro c a
          funext i
          by_cases h : i.val < m <;> simp [h] }
    have hι : ∀ a i, ι a i = if h : m ≤ i.val then (a ⟨i.val - m, by omega⟩, 0) else 0 :=
      fun _ _ => rfl
    have hφ : ∀ u i, φ u i = if h : i.val < m then u ⟨i.val, h⟩ else 0 := fun _ _ => rfl
    have hιinj : Function.Injective ι := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro a ha
      rw [LinearMap.mem_ker] at ha
      funext j
      have := congrFun ha ⟨j.val + m, by omega⟩
      rw [hι] at this
      simp only [show m ≤ j.val + m by omega, dif_pos] at this
      have e : (⟨j.val + m - m, by omega⟩ : Fin (ninn - m)) = j := Fin.ext (by simp)
      rw [e] at this
      exact (Prod.mk.inj this).1
    refine ⟨(LinearMap.range ι, φ), ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      rw [P32.mem_sympPerp]
      rintro _ ⟨b, rfl⟩
      rw [P32.symp_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [hι, hι]
      split_ifs <;> simp
    · show Module.finrank (ZMod p) (LinearMap.range ι) + Fintype.card (Fin m) = Fintype.card (Fin ninn)
      rw [LinearMap.finrank_range_of_inj hιinj, Module.finrank_fin_fun, Fintype.card_fin,
        Fintype.card_fin]
      omega
    · intro u v
      rw [P32.symp_apply, P32.symp_apply]
      symm
      apply Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective hm)
      · intro i hi
        have hnot : ¬ i.val < m := fun h => hi ⟨⟨i.val, h⟩, Fin.ext rfl⟩
        rw [hφ, hφ]
        simp [hnot]
      · intro j
        rw [hφ, hφ]
        simp [Fin.castLE, j.isLt]
    · intro u
      rw [P32.mem_sympPerp]
      rintro _ ⟨a, rfl⟩
      rw [P32.symp_apply]
      apply Finset.sum_eq_zero
      intro i _
      rw [hι, hφ]
      by_cases h1 : m ≤ i.val
      · have h2 : ¬ i.val < m := by omega
        simp [h1, h2]
      · simp [h1]
    · rintro u ⟨a, ha⟩
      funext j
      have := congrFun ha (Fin.castLE hm j)
      rw [hι, hφ] at this
      have h1 : ¬ m ≤ (Fin.castLE hm j).val := by simp [Fin.castLE]
      have h2 : (Fin.castLE hm j).val < m := by simp [Fin.castLE]
      rw [dif_neg h1, dif_pos h2] at this
      have e : (⟨(Fin.castLE hm j).val, h2⟩ : Fin m) = j := Fin.ext (by simp [Fin.castLE])
      rw [e] at this
      rw [← this]
      rfl
  obtain ⟨x0, hx0⟩ := hex
  have hIEpos : 0 < IE.card := Finset.card_pos.mpr ⟨x0, by simp [hIE, hx0]⟩
  have hp2 : 1 ≤ p ^ (2 * ninn) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hreal : ((p : ℝ) ^ (2 * ninn) - 1) * (E z).card = IE.card * (p : ℝ) ^ (ninn - m) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hsum
    push_cast [Nat.cast_sub hp2] at h
    linarith
  have hIEpos' : (0 : ℝ) < IE.card := by exact_mod_cast hIEpos
  rw [div_eq_div_iff hIEpos'.ne' hden]
  linarith
