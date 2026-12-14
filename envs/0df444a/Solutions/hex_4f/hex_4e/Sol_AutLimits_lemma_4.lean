-- Prove2me | solution 1 for AutLimits.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:29:44.687343+00:00
-- url     : https://prove2.me/submissions/9f35f3a5-13b1-49bd-876d-88cdb5a79fb1

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise
namespace AutLimits

lemma symp_eq {ι : Type} [Fintype ι] [DecidableEq ι] (v w : BVec ι) :
    symp v w = ∑ i, (v (Sum.inl i) * w (Sum.inr i) + v (Sum.inr i) * w (Sum.inl i)) := by
  unfold symp sympForm omegaMat
  rw [Matrix.toBilin'_apply']
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  simp [Matrix.one_apply, Finset.sum_add_distrib]

lemma symp_comm {ι : Type} [Fintype ι] [DecidableEq ι] (v w : BVec ι) : symp v w = symp w v := by
  rw [symp_eq, symp_eq]; exact Finset.sum_congr rfl fun i _ => by ring

lemma omega_sq (ι : Type) [Fintype ι] [DecidableEq ι] : omegaMat ι * omegaMat ι = 1 := by
  unfold omegaMat
  rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

lemma sympForm_nd (ι : Type) [Fintype ι] [DecidableEq ι] : (sympForm ι).Nondegenerate := by
  unfold sympForm
  apply LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero'
  intro h
  have := congrArg Matrix.det (omega_sq ι)
  rw [Matrix.det_mul, h] at this
  simp at this


section
variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma omega_vec (a b : Fin k ⊕ Fin k) :
    omegaMat (Fin k) b a = if a = Sum.swap b then 1 else 0 := by
  unfold omegaMat
  rcases a with a | a <;> rcases b with b | b <;>
    simp [Matrix.fromBlocks, Matrix.one_apply, eq_comm]

lemma symp_perp_mem {C : StabilizerCode Q k} (u : BVec Q) :
    u ∈ sympPerp C.space ↔ ∀ c ∈ C.space, symp c u = 0 := by
  unfold sympPerp
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

lemma perp_orth_mem {C : StabilizerCode Q k} (L : LogicalBasis C) (w : BVec Q)
    (hw : w ∈ sympPerp C.space) (h : ∀ a, symp w (L.vec a) = 0) : w ∈ C.space := by
  let φ : sympPerp C.space →ₗ[ZMod 2] (Fin k ⊕ Fin k → ZMod 2) :=
    LinearMap.pi fun a => ((sympForm Q).flip (L.vec a)) ∘ₗ (sympPerp C.space).subtype
  have hφ : ∀ u a, φ u a = symp (u : BVec Q) (L.vec a) := fun u a => rfl
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    refine ⟨∑ b, t (Sum.swap b) • ⟨L.vec b, L.mem_perp b⟩, ?_⟩
    funext a
    rw [hφ]
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    unfold symp
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have : ∀ b, sympForm Q (L.vec b) (L.vec a) = if a = Sum.swap b then 1 else 0 := by
      intro b; rw [← omega_vec]; exact L.symp_vec b a
    simp only [this]
    rcases a with a | a <;> simp
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hsurj, finrank_top] at hrn
  have hdim : Module.finrank (ZMod 2) (sympPerp C.space) = Fintype.card Q + k := by
    unfold sympPerp
    rw [LinearMap.BilinForm.finrank_orthogonal (sympForm_nd Q)]
    have h1 := C.finrank_add
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
    omega
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hrn
  have hker : Module.finrank (ZMod 2) (LinearMap.ker φ) = Fintype.card Q - k := by omega
  have hle : C.space ≤ (LinearMap.ker φ).map (sympPerp C.space).subtype := by
    intro c hc
    refine ⟨⟨c, ?_⟩, ?_, rfl⟩
    · rw [symp_perp_mem]; intro c' hc'; exact (C.isotropic : ∀ u ∈ C.space, ∀ v ∈ C.space, symp u v = 0) c' hc' c hc
    · rw [SetLike.mem_coe, LinearMap.mem_ker]; funext a
      rw [hφ]; simp only [Pi.zero_apply]
      have := (symp_perp_mem (C := C) (L.vec a)).1 (L.mem_perp a) c hc
      exact this
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [Submodule.finrank_map_subtype_eq, hker]
    have h1 := C.finrank_add
    omega)
  rw [heq]
  exact ⟨⟨w, hw⟩, by rw [SetLike.mem_coe, LinearMap.mem_ker]; funext a; rw [hφ]; exact h a, rfl⟩


def SympM (M : BMat Q) : Prop := ∀ u v : BVec Q, symp (M *ᵥ u) (M *ᵥ v) = symp u v

lemma pres_mem {C : StabilizerCode Q k} {M : BMat Q} (hU : Preserves C M) {c : BVec Q}
    (hc : c ∈ C.space) : M *ᵥ c ∈ C.space := by
  have : (Matrix.toLin' M) c ∈ C.space.map (Matrix.toLin' M) := Submodule.mem_map_of_mem hc
  rw [show C.space.map (Matrix.toLin' M) = C.space from hU] at this
  simpa using this

lemma perp_pres {C : StabilizerCode Q k} {M : BMat Q} (hS : SympM M) (hU : Preserves C M)
    {u : BVec Q} (hu : u ∈ sympPerp C.space) : M *ᵥ u ∈ sympPerp C.space := by
  rw [symp_perp_mem] at hu ⊢
  intro c hc
  have hc' : c ∈ C.space.map (Matrix.toLin' M) := by
    rw [show C.space.map (Matrix.toLin' M) = C.space from hU]; exact hc
  obtain ⟨c', hc'', hcc⟩ := hc'
  have : M *ᵥ c' = c := by simpa using hcc
  rw [← this, hS]
  exact hu c' hc''

lemma perp_decomp {C : StabilizerCode Q k} (L : LogicalBasis C) {v : BVec Q}
    (hv : v ∈ sympPerp C.space) :
    v - ∑ a, symp v (L.vec (Sum.swap a)) • L.vec a ∈ C.space := by
  apply perp_orth_mem L
  · refine Submodule.sub_mem _ hv (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (L.mem_perp a))
  · intro b
    unfold symp
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    have : ∀ a, sympForm Q (L.vec a) (L.vec b) = if b = Sum.swap a then 1 else 0 := by
      intro a; rw [← omega_vec]; exact L.symp_vec a b
    simp only [this]
    rcases b with b | b <;> simp

lemma symp_add_left (u v w : BVec Q) : symp (u + v) w = symp u w + symp v w := by
  unfold symp; simp

lemma symp_sum_left {ι : Type} (s : Finset ι) (f : ι → BVec Q) (w : BVec Q) :
    symp (∑ i ∈ s, f i) w = ∑ i ∈ s, symp (f i) w := by
  unfold symp; simp [map_sum, LinearMap.sum_apply]

lemma symp_smul_left (c : ZMod 2) (u w : BVec Q) : symp (c • u) w = c * symp u w := by
  unfold symp; simp

lemma lemK {C : StabilizerCode Q k} (L : LogicalBasis C) {M : BMat Q} (hU : Preserves C M)
    {v : BVec Q} (hv : v ∈ sympPerp C.space) (a : Fin k ⊕ Fin k) :
    symp (M *ᵥ v) (L.vec (Sum.swap a)) =
      ∑ c, symp v (L.vec (Sum.swap c)) * logicalMat L M a c := by
  have hd := perp_decomp L hv
  set c0 := v - ∑ a, symp v (L.vec (Sum.swap a)) • L.vec a with hc0
  have hv' : v = ∑ a, symp v (L.vec (Sum.swap a)) • L.vec a + c0 := by rw [hc0]; abel
  have hMv : M *ᵥ v = ∑ c, symp v (L.vec (Sum.swap c)) • (M *ᵥ L.vec c) + M *ᵥ c0 := by
    conv_lhs => rw [hv']
    rw [Matrix.mulVec_add, Matrix.mulVec_sum]
    simp [Matrix.mulVec_smul]
  rw [hMv, symp_add_left, symp_sum_left]
  have h0 : symp (M *ᵥ c0) (L.vec (Sum.swap a)) = 0 := by
    exact (symp_perp_mem (C := C) (L.vec (Sum.swap a))).1 (L.mem_perp _) _ (pres_mem hU hd)
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [symp_smul_left]
  simp [logicalMat]

lemma logicalMat_mul {C : StabilizerCode Q k} (L : LogicalBasis C) {M N : BMat Q}
    (hSN : SympM N) (hM : Preserves C M) (hN : Preserves C N) :
    logicalMat L (M * N) = logicalMat L M * logicalMat L N := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [logicalMat, Matrix.of_apply]
  rw [← Matrix.mulVec_mulVec]
  have := lemK L hM (perp_pres hSN hN (L.mem_perp b)) a
  rw [this]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [logicalMat, Matrix.of_apply]
  ring

lemma perp_diff {C : StabilizerCode Q k} (L : LogicalBasis C) {M N : BMat Q}
    (hSM : SympM M) (hSN : SympM N) (hM : Preserves C M) (hN : Preserves C N)
    (h : logicalMat L M = logicalMat L N) {v : BVec Q} (hv : v ∈ sympPerp C.space) :
    M *ᵥ v - N *ᵥ v ∈ C.space := by
  apply perp_orth_mem L
  · exact Submodule.sub_mem _ (perp_pres hSM hM hv) (perp_pres hSN hN hv)
  · intro b
    have h1 := lemK L hM hv (Sum.swap b)
    have h2 := lemK L hN hv (Sum.swap b)
    rw [Sum.swap_swap] at h1 h2
    unfold symp at *
    rw [map_sub, LinearMap.sub_apply]
    have := h1.trans (by rw [h]) |>.trans h2.symm
    rw [this, sub_self]

end
end AutLimits

namespace AutLimits

lemma aut_apply_inl {Q : Type} [Fintype Q] [DecidableEq Q] (π : Equiv.Perm Q)
    (V : Q → GL (Fin 2) (ZMod 2)) (u : BVec Q) (i : Q) :
    (autMat π V *ᵥ u) (Sum.inl (π i)) =
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * u (Sum.inl i) +
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * u (Sum.inr i) := by
  unfold autMat
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply, localMat, Fintype.sum_sum_type]
  simp only [qubitOf, bitType, Sum.map, Sum.elim_inl, Sum.elim_inr, id]
  simp [ite_mul]
  rw [Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp), Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp)]
  simp

lemma aut_apply_inr {Q : Type} [Fintype Q] [DecidableEq Q] (π : Equiv.Perm Q)
    (V : Q → GL (Fin 2) (ZMod 2)) (u : BVec Q) (i : Q) :
    (autMat π V *ᵥ u) (Sum.inr (π i)) =
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 * u (Sum.inl i) +
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * u (Sum.inr i) := by
  unfold autMat
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply, localMat, Fintype.sum_sum_type]
  simp only [qubitOf, bitType, Sum.map, Sum.elim_inl, Sum.elim_inr, id]
  simp [ite_mul]
  rw [Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp), Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by simp)]
  simp


lemma alg1 : ∀ a b c d ux uz x : ZMod 2, a * d + c * b = 1 → a * ux + c * uz = a * x →
    b * ux + d * uz = 0 → ux = a * d * x := by decide

lemma alg2 : ∀ a b c d ux uz z : ZMod 2, a * d + c * b = 1 → a * ux + c * uz = 0 →
    b * ux + d * uz = d * z → uz = a * d * z := by decide

lemma det_eq {Q : Type} (V : Q → GL (Fin 2) (ZMod 2)) (i : Q) :
    (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 +
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0
      = 1 := by
  have h : (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ≠ 0 := by
    have := (Matrix.GeneralLinearGroup.det (V i)).ne_zero
    simpa using this
  rw [Matrix.det_fin_two] at h
  generalize (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 = a at *
  generalize (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 = c at *
  generalize (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = b at *
  generalize (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 = d at *
  revert a b c d
  decide

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma stab_x (C : CSSCode Q k) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) (x : Q → ZMod 2) (hx : x ∈ C.cx) :
    (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 *
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * x i) ∈ C.cx := by
  set M := autMat π V with hM
  set v : BVec Q := Sum.elim x (fun _ => 0) with hv
  have hvC : v ∈ C.space := by
    rw [C.space_eq]; exact ⟨hx, C.cz.zero_mem⟩
  have hMv : M *ᵥ v ∈ C.space := by
    have : (Matrix.toLin' M) v ∈ C.space.map (Matrix.toLin' M) := Submodule.mem_map_of_mem hvC
    rw [show C.space.map (Matrix.toLin' M) = C.space from hU] at this
    simpa using this
  set y : BVec Q := Sum.elim (fun j => (M *ᵥ v) (Sum.inl j)) (fun _ => 0) with hy
  have hyC : y ∈ C.space := by
    rw [C.space_eq] at hMv ⊢
    exact ⟨hMv.1, C.cz.zero_mem⟩
  have hyC' : y ∈ C.space.map (Matrix.toLin' M) := by rw [show C.space.map (Matrix.toLin' M) = C.space from hU]; exact hyC
  obtain ⟨u, huC, hu⟩ := hyC'
  have hu' : M *ᵥ u = y := by simpa using hu
  have huC2 := (C.space_eq u).1 huC
  convert huC2.1 using 1
  funext i
  have e1 := congrFun hu' (Sum.inl (π i))
  have e2 := congrFun hu' (Sum.inr (π i))
  simp only [hy, hv, Sum.elim_inl, Sum.elim_inr, hM, aut_apply_inl, aut_apply_inr] at e1 e2
  simp only [mul_zero, add_zero] at e1 e2
  exact (alg1 _ _ _ _ _ _ _ (det_eq V i) (by simpa [xPart] using e1) (by simpa [xPart, zPart] using e2)).symm

lemma stab_z (C : CSSCode Q k) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) (z : Q → ZMod 2) (hz : z ∈ C.cz) :
    (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 *
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * z i) ∈ C.cz := by
  set M := autMat π V with hM
  set v : BVec Q := Sum.elim (fun _ => 0) z with hv
  have hvC : v ∈ C.space := by
    rw [C.space_eq]; exact ⟨C.cx.zero_mem, hz⟩
  have hMv : M *ᵥ v ∈ C.space := by
    have : (Matrix.toLin' M) v ∈ C.space.map (Matrix.toLin' M) := Submodule.mem_map_of_mem hvC
    rw [show C.space.map (Matrix.toLin' M) = C.space from hU] at this
    simpa using this
  set y : BVec Q := Sum.elim (fun _ => 0) (fun j => (M *ᵥ v) (Sum.inr j)) with hy
  have hyC : y ∈ C.space := by
    rw [C.space_eq] at hMv ⊢
    exact ⟨C.cx.zero_mem, hMv.2⟩
  have hyC' : y ∈ C.space.map (Matrix.toLin' M) := by rw [show C.space.map (Matrix.toLin' M) = C.space from hU]; exact hyC
  obtain ⟨u, huC, hu⟩ := hyC'
  have hu' : M *ᵥ u = y := by simpa using hu
  have huC2 := (C.space_eq u).1 huC
  convert huC2.2 using 1
  funext i
  have e1 := congrFun hu' (Sum.inl (π i))
  have e2 := congrFun hu' (Sum.inr (π i))
  simp only [hy, hv, Sum.elim_inl, Sum.elim_inr, hM, aut_apply_inl, aut_apply_inr] at e1 e2
  simp only [mul_zero, zero_add] at e1 e2
  exact (alg2 _ _ _ _ _ _ _ (det_eq V i) (by simpa [xPart, zPart] using e1) (by simpa [xPart, zPart] using e2)).symm

theorem lemma2 (C : CSSCode Q k)
    (hC : ¬ IsDecomposable C.toStabilizerCode) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hU : Preserves C.toStabilizerCode (autMat π V)) :
    (∀ i, ¬ IsExchange1 (V i)) ∨ (∀ i, IsExchange1 (V i)) := by
  set w : Q → ZMod 2 := fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 *
      (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 with hw
  let R : (Q → ZMod 2) → BVec Q →ₗ[ZMod 2] BVec Q := fun t =>
    Matrix.toLin' (Matrix.diagonal fun p : Q ⊕ Q => t (Sum.elim id id p))
  have hR : ∀ t v p, R t v p = t (Sum.elim id id p) * v p := by
    intro t v p
    simp [R, Matrix.mulVec_diagonal]
  have hRw : ∀ v ∈ C.space, R w v ∈ C.space := by
    intro v hv
    rw [C.space_eq] at hv ⊢
    refine ⟨?_, ?_⟩
    · have := stab_x C π V hU _ hv.1
      convert this using 1
      funext i; simp [xPart, hR, hw]
    · have := stab_z C π V hU _ hv.2
      convert this using 1
      funext i; simp [zPart, hR, hw]
  have hsplit : ∀ v, R w v + R (fun i => 1 - w i) v = v := by
    intro v; funext p; simp [hR]; ring
  have hdec : ¬ ({i | w i = 1}.Nonempty ∧ ({i | w i = 1}ᶜ).Nonempty) := by
    intro ⟨hA, hB⟩
    apply hC
    refine ⟨{i | w i = 1}, hA, hB, C.space.map (R w), C.space.map (R fun i => 1 - w i), ?_, ?_, ?_⟩
    · rintro _ ⟨v, _, rfl⟩ i hi
      have hwi : w i = 0 := by
        have : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
        exact this _ hi
      simp [hR, hwi]
    · rintro _ ⟨v, _, rfl⟩ i hi
      have hwi : w i = 1 := by simpa using hi
      simp [hR, hwi]
    · apply le_antisymm
      · intro v hv
        rw [← hsplit v]
        exact Submodule.mem_sup.2 ⟨R w v, ⟨v, hv, rfl⟩, R (fun i => 1 - w i) v,
          ⟨v, hv, rfl⟩, rfl⟩
      · refine sup_le ?_ ?_
        · rintro _ ⟨v, hv, rfl⟩; exact hRw v hv
        · rintro _ ⟨v, hv, rfl⟩
          have : R (fun i => 1 - w i) v = v - R w v := by
            rw [eq_sub_iff_add_eq, add_comm]; exact hsplit v
          rw [this]; exact C.space.sub_mem hv (hRw v hv)
  have key : ∀ (a d b c : ZMod 2), a * d + b * c = 1 →
      ((a * d = 1 → ¬ (c = 1 ∧ b = 1)) ∧ (a * d ≠ 1 → (c = 1 ∧ b = 1))) := by decide
  by_cases h1 : ∃ i, w i = 1
  · by_cases h2 : ∃ i, w i ≠ 1
    · exact absurd ⟨(let ⟨i, hi⟩ := h1; ⟨i, hi⟩), (let ⟨i, hi⟩ := h2; ⟨i, hi⟩)⟩ hdec
    · left
      push Not at h2
      intro i hex
      exact (key _ _ _ _ (det_eq V i)).1 (h2 i) hex
  · right
    push Not at h1
    intro i
    exact (key _ _ _ _ (det_eq V i)).2 (h1 i)

end

end AutLimits


namespace AutLimits
section
variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma mat_ext_mulVec {m : Type} [Fintype m] [DecidableEq m] {M N : Matrix m m (ZMod 2)}
    (h : ∀ u, M *ᵥ u = N *ᵥ u) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext fun u => by simpa using h u)

lemma aut_apply_inl' (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2)) (u : BVec Q) (j : Q) :
    (autMat π V *ᵥ u) (Sum.inl j) =
      (V (π.symm j) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * u (Sum.inl (π.symm j)) +
      (V (π.symm j) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * u (Sum.inr (π.symm j)) := by
  have := aut_apply_inl π V u (π.symm j)
  rwa [Equiv.apply_symm_apply] at this

lemma aut_apply_inr' (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2)) (u : BVec Q) (j : Q) :
    (autMat π V *ᵥ u) (Sum.inr j) =
      (V (π.symm j) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 * u (Sum.inl (π.symm j)) +
      (V (π.symm j) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 * u (Sum.inr (π.symm j)) := by
  have := aut_apply_inr π V u (π.symm j)
  rwa [Equiv.apply_symm_apply] at this

lemma permMat_eq (π : Equiv.Perm Q) : permMat π = autMat π (fun _ => 1) := by
  unfold autMat
  have : localMat (fun _ : Q => ((1 : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
    ext p q
    rcases p with p | p <;> rcases q with q | q <;>
      simp [localMat, qubitOf, bitType, Matrix.one_apply]
  rw [this, mul_one]

lemma perm_apply_inl (π : Equiv.Perm Q) (u : BVec Q) (j : Q) :
    (permMat π *ᵥ u) (Sum.inl j) = u (Sum.inl (π.symm j)) := by
  rw [permMat_eq, aut_apply_inl']; simp

lemma perm_apply_inr (π : Equiv.Perm Q) (u : BVec Q) (j : Q) :
    (permMat π *ᵥ u) (Sum.inr j) = u (Sum.inr (π.symm j)) := by
  rw [permMat_eq, aut_apply_inr']; simp

lemma symp_alg : ∀ a b c d x z x2 z2 : ZMod 2, a * d + c * b = 1 →
    (a * x + c * z) * (b * x2 + d * z2) + (b * x + d * z) * (a * x2 + c * z2) = x * z2 + z * x2 := by
  decide

lemma autMat_symp (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2)) : SympM (autMat π V) := by
  intro u w
  rw [symp_eq, symp_eq]
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aut_apply_inl, aut_apply_inl, aut_apply_inr, aut_apply_inr]
  exact symp_alg _ _ _ _ _ _ _ _ (det_eq V i)

lemma permMat_symp (π : Equiv.Perm Q) : SympM (permMat π) := by
  rw [permMat_eq]; exact autMat_symp _ _

lemma autMat_one_one : autMat (1 : Equiv.Perm Q) (fun _ => 1) = 1 := by
  have h1 : ∀ p : Q, (1 : Equiv.Perm Q).symm p = p := fun _ => rfl
  apply mat_ext_mulVec; intro u
  funext p
  rcases p with p | p
  · rw [aut_apply_inl']; simp [h1]
  · rw [aut_apply_inr']; simp [h1]

lemma autMat_mul (V1 V2 : Q → GL (Fin 2) (ZMod 2)) :
    autMat 1 V1 * autMat 1 V2 = autMat 1 (V1 * V2) := by
  have h1 : ∀ p : Q, (1 : Equiv.Perm Q).symm p = p := fun _ => rfl
  apply mat_ext_mulVec; intro u
  rw [← Matrix.mulVec_mulVec]
  funext p
  rcases p with p | p
  · rw [aut_apply_inl', aut_apply_inl', aut_apply_inl', aut_apply_inr']
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1]; ring
  · rw [aut_apply_inr', aut_apply_inl', aut_apply_inr', aut_apply_inr']
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1]; ring

lemma permMat_mul (π1 π2 : Equiv.Perm Q) : permMat π1 * permMat π2 = permMat (π1 * π2) := by
  apply mat_ext_mulVec; intro u
  rw [← Matrix.mulVec_mulVec]
  funext p
  rcases p with p | p
  · rw [perm_apply_inl, perm_apply_inl, perm_apply_inl]; rfl
  · rw [perm_apply_inr, perm_apply_inr, perm_apply_inr]; rfl

lemma permMat_one : permMat (1 : Equiv.Perm Q) = 1 := by
  rw [permMat_eq]; exact autMat_one_one

lemma preserves_mul {C : StabilizerCode Q k} {M N : BMat Q} (hM : Preserves C M)
    (hN : Preserves C N) : Preserves C (M * N) := by
  unfold Preserves at *
  rw [Matrix.toLin'_mul, Submodule.map_comp, hN, hM]

end
end AutLimits

namespace AutLimits
section
variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma logicalMat_one {C : StabilizerCode Q k} (L : LogicalBasis C) : logicalMat L 1 = 1 := by
  ext a b
  simp only [logicalMat, Matrix.of_apply, Matrix.one_mulVec]
  change symp _ _ = _
  rw [L.symp_vec b (Sum.swap a), omega_vec]
  rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.one_apply]

lemma preserves_one {C : StabilizerCode Q k} : Preserves C (1 : BMat Q) := by
  unfold Preserves
  rw [Matrix.toLin'_one]; exact Submodule.map_id _

lemma la_closed {C : StabilizerCode Q k} (L : LogicalBasis C) (G : Set (BMat Q))
    (h1 : (1 : BMat Q) ∈ G) (hmul : ∀ M ∈ G, ∀ N ∈ G, M * N ∈ G) (hS : ∀ M ∈ G, SympM M)
    {g : Sp (Fin k)} (hg : g ∈ Subgroup.closure (logicalActions L G)) : g ∈ logicalActions L G := by
  have hmulg : ∀ x ∈ logicalActions L G, ∀ y ∈ logicalActions L G, x * y ∈ logicalActions L G := by
    rintro x ⟨M, hM, hMp, hMx⟩ y ⟨N, hN, hNp, hNy⟩
    refine ⟨M * N, hmul M hM N hN, preserves_mul hMp hNp, ?_⟩
    rw [logicalMat_mul L (hS N hN) hMp hNp, ← hMx, ← hNy]; rfl
  have h1g : (1 : Sp (Fin k)) ∈ logicalActions L G :=
    ⟨1, h1, preserves_one, by rw [logicalMat_one]; rfl⟩
  have hpow : ∀ x ∈ logicalActions L G, ∀ n : ℕ, x ^ n ∈ logicalActions L G := by
    intro x hx n
    induction n with
    | zero => simpa using h1g
    | succ n ih => rw [pow_succ]; exact hmulg _ ih _ hx
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact h1g
  | mul x y _ _ hx hy => exact hmulg _ hx _ hy
  | inv x _ hx =>
    have hfin : IsOfFinOrder x := isOfFinOrder_of_finite x
    have hpos := hfin.orderOf_pos
    have : x⁻¹ = x ^ (orderOf x - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [this]; exact hpow x hx _

end
end AutLimits

namespace AutLimits
section
variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

lemma logicalMat_congr {C : StabilizerCode Q k} (L : LogicalBasis C) {M N : BMat Q}
    (h : ∀ v ∈ sympPerp C.space, M *ᵥ v - N *ᵥ v ∈ C.space) :
    logicalMat L M = logicalMat L N := by
  ext a b
  simp only [logicalMat, Matrix.of_apply]
  have h1 := h _ (L.mem_perp b)
  have h2 := (symp_perp_mem (C := C) (L.vec (Sum.swap a))).1 (L.mem_perp _) _ h1
  have h3 : M *ᵥ L.vec b = (M *ᵥ L.vec b - N *ᵥ L.vec b) + N *ᵥ L.vec b := by abel
  rw [h3, symp_add_left, h2, zero_add]

lemma sub_pure_perp {C : CSSCode Q k} {v : BVec Q} (hv : v ∈ sympPerp C.space) :
    (Sum.elim (xPart v) 0 : BVec Q) ∈ sympPerp C.space ∧
    (Sum.elim 0 (zPart v) : BVec Q) ∈ sympPerp C.space := by
  rw [symp_perp_mem] at hv ⊢
  rw [symp_perp_mem]
  constructor
  · intro c hc
    have hc2 : (Sum.elim 0 (zPart c) : BVec Q) ∈ C.space := by
      rw [C.space_eq]
      refine ⟨?_, ?_⟩
      · have : xPart (Sum.elim (0 : Q → ZMod 2) (zPart c) : BVec Q) = 0 := by
          funext i; simp [xPart]
        rw [this]; exact C.cx.zero_mem
      · have : zPart (Sum.elim (0 : Q → ZMod 2) (zPart c) : BVec Q) = zPart c := by
          funext i; simp [zPart]
        rw [this]; exact ((C.space_eq c).1 hc).2
    have := hv _ hc2
    rw [symp_eq] at this ⊢
    simpa [xPart, zPart] using this
  · intro c hc
    have hc2 : (Sum.elim (xPart c) 0 : BVec Q) ∈ C.space := by
      rw [C.space_eq]
      refine ⟨?_, ?_⟩
      · have : xPart (Sum.elim (xPart c) (0 : Q → ZMod 2) : BVec Q) = xPart c := by
          funext i; simp [xPart]
        rw [this]; exact ((C.space_eq c).1 hc).1
      · have : zPart (Sum.elim (xPart c) (0 : Q → ZMod 2) : BVec Q) = 0 := by
          funext i; simp [zPart]
        rw [this]; exact C.cz.zero_mem
    have := hv _ hc2
    rw [symp_eq] at this ⊢
    simpa [xPart, zPart] using this

lemma alg3 : ∀ a b c d : ZMod 2, a * d + c * b = 1 → ¬ (b = 1 ∧ c = 1) → a = 1 ∧ d = 1 := by
  decide

lemma pure_facts (C : CSSCode Q k) (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2))
    (hT : Preserves C.toStabilizerCode (autMat 1 V)) (hP : Preserves C.toStabilizerCode (permMat π))
    (L : LogicalBasis C.toStabilizerCode)
    (heq : logicalMat L (autMat 1 V) = logicalMat L (permMat π)) {v : BVec Q}
    (hv : v ∈ sympPerp C.space) :
    (fun j => (V j : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 * xPart v j) ∈ C.cz ∧
    (fun j => (V j : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * zPart v j) ∈ C.cx := by
  have hd := fun u hu => perp_diff L (autMat_symp 1 V) (permMat_symp π) hT hP heq (v := u) hu
  have h1 : ∀ j : Q, (1 : Equiv.Perm Q).symm j = j := fun _ => rfl
  obtain ⟨hx, hz⟩ := sub_pure_perp hv
  constructor
  · have := ((C.space_eq _).1 (hd _ hx)).2
    convert this using 1
    funext j
    simp [zPart, aut_apply_inr', perm_apply_inr, h1, xPart]
  · have := ((C.space_eq _).1 (hd _ hz)).1
    convert this using 1
    funext j
    simp [xPart, aut_apply_inl', perm_apply_inl, h1, zPart]

lemma final (C : CSSCode Q k) (hC : ¬ IsDecomposable C.toStabilizerCode) (π : Equiv.Perm Q)
    (V : Q → GL (Fin 2) (ZMod 2))
    (hT : Preserves C.toStabilizerCode (autMat 1 V)) (hP : Preserves C.toStabilizerCode (permMat π))
    (L : LogicalBasis C.toStabilizerCode)
    (heq : logicalMat L (autMat 1 V) = logicalMat L (permMat π)) :
    logicalMat L (autMat 1 V) = 1 := by
  have h1 : ∀ j : Q, (1 : Equiv.Perm Q).symm j = j := fun _ => rfl
  have PF := fun v (hv : v ∈ sympPerp C.space) => pure_facts C π V hT hP L heq hv
  rcases lemma2 C hC 1 V hT with hne | hex
  · rw [← logicalMat_one L]
    apply logicalMat_congr
    intro v hv
    obtain ⟨hb, hc⟩ := PF v hv
    rw [C.space_eq]
    constructor
    · convert hc using 1
      funext j
      obtain ⟨ha, hd⟩ := alg3 _ _ _ _ (det_eq V j) (hne j)
      simp [xPart, aut_apply_inl', h1, ha]
      exact Or.inl rfl
    · convert hb using 1
      funext j
      obtain ⟨ha, hd⟩ := alg3 _ _ _ _ (det_eq V j) (hne j)
      simp [zPart, aut_apply_inr', h1, hd]
      exact Or.inl rfl
  · exfalso
    have hA : ∀ v ∈ sympPerp C.space, xPart v ∈ C.cz ∧ zPart v ∈ C.cx := by
      intro v hv
      obtain ⟨hb, hc⟩ := PF v hv
      have e : ∀ j, (V j : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 1 := fun j => (hex j).1
      have e' : ∀ j, (V j : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 = 1 := fun j => (hex j).2
      simp only [e, e', one_mul] at hb hc
      exact ⟨hb, hc⟩
    have hsub : ∀ c ∈ C.space, c ∈ sympPerp C.space := by
      intro c hc
      rw [symp_perp_mem]
      intro c' hc'
      exact (C.isotropic : ∀ u ∈ C.space, ∀ v ∈ C.space, symp u v = 0) c' hc' c hc
    obtain ⟨i0⟩ : Nonempty (Fin k) := ⟨⟨0, C.one_le_k⟩⟩
    set v := L.vec (Sum.inl i0) with hv
    have hvp : v ∈ sympPerp C.space := L.mem_perp _
    obtain ⟨hx, hz⟩ := hA v hvp
    have hvC : v ∈ C.space := by
      rw [C.space_eq]
      constructor
      · -- x ∈ cz ⇒ (0, x) ∈ C ⇒ perp ⇒ x ∈ cx
        have hu : (Sum.elim 0 (xPart v) : BVec Q) ∈ C.space := by
          rw [C.space_eq]
          refine ⟨?_, ?_⟩
          · have : xPart (Sum.elim (0 : Q → ZMod 2) (xPart v) : BVec Q) = 0 := by
              funext i; simp [xPart]
            rw [this]; exact C.cx.zero_mem
          · have : zPart (Sum.elim (0 : Q → ZMod 2) (xPart v) : BVec Q) = xPart v := by
              funext i; simp [zPart]
            rw [this]; exact hx
        have := (hA _ (hsub _ hu)).2
        have e : zPart (Sum.elim (0 : Q → ZMod 2) (xPart v) : BVec Q) = xPart v := by
          funext i; simp [zPart]
        rwa [e] at this
      · have hu : (Sum.elim (zPart v) 0 : BVec Q) ∈ C.space := by
          rw [C.space_eq]
          refine ⟨?_, ?_⟩
          · have : xPart (Sum.elim (zPart v) (0 : Q → ZMod 2) : BVec Q) = zPart v := by
              funext i; simp [xPart]
            rw [this]; exact hz
          · have : zPart (Sum.elim (zPart v) (0 : Q → ZMod 2) : BVec Q) = 0 := by
              funext i; simp [zPart]
            rw [this]; exact C.cz.zero_mem
        have := (hA _ (hsub _ hu)).1
        have e : xPart (Sum.elim (zPart v) (0 : Q → ZMod 2) : BVec Q) = zPart v := by
          funext i; simp [xPart]
        rwa [e] at this
    have h0 := (symp_perp_mem (C := C.toStabilizerCode) (L.vec (Sum.swap (Sum.inl i0)))).1
      (L.mem_perp _) v hvC
    have h1' := L.symp_vec (Sum.inl i0) (Sum.swap (Sum.inl i0))
    rw [h0, omega_vec] at h1'
    simp at h1'

end
end AutLimits

namespace AutLimits

theorem main {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (hC : ¬ IsDecomposable C.toStabilizerCode) (L : LogicalBasis C.toStabilizerCode) :
    TransL L ⊓ PermL L = ⊥ := by
  rw [eq_bot_iff]
  intro g ⟨hgT, hgP⟩
  rw [Subgroup.mem_bot]
  have hT := la_closed L (transGates Q) ⟨fun _ => 1, autMat_one_one.symm⟩
    (by
      rintro _ ⟨V1, rfl⟩ _ ⟨V2, rfl⟩
      exact ⟨V1 * V2, autMat_mul V1 V2⟩)
    (by rintro _ ⟨V, rfl⟩; exact autMat_symp 1 V) hgT
  have hP := la_closed L (permGates Q) ⟨1, permMat_one.symm⟩
    (by
      rintro _ ⟨π1, rfl⟩ _ ⟨π2, rfl⟩
      exact ⟨π1 * π2, permMat_mul π1 π2⟩)
    (by rintro _ ⟨π, rfl⟩; exact permMat_symp π) hgP
  obtain ⟨M, ⟨V, rfl⟩, hMp, hMg⟩ := hT
  obtain ⟨N, ⟨π, rfl⟩, hNp, hNg⟩ := hP
  apply Subtype.ext
  show toBMat g = 1
  rw [hMg, final C hC π V hMp hNp L (hMg.symm.trans hNg)]

end AutLimits

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : AutLimits.CSSCode Q k)
    (hC : ¬ AutLimits.IsDecomposable C.toStabilizerCode) (L : AutLimits.LogicalBasis C.toStabilizerCode) :
    AutLimits.TransL L ⊓ AutLimits.PermL L = ⊥ :=
  AutLimits.main C hC L
