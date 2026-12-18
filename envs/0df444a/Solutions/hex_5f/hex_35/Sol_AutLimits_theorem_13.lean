-- Prove2me | solution 1 for AutLimits.theorem_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:49:50.219523+00:00
-- url     : https://prove2.me/submissions/01f08388-d5cb-4adf-a9aa-db49736c6174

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

lemma logicalMat_zero {C : StabilizerCode Q k} (L : LogicalBasis C) : logicalMat L 0 = 0 := by
  ext a b
  simp [logicalMat, symp]

lemma logicalMat_add {C : StabilizerCode Q k} (L : LogicalBasis C) (M N : BMat Q) :
    logicalMat L (M + N) = logicalMat L M + logicalMat L N := by
  ext a b
  simp only [logicalMat, Matrix.of_apply, Matrix.add_mulVec, Matrix.add_apply]
  exact symp_add_left _ _ _

lemma logicalMat_smul {C : StabilizerCode Q k} (L : LogicalBasis C) (c : ZMod 2) (M : BMat Q) :
    logicalMat L (c • M) = c • logicalMat L M := by
  ext a b
  simp only [logicalMat, Matrix.of_apply, Matrix.smul_mulVec, Matrix.smul_apply, smul_eq_mul]
  exact symp_smul_left _ _ _

lemma logicalMat_sum {C : StabilizerCode Q k} (L : LogicalBasis C) (s : Finset ℕ)
    (c : ℕ → ZMod 2) (f : ℕ → BMat Q) :
    logicalMat L (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • logicalMat L (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [logicalMat_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, logicalMat_add, logicalMat_smul, ih]

lemma permMat_pow (π : Equiv.Perm Q) (j : ℕ) : (permMat π) ^ j = permMat (π ^ j) := by
  induction j with
  | zero => simp [permMat_one]
  | succ j ih => rw [pow_succ, pow_succ, ih, permMat_mul]

lemma preserves_pow {C : StabilizerCode Q k} {M : BMat Q} (hM : Preserves C M) (j : ℕ) :
    Preserves C (M ^ j) := by
  induction j with
  | zero => simpa using preserves_one
  | succ j ih => rw [pow_succ]; exact preserves_mul ih hM

lemma logicalMat_pow {C : StabilizerCode Q k} (L : LogicalBasis C) {M : BMat Q}
    (hS : SympM M) (hM : Preserves C M) (j : ℕ) :
    logicalMat L (M ^ j) = (logicalMat L M) ^ j := by
  induction j with
  | zero => simp [logicalMat_one]
  | succ j ih => rw [pow_succ, pow_succ, logicalMat_mul L hS (preserves_pow hM j) hM, ih]

lemma logicalMat_aeval {C : StabilizerCode Q k} (L : LogicalBasis C) {M : BMat Q}
    (hS : SympM M) (hM : Preserves C M) (p : Polynomial (ZMod 2)) :
    logicalMat L (Polynomial.aeval M p) = Polynomial.aeval (logicalMat L M) p := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, logicalMat_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logicalMat_pow L hS hM]

lemma perm_fix (σ : Equiv.Perm Q) (c : Q) (hσ : σ c = c) (p : Q ⊕ Q) (hp : Sum.elim id id p = c) :
    permMat σ *ᵥ (Pi.single p (1 : ZMod 2) : BVec Q) = Pi.single p 1 := by
  have h : ∀ j, σ.symm j = c ↔ j = c := by
    intro j; rw [Equiv.symm_apply_eq, hσ]
  funext x
  rcases x with x | x <;> rcases p with p | p <;> simp at hp <;> subst hp <;>
    simp [perm_apply_inl, perm_apply_inr, Pi.single_apply, h]

lemma perm_q_zero (π : Equiv.Perm Q) :
    Polynomial.aeval (permMat π)
      (∏ a : Q, ((Polynomial.X : Polynomial (ZMod 2)) ^ Function.minimalPeriod π a - 1)) = 0 := by
  have key : ∀ p : Q ⊕ Q, (Polynomial.aeval (permMat π)
      (∏ a : Q, ((Polynomial.X : Polynomial (ZMod 2)) ^ Function.minimalPeriod π a - 1))) *ᵥ
      (Pi.single p (1 : ZMod 2) : BVec Q) = 0 := by
    intro p
    set c : Q := Sum.elim id id p with hc
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ c), map_mul, ← Matrix.mulVec_mulVec]
    have : (Polynomial.aeval (permMat π)
        ((Polynomial.X : Polynomial (ZMod 2)) ^ Function.minimalPeriod π c - 1)) *ᵥ
        (Pi.single p (1 : ZMod 2) : BVec Q) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, map_one, permMat_pow, Matrix.sub_mulVec,
        Matrix.one_mulVec]
      rw [perm_fix (π ^ Function.minimalPeriod π c) c _ p hc.symm, sub_self]
      rw [Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    rw [this, Matrix.mulVec_zero]
  ext i j
  have := congrFun (key j) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

lemma period_pos (π : Equiv.Perm Q) (c : Q) : 0 < Function.minimalPeriod π c := by
  apply Function.minimalPeriod_pos_of_mem_periodicPts
  apply Function.mk_mem_periodicPts (n := orderOf π) (orderOf_pos π)
  show (⇑π)^[orderOf π] c = c
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl

lemma period_le (π : Equiv.Perm Q) (c : Q) : Function.minimalPeriod π c ≤ Fintype.card Q :=
  Function.minimalPeriod_le_card

end
end AutLimits

namespace AutLimits

lemma singer {ι : Type} (k : ℕ) (hk : 1 ≤ k) :
    ∃ A D : Matrix (Fin k) (Fin k) (ZMod 2), A * Dᵀ = 1 ∧ D * Aᵀ = 1 ∧
      ∀ (s : Finset ι) (l : ι → ℕ), (∀ i ∈ s, 0 < l i ∧ l i < 2 ^ k - 1) →
        Polynomial.aeval A (∏ i ∈ s, ((Polynomial.X : Polynomial (ZMod 2)) ^ l i - 1)) ≠ 0 := by
  have hk0 : k ≠ 0 := by omega
  let F := GaloisField 2 k
  have hrank : Module.finrank (ZMod 2) F = k := GaloisField.finrank 2 hk0
  let b : Module.Basis (Fin k) (ZMod 2) F := Module.finBasisOfFinrankEq (ZMod 2) F hrank
  let ρ : F →ₐ[ZMod 2] Matrix (Fin k) (Fin k) (ZMod 2) := Algebra.leftMulMatrix b
  have hρ : Function.Injective ρ := Algebra.leftMulMatrix_injective b
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = 2 ^ k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, GaloisField.card 2 k hk0]
  set α : F := (g : F) with hα
  have hα0 : α ≠ 0 := g.ne_zero
  refine ⟨ρ α, (ρ α⁻¹)ᵀ, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_transpose, ← map_mul, mul_inv_cancel₀ hα0, map_one]
  · rw [← Matrix.transpose_mul, ← map_mul, mul_inv_cancel₀ hα0, map_one, Matrix.transpose_one]
  · intro s l hl
    have : Polynomial.aeval (ρ α) (∏ i ∈ s, ((Polynomial.X : Polynomial (ZMod 2)) ^ l i - 1)) =
        ρ (∏ i ∈ s, (α ^ l i - 1)) := by
      rw [Polynomial.aeval_algHom_apply, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    rw [this]
    intro h0
    have h1 : ∏ i ∈ s, (α ^ l i - 1) = 0 := hρ (by rw [h0, map_zero])
    rw [Finset.prod_eq_zero_iff] at h1
    obtain ⟨i, hi, hi0⟩ := h1
    have h2 : α ^ l i = 1 := sub_eq_zero.mp hi0
    have h3 : g ^ l i = 1 := Units.ext (by simpa [hα] using h2)
    have := orderOf_dvd_of_pow_eq_one h3
    rw [hord] at this
    have h5 := Nat.le_of_dvd (hl i hi).1 this
    have h6 := (hl i hi).2
    omega

end AutLimits

namespace AutLimits
section
variable {k : ℕ}

def blockElt (A D : Matrix (Fin k) (Fin k) (ZMod 2)) (h1 : A * Dᵀ = 1) (h2 : D * Aᵀ = 1) :
    Sp (Fin k) :=
  ⟨Matrix.fromBlocks A 0 0 D, by
    rw [SymplecticGroup.mem_iff, Matrix.J, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [h1, h2]⟩

lemma blockElt_mem_P (A D : Matrix (Fin k) (Fin k) (ZMod 2)) (h1 : A * Dᵀ = 1) (h2 : D * Aᵀ = 1) :
    blockElt A D h1 h2 ∈ P (Fin k) := by
  unfold P stabSp
  rw [MulAction.mem_stabilizer_iff]
  ext v
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨u, hu, rfl⟩
    intro i
    have hu' : u ∘ Sum.inl = 0 := funext fun j => hu j
    show (Matrix.fromBlocks A 0 0 D *ᵥ u) (Sum.inl i) = 0
    rw [Matrix.fromBlocks_mulVec, hu']
    simp
  · intro hv
    refine ⟨Sum.elim 0 (Aᵀ *ᵥ (v ∘ Sum.inr)), ?_, ?_⟩
    · intro i; simp
    · show Matrix.fromBlocks A 0 0 D *ᵥ _ = v
      rw [Matrix.fromBlocks_mulVec]
      funext x
      rcases x with x | x
      · have := hv x
        simp [this]
      · simp [Matrix.mulVec_mulVec, h2]

lemma pow_fromBlocks (A D : Matrix (Fin k) (Fin k) (ZMod 2)) (i : ℕ) :
    (Matrix.fromBlocks A 0 0 D) ^ i = Matrix.fromBlocks (A ^ i) 0 0 (D ^ i) := by
  induction i with
  | zero => simp [Matrix.fromBlocks_one]
  | succ i ih => rw [pow_succ, ih, pow_succ, pow_succ, Matrix.fromBlocks_multiply]; simp

lemma aeval_block11 (A D : Matrix (Fin k) (Fin k) (ZMod 2)) (p : Polynomial (ZMod 2))
    (a b : Fin k) :
    (Polynomial.aeval (Matrix.fromBlocks A 0 0 D) p) (Sum.inl a) (Sum.inl b) =
      (Polynomial.aeval A p) a b := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  simp [Matrix.sum_apply, pow_fromBlocks]

lemma aeval_conj {n : Type} [Fintype n] [DecidableEq n] (U V S : Matrix n n (ZMod 2))
    (h1 : V * U = 1) (h2 : U * V = 1) (p : Polynomial (ZMod 2)) :
    Polynomial.aeval (U * S * V) p = U * Polynomial.aeval S p * V := by
  have hp : ∀ i : ℕ, (U * S * V) ^ i = U * S ^ i * V := by
    intro i
    induction i with
    | zero => simp [h2]
    | succ i ih =>
      rw [pow_succ, ih, pow_succ]
      calc U * S ^ i * V * (U * S * V) = U * S ^ i * (V * U) * S * V := by simp only [mul_assoc]
        _ = U * (S ^ i * S) * V := by rw [h1]; simp only [mul_assoc, mul_one]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp, mul_smul_comm, smul_mul_assoc]

end

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

theorem main (C : StabilizerCode Q k) (L : LogicalBasis C) (h : ConjLE ⊤ (P (Fin k)) (PermL L)) :
    2 ^ k - 1 ≤ Fintype.card Q := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r, -, hr⟩ := h
  obtain ⟨A, D, h1, h2, hA⟩ := singer (ι := Q) k C.one_le_k
  have hs := blockElt_mem_P A D h1 h2
  have hg : r * blockElt A D h1 h2 * r⁻¹ ∈ PermL L := by
    have := hr (Subgroup.smul_mem_pointwise_smul _ (MulAut.conj r) (P (Fin k)) hs)
    simpa using this
  have hP := la_closed L (permGates Q) ⟨1, permMat_one.symm⟩
    (by
      rintro _ ⟨π1, rfl⟩ _ ⟨π2, rfl⟩
      exact ⟨π1 * π2, permMat_mul π1 π2⟩)
    (by rintro _ ⟨π, rfl⟩; exact permMat_symp π) hg
  obtain ⟨M, ⟨π, rfl⟩, hMp, hMg⟩ := hP
  have h0 := logicalMat_aeval L (permMat_symp π) hMp
    (∏ a : Q, ((Polynomial.X : Polynomial (ZMod 2)) ^ Function.minimalPeriod π a - 1))
  rw [perm_q_zero, logicalMat_zero, ← hMg] at h0
  have hVU : (r⁻¹).1 * r.1 = 1 := congrArg Subtype.val (inv_mul_cancel r)
  have hUV : r.1 * (r⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel r)
  have h3 : toBMat (r * blockElt A D h1 h2 * r⁻¹) = r.1 * (Matrix.fromBlocks A 0 0 D) * (r⁻¹).1 := rfl
  rw [h3, aeval_conj _ _ _ hVU hUV] at h0
  set q := ∏ a : Q, ((Polynomial.X : Polynomial (ZMod 2)) ^ Function.minimalPeriod π a - 1)
  have h4 : Polynomial.aeval (Matrix.fromBlocks A 0 0 D) q = 0 := by
    set X := Polynomial.aeval (Matrix.fromBlocks A 0 0 D) q
    calc X = ((r⁻¹).1 * r.1) * X * ((r⁻¹).1 * r.1) := by rw [hVU]; simp
      _ = (r⁻¹).1 * (r.1 * X * (r⁻¹).1) * r.1 := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [← h0]; simp
  apply hA Finset.univ (fun a => Function.minimalPeriod π a)
  · intro a _
    exact ⟨period_pos π a, lt_of_le_of_lt (period_le π a) hlt⟩
  · ext a b
    have := aeval_block11 A D q a b
    rw [h4] at this
    simpa using this.symm

end
end AutLimits


namespace AutLimits
section
variable {k : ℕ}

lemma blockElt_mem_Px (A D : Matrix (Fin k) (Fin k) (ZMod 2)) (h1 : A * Dᵀ = 1) (h2 : D * Aᵀ = 1) :
    blockElt A D h1 h2 ∈ Px (Fin k) := by
  unfold Px stabSp
  rw [MulAction.mem_stabilizer_iff]
  ext v
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨u, hu, rfl⟩
    intro i
    have hu' : u ∘ Sum.inr = 0 := funext fun j => hu j
    show (Matrix.fromBlocks A 0 0 D *ᵥ u) (Sum.inr i) = 0
    rw [Matrix.fromBlocks_mulVec, hu']
    simp
  · intro hv
    refine ⟨Sum.elim (Dᵀ *ᵥ (v ∘ Sum.inl)) 0, ?_, ?_⟩
    · intro i; simp
    · show Matrix.fromBlocks A 0 0 D *ᵥ _ = v
      rw [Matrix.fromBlocks_mulVec]
      funext x
      rcases x with x | x
      · simp [Matrix.mulVec_mulVec, h1]
      · have := hv x
        simp [this]

lemma blockElt_mem_GLemb (A D : Matrix (Fin k) (Fin k) (ZMod 2)) (h1 : A * Dᵀ = 1)
    (h2 : D * Aᵀ = 1) : blockElt A D h1 h2 ∈ GLemb (Fin k) :=
  Subgroup.mem_inf.mpr ⟨blockElt_mem_Px A D h1 h2, blockElt_mem_P A D h1 h2⟩

end

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

theorem main_GL (C : StabilizerCode Q k) (L : LogicalBasis C)
    (h : ConjLE ⊤ (GLemb (Fin k)) (PermL L)) : 2 ^ k - 1 ≤ Fintype.card Q := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r, -, hr⟩ := h
  obtain ⟨A, D, h1, h2, hA⟩ := singer (ι := Q) k C.one_le_k
  have hs := blockElt_mem_GLemb A D h1 h2
  have hg : r * blockElt A D h1 h2 * r⁻¹ ∈ PermL L := by
    have := hr (Subgroup.smul_mem_pointwise_smul _ (MulAut.conj r) (GLemb (Fin k)) hs)
    simpa using this
  have hP := la_closed L (permGates Q) ⟨1, permMat_one.symm⟩
    (by
      rintro _ ⟨π1, rfl⟩ _ ⟨π2, rfl⟩
      exact ⟨π1 * π2, permMat_mul π1 π2⟩)
    (by rintro _ ⟨π, rfl⟩; exact permMat_symp π) hg
  obtain ⟨M, ⟨π, rfl⟩, hMp, hMg⟩ := hP
  have h0 := logicalMat_aeval L (permMat_symp π) hMp
    (∏ a : Q, ((Polynomial.X : Polynomial (ZMod 2)) ^ Function.minimalPeriod π a - 1))
  rw [perm_q_zero, logicalMat_zero, ← hMg] at h0
  have hVU : (r⁻¹).1 * r.1 = 1 := congrArg Subtype.val (inv_mul_cancel r)
  have hUV : r.1 * (r⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel r)
  have h3 : toBMat (r * blockElt A D h1 h2 * r⁻¹) =
      r.1 * (Matrix.fromBlocks A 0 0 D) * (r⁻¹).1 := rfl
  rw [h3, aeval_conj _ _ _ hVU hUV] at h0
  set q := ∏ a : Q, ((Polynomial.X : Polynomial (ZMod 2)) ^ Function.minimalPeriod π a - 1)
  have h4 : Polynomial.aeval (Matrix.fromBlocks A 0 0 D) q = 0 := by
    set X := Polynomial.aeval (Matrix.fromBlocks A 0 0 D) q
    calc X = ((r⁻¹).1 * r.1) * X * ((r⁻¹).1 * r.1) := by rw [hVU]; simp
      _ = (r⁻¹).1 * (r.1 * X * (r⁻¹).1) * r.1 := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [← h0]; simp
  apply hA Finset.univ (fun a => Function.minimalPeriod π a)
  · intro a _
    exact ⟨period_pos π a, lt_of_le_of_lt (period_le π a) hlt⟩
  · ext a b
    have := aeval_block11 A D q a b
    rw [h4] at this
    simpa using this.symm

end
end AutLimits

/-! ## The simplex (phantom) code on `2^k - 1` qubits -/

namespace AutLimits
namespace Simplex

variable (k : ℕ)

/-- Nonzero vectors of `F₂^k`. -/
abbrev NZ := {v : Fin k → ZMod 2 // v ≠ 0}

theorem card_NZ : Fintype.card (NZ k) = 2 ^ k - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Fintype.card_subtype_eq]

/-- The qubits are labelled by the nonzero vectors of `F₂^k`. -/
noncomputable def eNZ : NZ k ≃ Fin (2 ^ k - 1) := Fintype.equivFinOfCardEq (card_NZ k)

/-- The label of a qubit. -/
noncomputable def nz (i : Fin (2 ^ k - 1)) : Fin k → ZMod 2 := ((eNZ k).symm i).val

theorem nz_ne (i : Fin (2 ^ k - 1)) : nz k i ≠ 0 := ((eNZ k).symm i).property

/-- The qubit of a nonzero vector. -/
noncomputable def qb (v : Fin k → ZMod 2) (hv : v ≠ 0) : Fin (2 ^ k - 1) := eNZ k ⟨v, hv⟩

theorem nz_qb (v : Fin k → ZMod 2) (hv : v ≠ 0) : nz k (qb k v hv) = v := by
  simp [nz, qb]

theorem qb_nz (i : Fin (2 ^ k - 1)) (h : nz k i ≠ 0) : qb k (nz k i) h = i := by
  simp [nz, qb]

theorem qb_congr {v w : Fin k → ZMod 2} (hv : v ≠ 0) (hw : w ≠ 0) (h : v = w) :
    qb k v hv = qb k w hw := by subst h; rfl

theorem single_ne (j : Fin k) : (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) ≠ 0 := by
  intro h
  have := congrFun h j
  simp at this

/-- The qubit labelled by the unit vector `e_j`. -/
noncomputable def qe (j : Fin k) : Fin (2 ^ k - 1) := qb k (Pi.single j 1) (single_ne k j)

theorem nz_qe (j : Fin k) : nz k (qe k j) = Pi.single j 1 := nz_qb k _ _

/-- `ψ(z) = Σ_i z_i · label(i)`, whose kernel is the Hamming code. -/
noncomputable def psi : (Fin (2 ^ k - 1) → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun z := ∑ i, z i • nz k i
  map_add' z w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c z := by simp [Finset.smul_sum, smul_smul]

theorem psi_apply (z : Fin (2 ^ k - 1) → ZMod 2) (j : Fin k) :
    psi k z j = ∑ i, z i * nz k i j := by
  simp [psi, Finset.sum_apply]

theorem psi_single (q : Fin (2 ^ k - 1)) : psi k (Pi.single q 1) = nz k q := by
  simp only [psi, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem psi_surj : LinearMap.range (psi k) = ⊤ := by
  rw [eq_top_iff]
  intro t _
  refine ⟨∑ j, t j • Pi.single (qe k j) 1, ?_⟩
  rw [map_sum]
  simp only [map_smul, psi_single, nz_qe]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- `z ↦ (0 | z)`. -/
def iZ : (Fin (2 ^ k - 1) → ZMod 2) →ₗ[ZMod 2] BVec (Fin (2 ^ k - 1)) where
  toFun z := Sum.elim 0 z
  map_add' z w := by funext p; rcases p with p | p <;> simp
  map_smul' c z := by funext p; rcases p with p | p <;> simp

theorem iZ_inj : Function.Injective (iZ k) := by
  intro z w h
  funext i
  exact congrFun h (Sum.inr i)

/-- The stabilizer space: Z-type stabilizers from the Hamming code `ker ψ`. -/
noncomputable def space : Submodule (ZMod 2) (BVec (Fin (2 ^ k - 1))) :=
  (LinearMap.ker (psi k)).map (iZ k)

theorem mem_space (v : BVec (Fin (2 ^ k - 1))) :
    v ∈ space k ↔ (∀ i, v (Sum.inl i) = 0) ∧ psi k (fun i => v (Sum.inr i)) = 0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun i => rfl, ?_⟩
    exact hz
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => v (Sum.inr i), h2, ?_⟩
    funext p
    rcases p with p | p
    · exact (h1 p).symm
    · rfl

theorem space_finrank : Module.finrank (ZMod 2) (space k) + k = Fintype.card (Fin (2 ^ k - 1)) := by
  have h1 : Module.finrank (ZMod 2) (space k) =
      Module.finrank (ZMod 2) (LinearMap.ker (psi k)) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (iZ k) (iZ_inj k) _)).symm
  have h2 := LinearMap.finrank_range_add_finrank_ker (psi k)
  rw [psi_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] at h2
  rw [h1]; omega

theorem space_iso : IsTotallyIsotropic (space k) := by
  intro u hu v hv
  rw [mem_space] at hu hv
  rw [symp_eq]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [hu.1 i, hv.1 i]; ring

/-- The simplex code `⟦2^k - 1, k, 1⟧`. -/
noncomputable def code (hk : 1 ≤ k) : StabilizerCode (Fin (2 ^ k - 1)) k where
  space := space k
  isotropic := space_iso k
  finrank_add := space_finrank k
  one_le_k := hk

end Simplex
end AutLimits

namespace AutLimits
namespace Simplex

variable (k : ℕ)

/-- `X̄_j = (x^{(j)} | 0)` with `x^{(j)}_i = label(i)_j`, and `Z̄_j = (0 | e_{qe j})`. -/
noncomputable def lvec : Fin k ⊕ Fin k → BVec (Fin (2 ^ k - 1))
  | Sum.inl j => Sum.elim (fun i => nz k i j) 0
  | Sum.inr j => Sum.elim 0 (Pi.single (qe k j) 1)

theorem symp_space_left (u : BVec (Fin (2 ^ k - 1))) (hu : u ∈ space k)
    (w : BVec (Fin (2 ^ k - 1))) :
    symp u w = ∑ i, u (Sum.inr i) * w (Sum.inl i) := by
  rw [mem_space] at hu
  rw [symp_eq]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hu.1 i]; ring

theorem lvec_perp (a : Fin k ⊕ Fin k) : lvec k a ∈ sympPerp (space k) := by
  unfold sympPerp
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro u hu
  show symp u (lvec k a) = 0
  rw [symp_space_left k u hu]
  rcases a with j | j
  · simp only [lvec, Sum.elim_inl]
    rw [mem_space] at hu
    have := congrFun hu.2 j
    rw [psi_apply] at this
    simpa using this
  · simp [lvec]

theorem lvec_symp (a b : Fin k ⊕ Fin k) :
    symp (lvec k a) (lvec k b) = omegaMat (Fin k) a b := by
  rw [symp_eq]
  rcases a with a | a <;> rcases b with b | b
  · simp [lvec, omegaMat]
  · simp only [lvec, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero, omegaMat,
      Matrix.fromBlocks_apply₁₂]
    rw [Finset.sum_eq_single (qe k b)]
    · rw [nz_qe]; simp [Pi.single_apply, Matrix.one_apply]
    · intro i _ hi; simp [Pi.single_apply, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [lvec, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, zero_add, omegaMat,
      Matrix.fromBlocks_apply₂₁]
    rw [Finset.sum_eq_single (qe k a)]
    · rw [nz_qe]; simp [Pi.single_apply, Matrix.one_apply, eq_comm]
    · intro i _ hi; simp [Pi.single_apply, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [lvec, omegaMat]

/-- The logical basis of the simplex code. -/
noncomputable def basis (hk : 1 ≤ k) : LogicalBasis (code k hk) where
  vec := lvec k
  mem_perp := lvec_perp k
  symp_vec := lvec_symp k

theorem eq_zero_of_weight (v : BVec (Fin (2 ^ k - 1))) (h : weight v = 0) : v = 0 := by
  unfold weight bsupp at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  funext p
  rcases p with i | i
  · have := h (Finset.mem_univ i); push Not at this; exact this.1
  · have := h (Finset.mem_univ i); push Not at this; exact this.2

theorem distance_eq (hk : 1 ≤ k) : distance (code k hk) = 1 := by
  have hmem : 1 ∈ {w | ∃ v ∈ sympPerp (code k hk).space, v ∉ (code k hk).space ∧
      weight v = w} := by
    refine ⟨lvec k (Sum.inr ⟨0, hk⟩), lvec_perp k _, ?_, ?_⟩
    · intro h
      change lvec k (Sum.inr ⟨0, hk⟩) ∈ space k at h
      rw [mem_space] at h
      have h2 := h.2
      have e : (fun i => lvec k (Sum.inr ⟨0, hk⟩) (Sum.inr i)) = Pi.single (qe k ⟨0, hk⟩) 1 := by
        funext i; simp [lvec]
      rw [e, psi_single, nz_qe] at h2
      exact single_ne k _ h2
    · unfold weight bsupp
      rw [Finset.card_eq_one]
      refine ⟨qe k ⟨0, hk⟩, ?_⟩
      ext i
      simp [lvec, Pi.single_apply]
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨1, hmem⟩
  rintro w ⟨v, hv, hvn, rfl⟩
  by_contra h0
  push Not at h0
  have hw : weight v = 0 := by omega
  exact hvn (by rw [eq_zero_of_weight k v hw]; exact Submodule.zero_mem _)

end Simplex
end AutLimits

namespace AutLimits
namespace Simplex

variable (k : ℕ)

theorem permMat_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι) (v : BVec ι)
    (p : ι ⊕ ι) : (permMat π *ᵥ v) p = v (Sum.map π.symm π.symm p) := by
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (Sum.map π.symm π.symm p)]
  · rw [if_pos]
    · ring
    · rcases p with p | p <;> simp
  · intro q _ hq
    rw [if_neg]
    · ring
    · intro h; apply hq; rw [h]; rcases q with q | q <;> simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mulVec_single_one (M : Matrix (Fin k) (Fin k) (ZMod 2)) (c i : Fin k) :
    (M *ᵥ Pi.single c 1) i = M i c := by
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Finset.sum_eq_single c]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem perm_preserves_space (σ : Equiv.Perm (Fin (2 ^ k - 1)))
    (T : Matrix (Fin k) (Fin k) (ZMod 2)) (hT : ∀ m, nz k (σ m) = T *ᵥ nz k m)
    (v : BVec (Fin (2 ^ k - 1))) (hv : v ∈ space k) : permMat σ *ᵥ v ∈ space k := by
  rw [mem_space] at hv ⊢
  refine ⟨fun i => by rw [permMat_mulVec]; exact hv.1 _, ?_⟩
  have e : (fun i => (permMat σ *ᵥ v) (Sum.inr i)) = fun i => v (Sum.inr (σ.symm i)) := by
    funext i; rw [permMat_mulVec]; rfl
  rw [e]
  have h2 : psi k (fun i => v (Sum.inr (σ.symm i))) = T *ᵥ psi k (fun i => v (Sum.inr i)) := by
    simp only [psi, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_equiv σ.symm (fun i => v (Sum.inr (σ.symm i)) • nz k i)
      (fun m => v (Sum.inr m) • nz k (σ m)) (fun i => by simp)]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hT, Matrix.mulVec_smul]
  rw [h2, hv.2, Matrix.mulVec_zero]

theorem GLemb_blocks (g : Sp (Fin k)) (hg : g ∈ GLemb (Fin k)) :
    ∃ A D : Matrix (Fin k) (Fin k) (ZMod 2), toBMat g = Matrix.fromBlocks A 0 0 D ∧
      D * Aᵀ = 1 := by
  obtain ⟨hx, hz⟩ := Subgroup.mem_inf.mp hg
  have hx' : g • Xlag (Fin k) = Xlag (Fin k) := hx
  have hz' : g • Zlag (Fin k) = Zlag (Fin k) := hz
  have hB : (toBMat g).toBlocks₂₁ = 0 := by
    ext i c
    have hv : (Sum.elim (Pi.single c 1) 0 : BVec (Fin k)) ∈ Xlag (Fin k) := fun j => rfl
    have h1 : g • (Sum.elim (Pi.single c 1) 0 : BVec (Fin k)) ∈ Xlag (Fin k) := by
      rw [← hx']; exact Set.smul_mem_smul_set hv
    have h2 := h1 i
    change (toBMat g *ᵥ Sum.elim (Pi.single c 1) 0) (Sum.inr i) = 0 at h2
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.single_apply, mul_ite,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
    simpa [Matrix.toBlocks₂₁] using h2
  have hC : (toBMat g).toBlocks₁₂ = 0 := by
    ext i c
    have hv : (Sum.elim 0 (Pi.single c 1) : BVec (Fin k)) ∈ Zlag (Fin k) := fun j => rfl
    have h1 : g • (Sum.elim 0 (Pi.single c 1) : BVec (Fin k)) ∈ Zlag (Fin k) := by
      rw [← hz']; exact Set.smul_mem_smul_set hv
    have h2 := h1 i
    change (toBMat g *ᵥ Sum.elim 0 (Pi.single c 1)) (Sum.inl i) = 0 at h2
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Pi.single_apply, mul_ite,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
    simpa [Matrix.toBlocks₁₂] using h2
  have hblk : toBMat g = Matrix.fromBlocks (toBMat g).toBlocks₁₁ 0 0 (toBMat g).toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (toBMat g)]
    rw [hB, hC]
  refine ⟨(toBMat g).toBlocks₁₁, (toBMat g).toBlocks₂₂, hblk, ?_⟩
  have hs := (SymplecticGroup.mem_iff).mp g.2
  have hs' : toBMat g * Matrix.J (Fin k) (ZMod 2) * (toBMat g)ᵀ = Matrix.J (Fin k) (ZMod 2) := hs
  rw [hblk, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply] at hs'
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
    Matrix.transpose_zero, Matrix.mul_neg] at hs'
  have := (Matrix.fromBlocks_inj.mp hs').2.2.1
  exact this

theorem mulVec_ne_zero (D A : Matrix (Fin k) (Fin k) (ZMod 2)) (h : A * D = 1)
    (v : Fin k → ZMod 2) (hv : v ≠ 0) : D *ᵥ v ≠ 0 := by
  intro h0
  apply hv
  have : A *ᵥ (D *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  rw [← this, h0, Matrix.mulVec_zero]

/-- The qubit permutation realizing `diag(A, D)`: `label(π m) = D · label(m)`. -/
noncomputable def permOf (A D : Matrix (Fin k) (Fin k) (ZMod 2)) (h1 : D * Aᵀ = 1)
    (h2 : Aᵀ * D = 1) : Equiv.Perm (Fin (2 ^ k - 1)) where
  toFun m := qb k (D *ᵥ nz k m) (mulVec_ne_zero k D Aᵀ h2 _ (nz_ne k m))
  invFun m := qb k (Aᵀ *ᵥ nz k m) (mulVec_ne_zero k Aᵀ D h1 _ (nz_ne k m))
  left_inv m := by
    simp only
    rw [qb_congr k _ (nz_ne k m) (by rw [nz_qb, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]),
      qb_nz]
  right_inv m := by
    simp only
    rw [qb_congr k _ (nz_ne k m) (by rw [nz_qb, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]),
      qb_nz]

theorem nz_permOf (A D : Matrix (Fin k) (Fin k) (ZMod 2)) (h1 : D * Aᵀ = 1) (h2 : Aᵀ * D = 1)
    (m : Fin (2 ^ k - 1)) : nz k (permOf k A D h1 h2 m) = D *ᵥ nz k m := nz_qb k _ _

theorem nz_permOf_symm (A D : Matrix (Fin k) (Fin k) (ZMod 2)) (h1 : D * Aᵀ = 1)
    (h2 : Aᵀ * D = 1) (m : Fin (2 ^ k - 1)) :
    nz k ((permOf k A D h1 h2).symm m) = Aᵀ *ᵥ nz k m := nz_qb k _ _

end Simplex
end AutLimits

namespace AutLimits
namespace Simplex

variable (k : ℕ)

theorem logicalMat_perm (hk : 1 ≤ k) (A D : Matrix (Fin k) (Fin k) (ZMod 2)) (h1 : D * Aᵀ = 1)
    (h2 : Aᵀ * D = 1) :
    logicalMat (basis k hk) (permMat (permOf k A D h1 h2)) = Matrix.fromBlocks A 0 0 D := by
  set π := permOf k A D h1 h2 with hπ
  ext p q
  simp only [logicalMat, Matrix.of_apply]
  rw [symp_eq]
  rcases p with c | c <;> rcases q with b | b
  · simp only [Sum.swap_inl, permMat_mulVec, Sum.map_inl, Sum.map_inr, basis, lvec, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero, Matrix.fromBlocks_apply₁₁]
    rw [Finset.sum_eq_single (qe k c)]
    · rw [Pi.single_eq_same, mul_one, hπ, nz_permOf_symm, nz_qe, mulVec_single_one,
        Matrix.transpose_apply]
    · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [Sum.swap_inl, permMat_mulVec, basis, lvec, Matrix.fromBlocks_apply₁₂]
  · simp [Sum.swap_inr, permMat_mulVec, basis, lvec, Matrix.fromBlocks_apply₂₁]
  · simp only [Sum.swap_inr, permMat_mulVec, Sum.map_inl, Sum.map_inr, basis, lvec, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, zero_mul, zero_add, Matrix.fromBlocks_apply₂₂]
    rw [Finset.sum_eq_single (π (qe k b))]
    · rw [Equiv.symm_apply_apply, Pi.single_eq_same, one_mul, hπ, nz_permOf, nz_qe,
        mulVec_single_one]
    · intro i _ hi
      have : π.symm i ≠ qe k b := fun h => hi (by rw [← h, Equiv.apply_symm_apply])
      rw [Pi.single_eq_of_ne this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem part2 (hk : 1 ≤ k) : ∃ (C : StabilizerCode (Fin (2 ^ k - 1)) k) (L : LogicalBasis C),
    distance C = 1 ∧ ConjLE ⊤ (GLemb (Fin k)) (PermL L) := by
  refine ⟨code k hk, basis k hk, distance_eq k hk, 1, Subgroup.mem_top _, ?_⟩
  rw [map_one, one_smul]
  intro g hg
  obtain ⟨A, D, hgAD, hDA⟩ := GLemb_blocks k g hg
  have hAD : Aᵀ * D = 1 := mul_eq_one_comm.mp hDA
  apply Subgroup.subset_closure
  refine ⟨permMat (permOf k A D hDA hAD), ⟨_, rfl⟩, ?_, ?_⟩
  · show (space k).map (Matrix.toLin' (permMat (permOf k A D hDA hAD))) = space k
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      rw [Matrix.toLin'_apply]
      exact perm_preserves_space k _ D (nz_permOf k A D hDA hAD) v hv
    · intro v hv
      refine ⟨permMat (permOf k A D hDA hAD).symm *ᵥ v,
        perm_preserves_space k _ Aᵀ (nz_permOf_symm k A D hDA hAD) v hv, ?_⟩
      have hpp : permOf k A D hDA hAD * (permOf k A D hDA hAD).symm = 1 := mul_inv_cancel _
      rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, permMat_mul, hpp, permMat_one,
        Matrix.one_mulVec]
  · rw [hgAD, logicalMat_perm k hk]

end Simplex
end AutLimits

open AutLimits

/-- **Theorem 13** (block lengths of stabilizer codes achieving the `GL(k, F₂)` permutation logical
group; arXiv:2609.19250v1, p. 83). -/
theorem solution :
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : StabilizerCode Q k)
      (L : LogicalBasis C), ConjLE ⊤ (GLemb (Fin k)) (PermL L) → 2 ^ k - 1 ≤ Fintype.card Q) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ (C : StabilizerCode (Fin (2 ^ k - 1)) k) (L : LogicalBasis C),
      distance C = 1 ∧ ConjLE ⊤ (GLemb (Fin k)) (PermL L) :=
  ⟨fun C L h => AutLimits.main_GL C L h, fun k hk => AutLimits.Simplex.part2 k hk⟩
