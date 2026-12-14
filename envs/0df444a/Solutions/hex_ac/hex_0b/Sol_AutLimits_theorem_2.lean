-- Prove2me | solution 1 for AutLimits.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:23:25.384303+00:00
-- url     : https://prove2.me/submissions/a8dbb859-8eeb-4492-b9cf-4a3ca3174f5c

import Mathlib
import Definitions.hex_28.hex_1b.Def_AutLimits_Constructions

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

set_option linter.unusedSectionVars false

namespace P2M_ac0b8cc5

section General

variable {Q : Type} [Fintype Q] [DecidableEq Q]

@[simp] lemma xPart_elim (x z : Q → ZMod 2) : xPart (Sum.elim x z : BVec Q) = x := rfl
@[simp] lemma zPart_elim (x z : Q → ZMod 2) : zPart (Sum.elim x z : BVec Q) = z := rfl

lemma symp_eq (u w : BVec Q) :
    symp u w = xPart u ⬝ᵥ zPart w + zPart u ⬝ᵥ xPart w := by
  simp only [symp, sympForm, omegaMat, Matrix.toBilin'_apply']
  rw [Matrix.fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, xPart, zPart]

lemma permVec_apply (σ : Equiv.Perm Q) (x : Q → ZMod 2) (i : Q) :
    permVec σ x i = x (σ.symm i) := rfl

lemma permMat_mulVec (σ : Equiv.Perm Q) (v : BVec Q) (p : Q ⊕ Q) :
    (permMat σ *ᵥ v) p = v (Sum.map σ.symm σ.symm p) := by
  simp only [permMat, mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (Sum.map σ.symm σ.symm p)]
  · simp [Sum.map_map]
  · intro q _ hq
    rw [if_neg, zero_mul]
    rintro rfl
    apply hq
    simp [Sum.map_map]
  · simp

lemma xPart_permMat (σ : Equiv.Perm Q) (v : BVec Q) :
    xPart (permMat σ *ᵥ v) = permVec σ (xPart v) := by
  funext i
  rw [permVec_apply]
  simp only [xPart, permMat_mulVec, Sum.map_inl]

lemma zPart_permMat (σ : Equiv.Perm Q) (v : BVec Q) :
    zPart (permMat σ *ᵥ v) = permVec σ (zPart v) := by
  funext i
  rw [permVec_apply]
  simp only [zPart, permMat_mulVec, Sum.map_inr]

lemma logical_perm_offdiag {k : ℕ} {C : StabilizerCode Q k} (L : LogicalBasis C)
    (hL : IsCSSBasis L) (π : Equiv.Perm Q) (i j : Fin k) :
    logicalMat L (permMat π) (Sum.inl i) (Sum.inr j) = 0 ∧
    logicalMat L (permMat π) (Sum.inr i) (Sum.inl j) = 0 := by
  constructor
  · simp only [logicalMat, Matrix.of_apply, Sum.swap_inl]
    rw [symp_eq, xPart_permMat, zPart_permMat, (hL j).2, (hL i).2]
    simp
  · simp only [logicalMat, Matrix.of_apply, Sum.swap_inr]
    rw [symp_eq, xPart_permMat, zPart_permMat, (hL j).1, (hL i).1]
    simp

end General

section GLpart

variable {k : ℕ}

lemma diagGL_mem (A : GLk k) : diagGL A ∈ Matrix.symplecticGroup (Fin k) (ZMod 2) := by
  unfold diagGL
  rw [SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero]
  rw [← Matrix.transpose_mul, A.inv_mul, Matrix.transpose_one]

lemma diagGL_one : diagGL (1 : GLk k) = 1 := by
  simp [diagGL, Matrix.fromBlocks_one]

lemma diagGL_mul (A B : GLk k) : diagGL (A * B) = diagGL A * diagGL B := by
  simp [diagGL, Matrix.fromBlocks_multiply, _root_.mul_inv_rev, Matrix.transpose_mul]

/-- `A ↦ diag(A, A⁻ᵀ)` as a group homomorphism `GL(k) → Sp(2k)`. -/
noncomputable def phi (k : ℕ) : GLk k →* Sp (Fin k) where
  toFun A := ⟨diagGL A, diagGL_mem A⟩
  map_one' := Subtype.ext diagGL_one
  map_mul' A B := Subtype.ext (diagGL_mul A B)

lemma phi_coe (A : GLk k) : toBMat (phi k A) = diagGL A := rfl

lemma phi_injective : Function.Injective (phi k) := by
  intro A B h
  have h1 : diagGL A = diagGL B := congrArg Subtype.val h
  have h2 := congrArg Matrix.toBlocks₁₁ h1
  simp only [diagGL, Matrix.toBlocks_fromBlocks₁₁] at h2
  exact Units.ext h2

lemma blockdiag_sp (g : Sp (Fin k))
    (h1 : ∀ i j, toBMat g (Sum.inl i) (Sum.inr j) = 0)
    (h2 : ∀ i j, toBMat g (Sum.inr i) (Sum.inl j) = 0) :
    ∃ A : GLk k, toBMat g = diagGL A := by
  set a := (toBMat g).toBlocks₁₁ with ha
  set d := (toBMat g).toBlocks₂₂ with hd
  have hg : toBMat g = fromBlocks a 0 0 d := by
    ext p q
    rcases p with i | i <;> rcases q with j | j
    · simp [ha, Matrix.toBlocks₁₁]
    · simp [h1]
    · simp [h2]
    · simp [hd, Matrix.toBlocks₂₂]
  have hmem : fromBlocks a 0 0 d ∈ Matrix.symplecticGroup (Fin k) (ZMod 2) := hg ▸ g.2
  obtain ⟨-, -, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.mp hmem
  simp only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero] at h3
  have h4 : dᵀ * a = 1 := by
    have := congrArg Matrix.transpose h3
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  have h5 : a * dᵀ = 1 := mul_eq_one_comm.mp h4
  refine ⟨⟨a, dᵀ, h5, h4⟩, ?_⟩
  rw [hg]
  simp only [diagGL]
  congr 1

lemma PermL_le_range {Q : Type} [Fintype Q] [DecidableEq Q] {C : StabilizerCode Q k}
    (L : LogicalBasis C) (hL : IsCSSBasis L) : PermL L ≤ (phi k).range := by
  rw [PermL, Subgroup.closure_le]
  rintro g ⟨M, ⟨π, rfl⟩, -, hg⟩
  obtain ⟨A, hA⟩ := blockdiag_sp g
    (fun i j => by rw [hg]; exact (logical_perm_offdiag L hL π i j).1)
    (fun i j => by rw [hg]; exact (logical_perm_offdiag L hL π i j).2)
  exact ⟨A, Subtype.ext hA.symm⟩

end GLpart

section Construction

variable (k : ℕ)

/-- Number of physical qubits: one per vector of `F₂^k`. -/
def nq : ℕ := Fintype.card (Fin k → ZMod 2)

/-- Qubits are labelled by the vectors of `F₂^k`. -/
noncomputable def ee : Fin (nq k) ≃ (Fin k → ZMod 2) := (Fintype.equivFin (Fin k → ZMod 2)).symm

/-- The `k × n` matrix whose column `q` is the label of qubit `q`. -/
noncomputable def Emat : Matrix (Fin k) (Fin (nq k)) (ZMod 2) := Matrix.of fun i q => ee k q i

noncomputable def spaceMap :
    BVec (Fin (nq k)) →ₗ[ZMod 2] (Fin (nq k) → ZMod 2) × (Fin k → ZMod 2) :=
  LinearMap.prod (LinearMap.funLeft (ZMod 2) (ZMod 2) Sum.inl)
    ((Matrix.mulVecLin (Emat k)).comp (LinearMap.funLeft (ZMod 2) (ZMod 2) Sum.inr))

lemma spaceMap_apply (v : BVec (Fin (nq k))) : spaceMap k v = (xPart v, Emat k *ᵥ zPart v) := rfl

lemma mem_ker_spaceMap (v : BVec (Fin (nq k))) :
    v ∈ LinearMap.ker (spaceMap k) ↔ xPart v = 0 ∧ Emat k *ᵥ zPart v = 0 := by
  rw [LinearMap.mem_ker, spaceMap_apply, Prod.mk_eq_zero]

lemma Emat_mulVec_single (q : Fin (nq k)) : Emat k *ᵥ Pi.single q 1 = ee k q := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Emat]

lemma spaceMap_surj : LinearMap.range (spaceMap k) = ⊤ := by
  rw [LinearMap.range_eq_top]
  rintro ⟨a, y⟩
  refine ⟨Sum.elim a (Pi.single ((ee k).symm y) 1), ?_⟩
  rw [spaceMap_apply, xPart_elim, zPart_elim, Emat_mulVec_single, Equiv.apply_symm_apply]

lemma finrank_ker_spaceMap :
    Module.finrank (ZMod 2) (LinearMap.ker (spaceMap k)) + k = nq k := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (spaceMap k)
  rw [spaceMap_surj, finrank_top] at h1
  have e1 : Module.finrank (ZMod 2) (BVec (Fin (nq k))) = nq k + nq k := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
  have e2 : Module.finrank (ZMod 2) ((Fin (nq k) → ZMod 2) × (Fin k → ZMod 2)) = nq k + k := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The code: no X-stabilizers, Z-stabilizers `{z : E z = 0}`. -/
noncomputable def code (hk : 1 ≤ k) : CSSCode (Fin (nq k)) k where
  space := LinearMap.ker (spaceMap k)
  isotropic := by
    intro u hu v hv
    rw [mem_ker_spaceMap] at hu hv
    rw [symp_eq, hu.1, hv.1]
    simp
  finrank_add := by
    rw [Fintype.card_fin]
    exact finrank_ker_spaceMap k
  one_le_k := hk
  cx := ⊥
  cz := LinearMap.ker (Matrix.mulVecLin (Emat k))
  space_eq := by
    intro v
    rw [mem_ker_spaceMap, Submodule.mem_bot, LinearMap.mem_ker, Matrix.mulVecLin_apply]

lemma code_space (hk : 1 ≤ k) : (code k hk).space = LinearMap.ker (spaceMap k) := rfl

noncomputable def xv (i : Fin k) : Fin (nq k) → ZMod 2 := fun q => ee k q i

noncomputable def zv (i : Fin k) : Fin (nq k) → ZMod 2 :=
  fun q => if ee k q = Pi.single i 1 then 1 else 0

lemma sum_ind (f : Fin (nq k) → ZMod 2) (y : Fin k → ZMod 2) :
    ∑ q, f q * (if ee k q = y then 1 else 0) = f ((ee k).symm y) := by
  rw [Finset.sum_eq_single ((ee k).symm y)]
  · simp
  · intro q _ hq
    rw [if_neg, mul_zero]
    intro h
    apply hq
    rw [← h, Equiv.symm_apply_apply]
  · simp

lemma sum_ind' (f : Fin (nq k) → ZMod 2) (y : Fin k → ZMod 2) :
    ∑ q, (if ee k q = y then 1 else 0) * f q = f ((ee k).symm y) := by
  rw [← sum_ind k f y]
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

lemma xv_dot_zv (i j : Fin k) : xv k i ⬝ᵥ zv k j = if i = j then 1 else 0 := by
  simp only [dotProduct, xv, zv]
  rw [sum_ind]
  simp [Pi.single_apply]

lemma zv_dot_xv (i j : Fin k) : zv k i ⬝ᵥ xv k j = if i = j then 1 else 0 := by
  rw [dotProduct_comm, xv_dot_zv]
  rcases eq_or_ne i j with h | h
  · simp [h]
  · simp [h, Ne.symm h]

lemma Emat_mulVec_apply (z : Fin (nq k) → ZMod 2) (i : Fin k) :
    (Emat k *ᵥ z) i = z ⬝ᵥ xv k i := by
  simp only [Matrix.mulVec, dotProduct, Emat, xv, Matrix.of_apply]
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

noncomputable def lvec : Fin k ⊕ Fin k → BVec (Fin (nq k)) :=
  Sum.elim (fun i => Sum.elim (xv k i) 0) (fun i => Sum.elim 0 (zv k i))

/-- The CSS logical basis `X̄_i = X(row i of E)`, `Z̄_i = Z_{e_i}`. -/
noncomputable def basis (hk : 1 ≤ k) : LogicalBasis (code k hk).toStabilizerCode where
  vec := lvec k
  mem_perp := by
    intro a
    rw [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    have hu' : u ∈ LinearMap.ker (spaceMap k) := hu
    rw [mem_ker_spaceMap] at hu'
    show symp u (lvec k a) = 0
    rw [symp_eq, hu'.1, zero_dotProduct, zero_add]
    rcases a with i | i
    · simp only [lvec, Sum.elim_inl, xPart_elim]
      rw [← Emat_mulVec_apply, hu'.2]
      rfl
    · simp [lvec]
  symp_vec := by
    intro a b
    rcases a with i | i <;> rcases b with j | j <;>
      simp [symp_eq, lvec, omegaMat, xv_dot_zv, zv_dot_xv, Matrix.one_apply]

lemma basis_vec (hk : 1 ≤ k) : (basis k hk).vec = lvec k := rfl

lemma basis_css (hk : 1 ≤ k) : IsCSSBasis (basis k hk) := by
  intro i
  simp [basis_vec, lvec]

/-- The linear bijection `v ↦ A⁻ᵀ v` of `F₂^k`. -/
noncomputable def tmap (A : GLk k) : (Fin k → ZMod 2) ≃ (Fin k → ZMod 2) where
  toFun v := ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ *ᵥ v
  invFun v := (A : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ *ᵥ v
  left_inv v := by
    simp only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, A.inv_mul, Matrix.transpose_one,
      Matrix.one_mulVec]
  right_inv v := by
    simp only [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, A.mul_inv, Matrix.transpose_one,
      Matrix.one_mulVec]

/-- The qubit permutation induced by `v ↦ A⁻ᵀ v`. -/
noncomputable def piA (A : GLk k) : Equiv.Perm (Fin (nq k)) :=
  ((ee k).trans (tmap k A)).trans (ee k).symm

lemma ee_piA (A : GLk k) (q : Fin (nq k)) :
    ee k (piA k A q) = ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ *ᵥ ee k q := by
  simp [piA, tmap]

lemma ee_piA_symm (A : GLk k) (q : Fin (nq k)) :
    ee k ((piA k A).symm q) = (A : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ *ᵥ ee k q := by
  simp [piA, tmap]

lemma logical_piA (hk : 1 ≤ k) (A : GLk k) :
    logicalMat (basis k hk) (permMat (piA k A)) = diagGL A := by
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · simp only [logicalMat, Matrix.of_apply, Sum.swap_inl, basis_vec, diagGL,
      Matrix.fromBlocks_apply₁₁]
    rw [symp_eq, xPart_permMat, zPart_permMat]
    simp only [lvec, Sum.elim_inl, Sum.elim_inr, xPart_elim, zPart_elim, map_zero,
      zero_dotProduct, add_zero]
    simp only [dotProduct, permVec_apply, xv, zv]
    rw [sum_ind, ee_piA_symm, Equiv.apply_symm_apply]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  · rw [(logical_perm_offdiag (basis k hk) (basis_css k hk) (piA k A) i j).1]
    simp [diagGL]
  · rw [(logical_perm_offdiag (basis k hk) (basis_css k hk) (piA k A) i j).2]
    simp [diagGL]
  · simp only [logicalMat, Matrix.of_apply, Sum.swap_inr, basis_vec, diagGL,
      Matrix.fromBlocks_apply₂₂]
    rw [symp_eq, xPart_permMat, zPart_permMat]
    simp only [lvec, Sum.elim_inl, Sum.elim_inr, xPart_elim, zPart_elim, map_zero,
      zero_dotProduct, zero_add]
    simp only [dotProduct, permVec_apply]
    rw [← Equiv.sum_comp (piA k A)]
    simp only [Equiv.symm_apply_apply, zv, xv]
    rw [sum_ind', ee_piA, Equiv.apply_symm_apply]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma Emat_permVec (A : GLk k) (z : Fin (nq k) → ZMod 2) :
    Emat k *ᵥ permVec (piA k A) z =
      ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ *ᵥ (Emat k *ᵥ z) := by
  rw [Matrix.mulVec_mulVec]
  ext i
  simp only [Matrix.mulVec, dotProduct, permVec_apply]
  refine Fintype.sum_equiv (piA k A).symm _ _ fun q => ?_
  congr 1
  have h := ee_piA k A ((piA k A).symm q)
  rw [Equiv.apply_symm_apply] at h
  simp only [Emat, Matrix.of_apply, Matrix.mul_apply]
  rw [h]
  simp [Matrix.mulVec, dotProduct]

lemma piA_preserves (hk : 1 ≤ k) (A : GLk k) :
    Preserves (code k hk).toStabilizerCode (permMat (piA k A)) := by
  unfold Preserves
  have hle : (code k hk).space.map (Matrix.toLin' (permMat (piA k A))) ≤ (code k hk).space := by
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, code_space, mem_ker_spaceMap] at hv
    rw [code_space, mem_ker_spaceMap]
    rw [Matrix.toLin'_apply, xPart_permMat, zPart_permMat, hv.1, map_zero, Emat_permVec, hv.2,
      Matrix.mulVec_zero]
    exact ⟨rfl, rfl⟩
  have hinj : Function.Injective (Matrix.toLin' (permMat (piA k A))) := by
    intro v w h
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at h
    funext p
    have := congrFun h (Sum.map (piA k A) (piA k A) p)
    rcases p with i | i <;> simpa [permMat_mulVec] using this
  apply Submodule.eq_of_le_of_finrank_eq hle
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

lemma AL_top (hk : 1 ≤ k) : AL (basis k hk) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  apply Subgroup.subset_closure
  refine ⟨phi k A, ?_, rfl⟩
  apply Subgroup.subset_closure
  exact ⟨permMat (piA k A), ⟨piA k A, rfl⟩, piA_preserves k hk A, (logical_piA k hk A).symm⟩

end Construction

end P2M_ac0b8cc5

open P2M_ac0b8cc5

theorem solution :
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
      (L : LogicalBasis C.toStabilizerCode), IsCSSBasis L →
      (∀ g ∈ PermL L, ∃ A : GLk k, toBMat g = diagGL A) ∧ Nonempty (PermL L ≃* AL L)) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ (n : ℕ) (C : CSSCode (Fin n) k) (L : LogicalBasis C.toStabilizerCode),
      IsCSSBasis L ∧ AL L = ⊤ := by
  refine ⟨fun {Q} _ _ {k} C L hL => ⟨?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨A, rfl⟩ := PermL_le_range L hL hg
    exact ⟨A, rfl⟩
  · have hAL : AL L = (PermL L).comap (phi k) := by
      unfold AL
      have hset : {A : GLk k | ∃ g ∈ PermL L, toBMat g = diagGL A} =
          ((PermL L).comap (phi k) : Set (GLk k)) := by
        ext A
        simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_comap]
        constructor
        · rintro ⟨g, hg, hgA⟩
          have : phi k A = g := Subtype.ext hgA.symm
          rw [this]; exact hg
        · intro h
          exact ⟨phi k A, h, rfl⟩
      rw [hset, Subgroup.closure_eq]
    exact ⟨((MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self (PermL_le_range L hL))).symm.trans
      (Subgroup.equivMapOfInjective _ (phi k) phi_injective).symm).trans
        (MulEquiv.subgroupCongr hAL.symm)⟩
  · intro k hk
    exact ⟨nq k, code k hk, basis k hk, basis_css k hk, AL_top k hk⟩
