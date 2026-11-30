-- Prove2me | solution 1 for MixedCloning.Optimal.q_inequivalent
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:25:44.279878+00:00
-- url     : https://prove2.me/submissions/b670959a-7317-4c16-bfb3-6ef5db621df0

import Mathlib
import Theorems.hex_a2.hex_a0.Thm_RandomDimReduction_Channel_schur_coordinates_exist
import Definitions.hex_32.hex_60.Def_RandomDimReduction_Channel_Tensor
import Definitions.hex_25.hex_20.Def_QAlgorithms_Defs_TensorPermutationRepresentations
import Definitions.hex_3a.hex_04.Def_RandomDimReduction_Channel_Representations
import Mathlib.RepresentationTheory.Irreducible
import Definitions.hex_52.hex_05.Def_RandomDimReduction_Channel_Schur
import Mathlib.RepresentationTheory.Character
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_ac.hex_11.Thm_RandomDimReduction_Channel_spechtModel_properties
import Theorems.hex_10.hex_75.Thm_RandomDimReduction_Channel_lemma_5_4
import Theorems.hex_65.hex_75.Thm_KWSpectrum_Estimator_eq_17
import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20
import Theorems.hex_17.hex_00.Thm_KWSpectrum_Estimator_highest_weight
import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Theorems.hex_d5.hex_19.Thm_MixedCloning_Optimal_schurModule_finrank

-- ===== SWB_Base
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

-- TensorAlgebra
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tensor_mul {a b c : Type} [Fintype b] (n : ℕ)
    (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    tensor n (A * B) = tensor n A * tensor n B := by
  ext i j
  simp only [tensor, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum fun t z => A (i t) z * B z (j t)

lemma tensor_conjTranspose {a b : Type} (n : ℕ) (A : Matrix a b ℂ) :
    tensor n Aᴴ = (tensor n A)ᴴ := by
  ext i j
  simp [tensor, Matrix.conjTranspose_apply]

lemma tensor_one {a : Type} [DecidableEq a] (n : ℕ) :
    tensor n (1 : Op a) = 1 := by
  ext i j
  simp only [tensor, Matrix.one_apply, Finset.prod_boole]
  simp [funext_iff]

lemma tensor_isometry {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (n : ℕ)
    (A : Matrix a b ℂ) (h : Aᴴ * A = 1) :
    (tensor n A)ᴴ * tensor n A = 1 := by
  rw [← tensor_conjTranspose, ← tensor_mul, h, tensor_one]

end RandomDimReduction.Channel

-- ProjectorAlgebra
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma toEuclideanLin_subspaceProjector {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    Matrix.toEuclideanLin (subspaceProjector S) = S.starProjection.toLinearMap := by
  apply (EuclideanSpace.basisFun ι ℂ).toBasis.ext
  intro i
  ext j
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, subspaceProjector,
    EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct]

lemma subspaceProjector_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) : (subspaceProjector S).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_subspaceProjector]
  exact S.starProjection_isSymmetric

lemma subspaceProjector_idempotent {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    subspaceProjector S * subspaceProjector S = subspaceProjector S := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLin 2 2 (_ * _) = _
  rw [Matrix.toLpLin_mul 2 2 2]
  change Matrix.toEuclideanLin (subspaceProjector S) ∘ₗ
    Matrix.toEuclideanLin (subspaceProjector S) = _
  rw [toEuclideanLin_subspaceProjector]
  exact congrArg ContinuousLinearMap.toLinearMap S.isIdempotentElem_starProjection

lemma subspaceProjector_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) : (subspaceProjector S).PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (subspaceProjector S)
  rwa [subspaceProjector_isHermitian S, subspaceProjector_idempotent] at h

end RandomDimReduction.Channel

-- RepresentationSchur
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def matrixRepresentation {G : Type} [Group G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) :
    Representation ℂ G (EuclideanSpace ℂ (Fin d)) where
  toFun g := Matrix.toEuclideanLin (r g : Op (Fin d))
  map_one' := by
    change Matrix.toEuclideanLin ((r 1 : Matrix.unitaryGroup (Fin d) ℂ) : Op (Fin d)) = 1
    simp [Matrix.toEuclideanLin]
    rfl
  map_mul' g h := by
    change Matrix.toEuclideanLin ((r (g*h) : Matrix.unitaryGroup (Fin d) ℂ) : Op (Fin d)) =
      Matrix.toEuclideanLin (r g : Op (Fin d)) * Matrix.toEuclideanLin (r h : Op (Fin d))
    simp [Matrix.toEuclideanLin, map_mul, Matrix.toLpLin_mul_same]
    rfl

lemma matrixRepresentation_irreducible {G : Type} [Group G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) (hr : Irreducible r) :
    (matrixRepresentation r).IsIrreducible := by
  haveI : NeZero d := ⟨Nat.ne_of_gt hr.1⟩
  haveI : Nontrivial (Subrepresentation (matrixRepresentation r)) :=
    ⟨⟨⊥, ⊤, by
      intro h
      have he : (0 : EuclideanSpace ℂ (Fin d)) = EuclideanSpace.basisFun (Fin d) ℂ 0 := by
        have hmem : EuclideanSpace.basisFun (Fin d) ℂ 0 ∈ (⊤ : Subrepresentation (matrixRepresentation r)) := trivial
        rw [← h] at hmem
        exact hmem.symm
      exact (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.ne_zero 0 he.symm⟩⟩
  refine ⟨?_⟩
  intro S
  have h := hr.2 S.toSubmodule (fun g x hx => S.apply_mem_toSubmodule g hx)
  rcases h with h | h
  · left
    apply Subrepresentation.toSubmodule_injective
    exact h
  · right
    apply Subrepresentation.toSubmodule_injective
    exact h

lemma matrix_schur_scalar {G : Type} [Group G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) (hr : Irreducible r)
    (M : Op (Fin d)) (hM : ∀ g, M * (r g : Op (Fin d)) = (r g : Op (Fin d)) * M) :
    ∃ c : ℂ, M = c • 1 := by
  let rho := matrixRepresentation r
  haveI : rho.IsIrreducible := matrixRepresentation_irreducible r hr
  let f : Representation.IntertwiningMap rho rho :=
    { toLinearMap := Matrix.toEuclideanLin M
      isIntertwining' g := by
        change Matrix.toLpLin 2 2 M ∘ₗ Matrix.toLpLin 2 2 (r g : Op (Fin d)) =
          Matrix.toLpLin 2 2 (r g : Op (Fin d)) ∘ₗ Matrix.toLpLin 2 2 M
        rw [← Matrix.toLpLin_mul 2 2 2, ← Matrix.toLpLin_mul 2 2 2, hM g] }
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := rho)).surjective f
  refine ⟨c, ?_⟩
  apply Matrix.toEuclideanLin.injective
  have h := congrArg Representation.IntertwiningMap.toLinearMap hc
  change c • LinearMap.id = Matrix.toEuclideanLin M at h
  simpa [Matrix.toEuclideanLin] using h.symm

def matrixIntertwiner {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ)
    (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (M : Matrix (Fin b) (Fin a) ℂ)
    (hM : ∀ g, (M * (rA g : Op (Fin a)) : Matrix (Fin b) (Fin a) ℂ) = (rB g : Op (Fin b)) * M) :
    Representation.IntertwiningMap (matrixRepresentation rA) (matrixRepresentation rB) where
  toLinearMap := Matrix.toEuclideanLin M
  isIntertwining' g := by
    change Matrix.toLpLin 2 2 M ∘ₗ Matrix.toLpLin 2 2 (rA g : Op (Fin a)) =
      Matrix.toLpLin 2 2 (rB g : Op (Fin b)) ∘ₗ Matrix.toLpLin 2 2 M
    rw [← Matrix.toLpLin_mul 2 2 2, ← Matrix.toLpLin_mul 2 2 2]
    exact congrArg (Matrix.toLpLin 2 2) (hM g)

lemma intertwiner_nonzero_dims {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ)
    (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (hrA : Irreducible rA) (hrB : Irreducible rB)
    (M : Matrix (Fin b) (Fin a) ℂ)
    (hM : ∀ g, (M * (rA g : Op (Fin a)) : Matrix (Fin b) (Fin a) ℂ) = (rB g : Op (Fin b)) * M) (hne : M ≠ 0) : a = b := by
  haveI := matrixRepresentation_irreducible rA hrA
  haveI := matrixRepresentation_irreducible rB hrB
  let f := matrixIntertwiner rA rB M hM
  have hf : f ≠ 0 := by
    intro h
    apply hne
    apply Matrix.toEuclideanLin.injective
    have he := congrArg Representation.IntertwiningMap.toLinearMap h
    simpa [f, matrixIntertwiner] using he
  have hb := (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf
  have hd := (LinearEquiv.ofBijective f.toLinearMap hb).finrank_eq
  simpa using hd

lemma adjoint_intertwiner {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ)
    (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (M : Matrix (Fin b) (Fin a) ℂ)
    (hM : ∀ g, (M * (rA g : Op (Fin a)) : Matrix (Fin b) (Fin a) ℂ) = (rB g : Op (Fin b)) * M) (g : G) :
    (Mᴴ * (rB g : Op (Fin b)) : Matrix (Fin a) (Fin b) ℂ) = (rA g : Op (Fin a)) * Mᴴ := by
  have hinv {e : ℕ} (r : G →* Matrix.unitaryGroup (Fin e) ℂ) :
      (r g⁻¹ : Op (Fin e))ᴴ = (r g : Op (Fin e)) := by
    change star (((r g⁻¹) : Matrix.unitaryGroup (Fin e) ℂ) : Op (Fin e)) = _
    rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star, star_star]
  have h := congrArg (fun X : Matrix (Fin b) (Fin a) ℂ => Xᴴ) (hM g⁻¹)
  simp only [Matrix.conjTranspose_mul] at h
  rw [hinv rA, hinv rB] at h
  exact h.symm

lemma nonzero_intertwiner_unitary {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ)
    (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (hrA : Irreducible rA) (hrB : Irreducible rB)
    (M : Matrix (Fin b) (Fin a) ℂ)
    (hM : ∀ g, (M * (rA g : Op (Fin a)) : Matrix (Fin b) (Fin a) ℂ) = (rB g : Op (Fin b)) * M) (hne : M ≠ 0) :
    ∃ T : Matrix (Fin b) (Fin a) ℂ,
      Tᴴ * T = 1 ∧ T * Tᴴ = 1 ∧ ∀ g, (T * (rA g : Op (Fin a)) : Matrix (Fin b) (Fin a) ℂ) = (rB g : Op (Fin b)) * T := by
  have hd := intertwiner_nonzero_dims rA rB hrA hrB M hM hne
  subst b
  haveI : NeZero a := ⟨Nat.ne_of_gt hrA.1⟩
  have hcomm (g : G) : ((Mᴴ * M) * (rA g : Op (Fin a)) : Op (Fin a)) = (rA g : Op (Fin a)) * (Mᴴ * M) := by
    rw [Matrix.mul_assoc, hM g, ← Matrix.mul_assoc, adjoint_intertwiner rA rB M hM g, Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := matrix_schur_scalar rA hrA (Mᴴ * M) hcomm
  have hcnonneg : 0 ≤ c := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self M).diag_nonneg (i := (0 : Fin a))
    simpa [hc] using h
  have hcne : c ≠ 0 := by
    intro he
    apply hne
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    simp [hc, he]
  have hcim : 0 = c.im := (Complex.nonneg_iff.mp hcnonneg).2
  have hcre : 0 < c.re := by
    have hle := (Complex.nonneg_iff.mp hcnonneg).1
    refine lt_of_le_of_ne hle ?_
    intro he
    apply hcne
    apply Complex.ext
    · exact he.symm
    · exact hcim.symm
  have hreal : (c.re : ℂ) = c := Complex.ext rfl hcim
  let s : ℂ := ((Real.sqrt c.re)⁻¹ : ℝ)
  have hs : star s = s := by simp [s]
  have hsc : s * s * c = 1 := by
    have hs0 : Real.sqrt c.re ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hcre)
    have he : (Real.sqrt c.re)⁻¹ * (Real.sqrt c.re)⁻¹ * c.re = 1 := by
      field_simp
      nlinarith [Real.sq_sqrt hcre.le]
    rw [← hreal]
    dsimp [s]
    exact_mod_cast he
  let T := s • M
  have hT : Tᴴ * T = 1 := by
    simp only [T, Matrix.conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul,
      hc, smul_smul]
    rw [← mul_assoc, hsc, one_smul]
  refine ⟨T, hT, (mul_eq_one_comm).mp hT, ?_⟩
  intro g
  simp only [T, Matrix.smul_mul, Matrix.mul_smul, hM g]

lemma intertwiner_zero_of_inequivalent {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ)
    (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (hrA : Irreducible rA) (hrB : Irreducible rB) (hne : Inequivalent rA rB)
    (M : Matrix (Fin b) (Fin a) ℂ)
    (hM : ∀ g, (M * (rA g : Op (Fin a)) : Matrix (Fin b) (Fin a) ℂ) = (rB g : Op (Fin b)) * M) : M = 0 := by
  by_contra h
  exact hne (nonzero_intertwiner_unitary rA rB hrA hrB M hM h)

end RandomDimReduction.Channel

-- SpechtTrace
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma spechtProjection_eq {n : ℕ} (lam : Shape n) :
    QAlgorithms.Schur.spechtProjection lam = subspaceProjector (QAlgorithms.Schur.spechtSpace lam) := by
  ext i j
  simp [QAlgorithms.Schur.spechtProjection, subspaceProjector, QAlgorithms.ket,
    EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_apply]

lemma standardSpecht_trace {n : ℕ} (lam : Shape n) (π : Equiv.Perm (Fin n)) :
    (standardSpecht lam π).trace = QAlgorithms.Schur.spechtCharacter lam π := by
  let E := QAlgorithms.Schur.spechtSpace lam
  let b := stdOrthonormalBasis ℂ E
  have hm : standardSpecht lam π = LinearMap.toMatrix b.toBasis b.toBasis
      (QAlgorithms.Schur.spechtRepresentation lam π) := by
    ext i j
    simp only [standardSpecht, LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  have htr : (standardSpecht lam π).trace =
      LinearMap.trace ℂ E (QAlgorithms.Schur.spechtRepresentation lam π) := by
    calc
      _ = ((LinearMap.toMatrix b.toBasis b.toBasis) (QAlgorithms.Schur.spechtRepresentation lam π)).trace :=
        congrArg Matrix.trace hm
      _ = _ := (LinearMap.trace_eq_matrix_trace ℂ b.toBasis _).symm
  rw [htr]
  unfold QAlgorithms.Schur.spechtCharacter
  rw [spechtProjection_eq]
  rw [← Matrix.trace_toLin_eq _ (EuclideanSpace.basisFun (Equiv.Perm (Fin n)) ℂ).toBasis]
  change LinearMap.trace ℂ E (E.orthogonalProjectionOnto.toLinearMap.comp
    ((Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular π)).comp E.subtype)) =
    LinearMap.trace ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin n)))
      (Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular π * subspaceProjector E))
  rw [show Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular π * subspaceProjector E) =
    (Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular π)).comp E.starProjection.toLinearMap by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, toEuclideanLin_subspaceProjector]]
  exact LinearMap.trace_comp_comm' _ _

lemma SpechtModel_trace {n : ℕ} (κ : SpechtModel n) (lam : Shape n) (π : Equiv.Perm (Fin n)) :
    (κ.action lam π : Op (Fin (spechtDim lam))).trace = QAlgorithms.Schur.spechtCharacter lam π := by
  obtain ⟨U, hU⟩ := κ.labelled lam
  rw [← standardSpecht_trace lam π, ← hU π]
  have hu : (U : Op (Fin (spechtDim lam)))ᴴ * (U : Op (Fin (spechtDim lam))) = 1 :=
    Unitary.coe_star_mul_self U
  rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]

end RandomDimReduction.Channel

-- PermutationCharacters
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma perm_entry_reversed (d n : ℕ) (g : Equiv.Perm (Fin n)) (y x : Word n d) :
    QAlgorithms.Schur.tensorPermutation d n g y x = if x = y ∘ g then 1 else 0 := by
  simp only [QAlgorithms.Schur.tensorPermutation, Matrix.of_apply]
  have h : (y = x ∘ g.symm) ↔ (x = y ∘ g) := by
    constructor <;> rintro rfl <;> funext i <;> simp
  by_cases hx : x = y ∘ g
  · rw [if_pos (h.mpr hx), if_pos hx]
  · rw [if_neg (fun h' => hx (h.mp h')), if_neg hx]

lemma tensorPermutation_mul (d n : ℕ) (g h : Equiv.Perm (Fin n)) :
    QAlgorithms.Schur.tensorPermutation d n g * QAlgorithms.Schur.tensorPermutation d n h =
      QAlgorithms.Schur.tensorPermutation d n (g * h) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ g)]
  · rw [perm_entry_reversed, perm_entry_reversed, perm_entry_reversed, if_pos rfl,
      one_mul, Equiv.Perm.coe_mul]
    rfl
  · intro b _ hb
    rw [perm_entry_reversed, if_neg (fun e => hb e), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma perm_entry_identity (n : ℕ) (g : Equiv.Perm (Fin n)) :
    QAlgorithms.Schur.tensorPermutation n n g id id = if g = 1 then 1 else 0 := by
  rw [perm_entry_reversed]
  have he : ((id : Fin n → Fin n) = id ∘ g) ↔ g = 1 := by
    constructor
    · intro h
      apply Equiv.ext
      intro i
      exact (congrFun h i).symm
    · rintro rfl
      rfl
  simp only [he]

lemma isotypic_identity_entry (n : ℕ) (lam : Shape n) :
    QAlgorithms.Schur.isotypicProjector lam id id =
      ((spechtDim lam : ℂ) / (n.factorial : ℂ)) * QAlgorithms.Schur.spechtCharacter lam 1 := by
  simp [QAlgorithms.Schur.isotypicProjector, Matrix.smul_apply, Matrix.sum_apply,
    perm_entry_identity, mul_ite, spechtDim]

lemma isotypic_product_identity_entry (n : ℕ) (lam mu : Shape n) :
    (QAlgorithms.Schur.isotypicProjector lam * QAlgorithms.Schur.isotypicProjector mu) id id =
      (((spechtDim lam : ℂ) / (n.factorial : ℂ)) * ((spechtDim mu : ℂ) / (n.factorial : ℂ))) *
        ∑ g : Equiv.Perm (Fin n),
          QAlgorithms.Schur.spechtCharacter lam g * QAlgorithms.Schur.spechtCharacter mu g⁻¹ := by
  simp only [QAlgorithms.Schur.isotypicProjector, smul_mul_smul_comm,
    Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    tensorPermutation_mul, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    perm_entry_identity]
  rw [Finset.sum_comm]
  simp_rw [mul_eq_one_iff_eq_inv, mul_ite, mul_zero, mul_one]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, inv_inv]
  simp only [← Finset.mul_sum, spechtDim]

end RandomDimReduction.Channel

-- SchurPermutations
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tensorPermutation_one (n d : ℕ) : QAlgorithms.Schur.tensorPermutation d n 1 = 1 := by
  ext i j
  rfl

lemma tensorPermutation_adjoint (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    (QAlgorithms.Schur.tensorPermutation d n π)ᴴ = QAlgorithms.Schur.tensorPermutation d n π⁻¹ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, perm_entry_reversed]
  have he : (i = j ∘ π) ↔ j = i ∘ (π⁻¹ : Equiv.Perm (Fin n)) := by
    constructor <;> rintro rfl <;> funext t <;> simp
  simp [he]

def tensorPermutation_rep (n d : ℕ) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Word n d) ℂ where
  toFun π := ⟨QAlgorithms.Schur.tensorPermutation d n π, by
    constructor
    · change (QAlgorithms.Schur.tensorPermutation d n π)ᴴ * QAlgorithms.Schur.tensorPermutation d n π = 1
      rw [tensorPermutation_adjoint, tensorPermutation_mul, inv_mul_cancel, tensorPermutation_one]
    · change QAlgorithms.Schur.tensorPermutation d n π * (QAlgorithms.Schur.tensorPermutation d n π)ᴴ = 1
      rw [tensorPermutation_adjoint, tensorPermutation_mul, mul_inv_cancel, tensorPermutation_one]⟩
  map_one' := by apply Subtype.ext; exact tensorPermutation_one n d
  map_mul' π σ := by apply Subtype.ext; exact (tensorPermutation_mul d n π σ).symm

lemma tensor_perm_natural (n k d : ℕ) (W : Matrix (Fin d) (Fin k) ℂ)
    (π : Equiv.Perm (Fin n)) :
    tensor n W * QAlgorithms.Schur.tensorPermutation k n π =
      QAlgorithms.Schur.tensorPermutation d n π * tensor n W := by
  have he (i j : Word n d) : i = j ∘ π.symm ↔ j = i ∘ π := by
    constructor <;> intro h <;> subst_vars <;> funext t <;> simp
  ext i j
  simp only [Matrix.mul_apply, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw [he]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [tensor, Function.comp_apply]
  simpa using (Equiv.prod_comp π (fun t => W (i t) (j (π.symm t)))).symm

lemma schur_nu_one {n d : ℕ} {κ : SpechtModel n} (S : SchurTransform κ d)
    (hsp : ∀ lam : Shape n, 0 < spechtDim lam) (lam : Shape n) : S.nu lam 1 = 1 := by
  haveI : NeZero (spechtDim lam) := ⟨Nat.ne_of_gt (hsp lam)⟩
  have h := S.intertwines 1 1
  rw [tensorPermutation_one, tensor_one, Matrix.mul_one, Matrix.mul_one, S.left_unitary] at h
  ext i j
  have he := congrArg (fun A : Op (SchurIndex n d) => A ⟨lam, (0,i)⟩ ⟨lam, (0,j)⟩) h
  simpa [Matrix.blockDiagonal'_apply_eq, Matrix.kronecker_apply, Matrix.one_apply] using he.symm

lemma schur_intertwines_permutation {n d : ℕ} {κ : SpechtModel n} (S : SchurTransform κ d)
    (hsp : ∀ lam : Shape n, 0 < spechtDim lam) (π : Equiv.Perm (Fin n)) :
    S.U * QAlgorithms.Schur.tensorPermutation d n π * S.Uᴴ =
      Matrix.blockDiagonal' (fun lam => Matrix.kronecker (κ.action lam π : Op (Fin (spechtDim lam)))
        (1 : Op (Fin (weylDim d lam)))) := by
  have h := S.intertwines π 1
  simpa only [tensor_one, Matrix.mul_one, schur_nu_one S hsp] using h

end RandomDimReduction.Channel

-- CharacterProjectors
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma trace_action_conjugate {G : Type} [Group G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) (g h : G) :
    (r (h*g*h⁻¹) : Op (Fin d)).trace = (r g : Op (Fin d)).trace := by
  simp only [map_mul, Submonoid.coe_mul]
  rw [Matrix.trace_mul_cycle, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel,
    map_one, Submonoid.coe_one, Matrix.one_mul]

lemma weightedGroupSum_commutes {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) (f : G → ℂ)
    (hf : ∀ g h, f (h*g*h⁻¹) = f g) (h : G) :
    (∑ g, f g • (r g : Op (Fin d))) * (r h : Op (Fin d)) =
      (r h : Op (Fin d)) * ∑ g, f g • (r g : Op (Fin d)) := by
  simp only [Finset.sum_mul, Matrix.smul_mul, Finset.mul_sum, Matrix.mul_smul]
  have he := (MulAut.conj h).toEquiv.sum_comp
    (fun g => f g • ((r g : Op (Fin d)) * (r h : Op (Fin d))))
  rw [← he]
  apply Finset.sum_congr rfl
  intro g _
  change f (h*g*h⁻¹) • ((r (h*g*h⁻¹) : Op (Fin d)) * (r h : Op (Fin d))) = _
  rw [hf]
  congr 1
  rw [← Submonoid.coe_mul, ← map_mul]
  simp only [mul_assoc, inv_mul_cancel, mul_one, map_mul, Submonoid.coe_mul]

lemma spechtDim_pos_of_model {n : ℕ} (hn : 0 < n) (κ : SpechtModel n) (lam : Shape n) :
    0 < spechtDim lam := ((spechtModel_properties n hn κ).1 lam).1

lemma specht_char_one' {n : ℕ} (κ : SpechtModel n) (lam : Shape n) :
    QAlgorithms.Schur.spechtCharacter lam 1 = (spechtDim lam : ℂ) := by
  rw [← SpechtModel_trace κ lam 1, map_one]
  simp

lemma specht_char_inner' {n : ℕ} (hn : 0 < n) (κ : SpechtModel n) (lam mu : Shape n) :
    (n.factorial : ℂ)⁻¹ * ∑ g : Equiv.Perm (Fin n),
      QAlgorithms.Schur.spechtCharacter lam g * QAlgorithms.Schur.spechtCharacter mu g⁻¹ =
      if lam = mu then 1 else 0 := by
  have hN : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hl : (spechtDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (spechtDim_pos_of_model hn κ lam))
  have hm : (spechtDim mu : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (spechtDim_pos_of_model hn κ mu))
  by_cases h : lam = mu
  · subst mu
    rw [if_pos rfl]
    have hp := (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.1
    have he := congrArg (fun A : Op (Word n n) => A id id) hp
    rw [isotypic_product_identity_entry, isotypic_identity_entry, specht_char_one' κ] at he
    have hs : (∑ g : Equiv.Perm (Fin n), QAlgorithms.Schur.spechtCharacter lam g *
        QAlgorithms.Schur.spechtCharacter lam g⁻¹) = (n.factorial : ℂ) := by
      apply mul_left_cancel₀ (mul_ne_zero (div_ne_zero hl hN) (div_ne_zero hl hN))
      rw [he]
      field_simp
    rw [hs, inv_mul_cancel₀ hN]
  · rw [if_neg h]
    have hp := (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.2.1 mu (Ne.symm h)
    have he := congrArg (fun A : Op (Word n n) => A id id) hp
    rw [isotypic_product_identity_entry, Matrix.zero_apply] at he
    have hs := (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (div_ne_zero hl hN) (div_ne_zero hm hN))
    rw [hs, mul_zero]

lemma specht_central_character_action {n : ℕ} (hn : 0 < n) (κ : SpechtModel n)
    (lam mu : Shape n) :
    ((spechtDim lam : ℂ) / (n.factorial : ℂ)) •
      (∑ g : Equiv.Perm (Fin n), QAlgorithms.Schur.spechtCharacter lam g⁻¹ •
        (κ.action mu g : Op (Fin (spechtDim mu)))) =
      if lam = mu then 1 else 0 := by
  let B : Op (Fin (spechtDim mu)) := ∑ g : Equiv.Perm (Fin n),
    QAlgorithms.Schur.spechtCharacter lam g⁻¹ • (κ.action mu g : Op (Fin (spechtDim mu)))
  have hclass (g h : Equiv.Perm (Fin n)) :
      QAlgorithms.Schur.spechtCharacter lam (h*g*h⁻¹)⁻¹ =
        QAlgorithms.Schur.spechtCharacter lam g⁻¹ := by
    rw [← SpechtModel_trace κ, ← SpechtModel_trace κ]
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using trace_action_conjugate (κ.action lam) g⁻¹ h
  obtain ⟨c,hc⟩ := matrix_schur_scalar (κ.action mu) ((spechtModel_properties n hn κ).1 mu)
    B (weightedGroupSum_commutes (κ.action mu) _ hclass)
  have ht := congrArg Matrix.trace hc
  simp only [B, Matrix.trace_sum, Matrix.trace_smul, SpechtModel_trace,
    smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at ht
  have hi := specht_char_inner' hn κ mu lam
  have hs : ∑ g : Equiv.Perm (Fin n), QAlgorithms.Schur.spechtCharacter lam g⁻¹ *
      QAlgorithms.Schur.spechtCharacter mu g = c * (spechtDim mu : ℂ) := by
    simpa only [mul_comm] using ht
  simp_rw [mul_comm (QAlgorithms.Schur.spechtCharacter mu _) _] at hi
  rw [hs] at hi
  have hN : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmu : (spechtDim mu : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (spechtDim_pos_of_model hn κ mu))
  change ((spechtDim lam : ℂ) / (n.factorial : ℂ)) • B = _
  rw [hc, smul_smul]
  by_cases h : lam = mu
  · subst mu
    rw [if_pos rfl] at hi ⊢
    have hscale : (spechtDim lam : ℂ) / (n.factorial : ℂ) * c = 1 := by
      linear_combination hi
    rw [hscale, one_smul]
  · rw [if_neg h]
    rw [if_neg (Ne.symm h)] at hi
    have hc0 : c = 0 := by
      apply (mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (inv_ne_zero hN))).resolve_right hmu
    rw [hc0, mul_zero, zero_smul]

end RandomDimReduction.Channel

-- SchurProjectors
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def schurSector {n : ℕ} (d : ℕ) (lam : Shape n) : Op (SchurIndex n d) :=
  Matrix.blockDiagonal' fun mu => if mu = lam then 1 else 0

lemma block_character_linear {L G : Type} [Fintype G] [DecidableEq L]
    (p q : L → ℕ) (R : ∀ l, G → Op (Fin (p l))) (c : ℂ) (f : G → ℂ) :
    Matrix.blockDiagonal' (fun l => Matrix.kronecker (c • ∑ g, f g • R l g)
      (1 : Op (Fin (q l)))) =
      c • ∑ g, f g • Matrix.blockDiagonal' (fun l => Matrix.kronecker (R l g)
        (1 : Op (Fin (q l)))) := by
  ext ⟨l,i⟩ ⟨m,j⟩
  by_cases hlm : l = m
  · subst m
    simp [Matrix.blockDiagonal'_apply_eq, Matrix.kronecker_apply, Matrix.smul_apply,
      Matrix.sum_apply, Finset.sum_mul, mul_assoc]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hlm, Matrix.smul_apply, Matrix.sum_apply]

lemma schur_character_projector {n d : ℕ} (hn : 0 < n) {κ : SpechtModel n}
    (S : SchurTransform κ d) (lam : Shape n) :
    S.U * (((spechtDim lam : ℂ) / (n.factorial : ℂ)) •
      ∑ g : Equiv.Perm (Fin n), QAlgorithms.Schur.spechtCharacter lam g⁻¹ •
        QAlgorithms.Schur.tensorPermutation d n g) * S.Uᴴ = schurSector d lam := by
  have hsp := spechtDim_pos_of_model hn κ
  calc
    _ = ((spechtDim lam : ℂ) / (n.factorial : ℂ)) •
        ∑ g : Equiv.Perm (Fin n), QAlgorithms.Schur.spechtCharacter lam g⁻¹ •
          (S.U * QAlgorithms.Schur.tensorPermutation d n g * S.Uᴴ) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    _ = Matrix.blockDiagonal' (fun mu => Matrix.kronecker
        (((spechtDim lam : ℂ) / (n.factorial : ℂ)) •
          ∑ g : Equiv.Perm (Fin n), QAlgorithms.Schur.spechtCharacter lam g⁻¹ •
            (κ.action mu g : Op (Fin (spechtDim mu))))
        (1 : Op (Fin (weylDim d mu)))) := by
      simp_rw [schur_intertwines_permutation S hsp]
      exact (block_character_linear (fun mu : Shape n => spechtDim mu)
        (fun mu : Shape n => weylDim d mu) (fun mu g => (κ.action mu g : Op (Fin (spechtDim mu)))) _ _).symm
    _ = schurSector d lam := by
      congr 1
      funext mu
      rw [specht_central_character_action hn κ]
      by_cases h : lam = mu
      · subst mu
        simp [Matrix.kronecker, Matrix.one_kronecker_one]
      · simp [h, Ne.symm h, Matrix.kronecker]

lemma schurSector_zero_of_absent {n d : ℕ} (lam : Shape n) (h : ¬height lam ≤ d) :
    schurSector d lam = 0 := by
  ext ⟨mu,i⟩ ⟨nu,j⟩
  by_cases hmn : mu = nu
  · subst nu
    simp only [schurSector, Matrix.blockDiagonal'_apply_eq]
    by_cases hml : mu = lam
    · subst mu
      have hi : (0 : ℕ) < weylDim d lam := Nat.zero_lt_of_lt i.2.isLt
      simp [weylDim,h] at hi
    · simp [hml]
  · simp [schurSector, Matrix.blockDiagonal'_apply_ne _ _ _ hmn]

lemma schur_isotypic {n d : ℕ} (hn : 0 < n) {κ : SpechtModel n}
    (S : SchurTransform κ d) (lam : Shape n) :
    S.U * isotypic d lam * S.Uᴴ = schurSector d lam := by
  by_cases h : height lam ≤ d
  · rw [isotypic, dif_pos h]
    have he : QAlgorithms.Schur.isotypicProjector (shapeAt lam h) =
        ((spechtDim lam : ℂ) / (n.factorial : ℂ)) •
          ∑ g : Equiv.Perm (Fin n), QAlgorithms.Schur.spechtCharacter lam g⁻¹ •
            QAlgorithms.Schur.tensorPermutation d n g := rfl
    rw [he]
    exact schur_character_projector hn S lam
  · rw [isotypic, dif_neg h, Matrix.mul_zero, Matrix.zero_mul, schurSector_zero_of_absent lam h]

end RandomDimReduction.Channel


-- ===== SWB_Defs

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The Young element of the shape `Λ` (numbered by the public cell numbering), acting in the
Specht model `κ.action μ`. -/
def youngK {n : ℕ} (κ : SpechtModel n) (Λ μ : Shape n) : Op (Fin (spechtDim μ)) :=
  ∑ a ∈ QAlgorithms.Schur.rowPermutations Λ, ∑ b ∈ QAlgorithms.Schur.columnPermutations Λ,
    (((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ) • (κ.action μ (a*b) : Op (Fin (spechtDim μ)))

/-- Generic compression `P_V ∘ T ∘ ι_V` of a matrix to a subspace. -/
def compr {ι : Type} [Fintype ι] [DecidableEq ι] (V : Submodule ℂ (EuclideanSpace ℂ ι))
    (T : Op ι) : V →ₗ[ℂ] V :=
  V.orthogonalProjectionOnto.toLinearMap.comp ((Matrix.toEuclideanLin T).comp V.subtype)

/-- Matrix whose columns are the vectors of an orthonormal family in a subspace. -/
def basisMatrix {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {V : Submodule ℂ (EuclideanSpace ℂ ι)}
    (b : OrthonormalBasis κ ℂ V) : Matrix ι κ ℂ := fun i k => (b k : EuclideanSpace ℂ ι) i

example {n d : ℕ} (Λ : Shape n) (h : height Λ ≤ d) :
    QAlgorithms.Schur.rowPermutations (shapeAt Λ h) = QAlgorithms.Schur.rowPermutations Λ := rfl

example {n d : ℕ} (lam : QAlgorithms.Schur.Partition d n) (A : Op (Fin d)) :
    QAlgorithms.Schur.polynomialRepresentation lam A =
      compr (QAlgorithms.Schur.schurModule lam) (tensor n A) := rfl

example (L : YoungDiagram) (d : ℕ) (A : Op (Fin d)) :
    MixedCloning.Optimal.polynomialRepresentation L A =
      compr (MixedCloning.Optimal.schurModule L d) (MixedCloning.Optimal.cellTensor L A) := rfl

end RandomDimReduction.Channel


-- ===== SWB_Lin

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

section Generic
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma swb_inner_eq (x y : EuclideanSpace ℂ ι) : inner ℂ x y = ∑ i, star (x i) * y i := by
  simp [PiLp.inner_apply, mul_comm]

lemma basisMatrix_isometry {V : Submodule ℂ (EuclideanSpace ℂ ι)} (b : OrthonormalBasis κ ℂ V) :
    (basisMatrix b)ᴴ * basisMatrix b = 1 := by
  ext k l
  have h := b.inner_eq_ite k l
  rw [Submodule.coe_inner, swb_inner_eq] at h
  simpa [Matrix.mul_apply, basisMatrix, Matrix.one_apply] using h

lemma toMatrix_compr {V : Submodule ℂ (EuclideanSpace ℂ ι)} (b : OrthonormalBasis κ ℂ V)
    (T : Op ι) :
    LinearMap.toMatrix b.toBasis b.toBasis (compr V T) =
      (basisMatrix b)ᴴ * T * basisMatrix b := by
  ext k l
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  simp only [compr, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    ContinuousLinearMap.coe_coe, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [swb_inner_eq]
  have e1 : ((basisMatrix b)ᴴ * T * basisMatrix b) k l =
      ∑ j, (∑ i, star ((b k : EuclideanSpace ℂ ι) i) * T i j) * (b l : EuclideanSpace ℂ ι) j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisMatrix]
  rw [e1]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma toE_single {ι' : Type} [Fintype ι'] [DecidableEq ι'] (Y : Matrix ι ι' ℂ) (j : ι') (m : ι) :
    (Matrix.toEuclideanLin Y (EuclideanSpace.single j 1)) m = Y m j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.single_apply]

lemma toE_apply {ι' : Type} [Fintype ι'] [DecidableEq ι'] (Y : Matrix ι ι' ℂ)
    (c : EuclideanSpace ℂ ι') (m : ι) :
    (Matrix.toEuclideanLin Y c) m = ∑ x, Y m x * c x := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

lemma range_factor {ι' : Type} [Fintype ι'] [DecidableEq ι'] {V : Submodule ℂ (EuclideanSpace ℂ ι)}
    (b : OrthonormalBasis κ ℂ V) (Y : Matrix ι ι' ℂ)
    (hV : V = LinearMap.range (Matrix.toEuclideanLin Y)) :
    Y = basisMatrix b * ((basisMatrix b)ᴴ * Y) ∧ ∃ C : Matrix ι' κ ℂ, basisMatrix b = Y * C := by
  constructor
  · ext i j
    have hmem : Matrix.toEuclideanLin Y (EuclideanSpace.single j 1) ∈ V := by
      rw [hV]; exact LinearMap.mem_range_self _ _
    have hs := b.sum_repr' ⟨_, hmem⟩
    have he := congrArg (fun v : V => (v : EuclideanSpace ℂ ι) i) hs
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_inner, swb_inner_eq,
      toE_single] at he
    have e2 : (basisMatrix b * ((basisMatrix b)ᴴ * Y)) i j =
        ∑ x, (∑ m, star ((b x : EuclideanSpace ℂ ι) m) * Y m j) * (b x : EuclideanSpace ℂ ι) i := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisMatrix]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [e2, he]
  · have hk : ∀ k, ∃ c : EuclideanSpace ℂ ι', Matrix.toEuclideanLin Y c = (b k : EuclideanSpace ℂ ι) := by
      intro k
      exact hV.le (b k).2
    choose c hc using hk
    refine ⟨fun m k => c k m, ?_⟩
    ext i k
    have := congrArg (fun v : EuclideanSpace ℂ ι => v i) (hc k)
    simp only [toE_apply] at this
    simp only [Matrix.mul_apply, basisMatrix]
    exact this.symm

lemma proj_eq {κ' : Type} [Fintype κ'] [DecidableEq κ'] {ι' : Type} [Fintype ι']
    (B : Matrix ι κ ℂ) (Z : Matrix ι κ' ℂ) (Y : Matrix ι ι' ℂ)
    (hB : Bᴴ * B = 1) (hZ : Zᴴ * Z = 1)
    (X1 : Matrix κ' ι' ℂ) (h1 : Y = Z * X1) (X2 : Matrix ι' κ' ℂ) (h2 : Z = Y * X2)
    (X3 : Matrix κ ι' ℂ) (h3 : Y = B * X3) (X4 : Matrix ι' κ ℂ) (h4 : B = Y * X4) :
    B * Bᴴ = Z * Zᴴ := by
  have hb : Z * Zᴴ * B = B := by
    conv_lhs => rw [h4, h1]
    rw [show Z * Zᴴ * (Z * X1 * X4) = Z * (Zᴴ * Z) * X1 * X4 by simp only [Matrix.mul_assoc],
      hZ, Matrix.mul_one, ← h1, ← h4]
  have hz : B * Bᴴ * Z = Z := by
    conv_lhs => rw [h2, h3]
    rw [show B * Bᴴ * (B * X3 * X2) = B * (Bᴴ * B) * X3 * X2 by simp only [Matrix.mul_assoc],
      hB, Matrix.mul_one, ← h3, ← h2]
  calc B * Bᴴ = Z * Zᴴ * B * Bᴴ := by rw [hb]
    _ = Z * (B * Bᴴ * Z)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Z * Zᴴ := by rw [hz]

lemma trace_compr_of_isometry {ι' κ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
    (V : Submodule ℂ (EuclideanSpace ℂ ι)) (Y : Matrix ι ι' ℂ)
    (hV : V = LinearMap.range (Matrix.toEuclideanLin Y)) (Z : Matrix ι κ' ℂ) (hZ : Zᴴ * Z = 1)
    (X1 : Matrix κ' ι' ℂ) (h1 : Y = Z * X1) (X2 : Matrix ι' κ' ℂ) (h2 : Z = Y * X2) (T : Op ι) :
    LinearMap.trace ℂ V (compr V T) = (Zᴴ * T * Z).trace := by
  let b := stdOrthonormalBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, toMatrix_compr]
  obtain ⟨h3, C, h4⟩ := range_factor b Y hV
  have hp := proj_eq (basisMatrix b) Z Y (basisMatrix_isometry b) hZ X1 h1 X2 h2 _ h3 C h4
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hp, Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- Rank of a matrix, as the dimension of its range. -/
def rk {m : Type} [Fintype m] [DecidableEq m] (K : Op m) : ℕ :=
  Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin K))

lemma range_isometry {m : Type} [Fintype m] [DecidableEq m] (K : Op m) :
    ∃ J : Matrix m (Fin (rk K)) ℂ, Jᴴ * J = 1 ∧ K = J * (Jᴴ * K) ∧ ∃ C : Matrix m (Fin (rk K)) ℂ,
      J = K * C := by
  let b := stdOrthonormalBasis ℂ (LinearMap.range (Matrix.toEuclideanLin K))
  obtain ⟨h1, C, h2⟩ := range_factor b K rfl
  exact ⟨basisMatrix b, basisMatrix_isometry b, h1, C, h2⟩

end Generic

end RandomDimReduction.Channel


-- ===== SWB_Poly

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq


open QAlgorithms.Schur in
/-- Weight (content) of a filling as a finitely supported exponent vector. -/
def swbP_wt {n : ℕ} (μ : Shape n) (T : μ.val.cells → Fin n) : Fin n →₀ ℕ :=
  ∑ a, Finsupp.single (T a) 1

/-- Row-length vector of a shape. -/
def swbP_row {n : ℕ} (ν : Shape n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => ν.val.rowLen i.val)

/-- Partial row sums. -/
def swbP_ps {n : ℕ} (ν : Shape n) (k : ℕ) : ℕ :=
  ∑ i : Fin n with i.val < k, ν.val.rowLen i.val

lemma swbP_wt_apply {n : ℕ} (μ : Shape n) (T : μ.val.cells → Fin n) (i : Fin n) :
    swbP_wt μ T i = KWSpectrum.Estimator.content μ T i := by
  unfold swbP_wt KWSpectrum.Estimator.content
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.card_filter]

lemma swbP_wt_eq_row {n : ℕ} (μ ν : Shape n) (T : μ.val.cells → Fin n) :
    swbP_wt μ T = swbP_row ν ↔
      KWSpectrum.Estimator.content μ T = fun i => ν.val.rowLen i.val := by
  constructor
  · intro h
    funext i
    rw [← swbP_wt_apply, h]
    rfl
  · intro h
    ext i
    rw [swbP_wt_apply, h]
    rfl

lemma swbP_prod_X {n : ℕ} (μ : Shape n) (T : μ.val.cells → Fin n) :
    (∏ a : μ.val.cells, (MvPolynomial.X (T a) : MvPolynomial (Fin n) ℝ)) =
      MvPolynomial.monomial (swbP_wt μ T) 1 := by
  unfold swbP_wt
  rw [MvPolynomial.monomial_sum_one]
  rfl

lemma swbP_coeff {n : ℕ} (μ : Shape n) (m : Fin n →₀ ℕ) :
    MvPolynomial.coeff m (QAlgorithms.Schur.schurPolynomial μ) =
      ∑ T ∈ Finset.univ.filter (QAlgorithms.Schur.IsSemistandardFilling μ),
        (if swbP_wt μ T = m then (1 : ℝ) else 0) := by
  unfold QAlgorithms.Schur.schurPolynomial
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro T _
  rw [swbP_prod_X, MvPolynomial.coeff_monomial]

lemma swbP_coeff_nonneg {n : ℕ} (μ : Shape n) (m : Fin n →₀ ℕ) :
    0 ≤ MvPolynomial.coeff m (QAlgorithms.Schur.schurPolynomial μ) := by
  rw [swbP_coeff]
  apply Finset.sum_nonneg
  intro T _
  split_ifs <;> norm_num

lemma swbP_coeff_self {n : ℕ} (μ : Shape n) :
    MvPolynomial.coeff (swbP_row μ) (QAlgorithms.Schur.schurPolynomial μ) = 1 := by
  rw [swbP_coeff]
  obtain ⟨T, ⟨hT, hc⟩, huniq⟩ := (KWSpectrum.Estimator.highest_weight μ).1
  rw [Finset.sum_eq_single T]
  · rw [if_pos ((swbP_wt_eq_row μ μ T).mpr hc)]
  · intro T' hT' hne
    rw [if_neg]
    intro h
    apply hne
    apply huniq
    exact ⟨(Finset.mem_filter.mp hT').2, (swbP_wt_eq_row μ μ T').mp h⟩
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) h

lemma swbP_dom {n : ℕ} (μ ν : Shape n)
    (h : MvPolynomial.coeff (swbP_row ν) (QAlgorithms.Schur.schurPolynomial μ) ≠ 0) :
    ∀ k, swbP_ps ν k ≤ swbP_ps μ k := by
  rw [swbP_coeff] at h
  obtain ⟨T, hT, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hw : swbP_wt μ T = swbP_row ν := by
    by_contra hc
    exact hne (if_neg hc)
  have hc := (swbP_wt_eq_row μ ν T).mp hw
  have hd := ((KWSpectrum.Estimator.highest_weight μ).2 T (Finset.mem_filter.mp hT).2).1
  intro k
  have := hd k
  rw [hc] at this
  exact this

lemma swbP_rowLen_eq_zero {n : ℕ} (ν : Shape n) (i : ℕ) (hi : n ≤ i) : ν.val.rowLen i = 0 := by
  by_contra h
  have hm : (i, 0) ∈ ν.val := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  have := YoungDiagram.mem_iff_lt_colLen.mp hm
  have := ν.property.2
  omega

lemma swbP_ps_succ {n : ℕ} (ν : Shape n) (i : ℕ) (hi : i < n) :
    swbP_ps ν (i+1) = swbP_ps ν i + ν.val.rowLen i := by
  unfold swbP_ps
  have hs : (Finset.univ.filter fun j : Fin n => j.val < i+1) =
      insert (⟨i, hi⟩ : Fin n) (Finset.univ.filter fun j : Fin n => j.val < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hs, Finset.sum_insert]
  · ring
  · simp

lemma swbP_antisymm {n : ℕ} (μ ν : Shape n) (h1 : ∀ k, swbP_ps ν k ≤ swbP_ps μ k)
    (h2 : ∀ k, swbP_ps μ k ≤ swbP_ps ν k) : μ = ν := by
  have he : ∀ k, swbP_ps μ k = swbP_ps ν k := fun k => le_antisymm (h2 k) (h1 k)
  have hr : ∀ i, μ.val.rowLen i = ν.val.rowLen i := by
    intro i
    by_cases hi : i < n
    · have a := swbP_ps_succ μ i hi
      have b := swbP_ps_succ ν i hi
      have c := he (i+1)
      have e := he i
      omega
    · rw [swbP_rowLen_eq_zero μ i (by omega), swbP_rowLen_eq_zero ν i (by omega)]
  apply Subtype.ext
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  change (i, j) ∈ μ.val ↔ (i, j) ∈ ν.val
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hr i]

lemma swbP_eval_one_pos {n : ℕ} (μ : Shape n) :
    1 ≤ MvPolynomial.eval (fun _ => (1 : ℝ)) (QAlgorithms.Schur.schurPolynomial μ) := by
  unfold QAlgorithms.Schur.schurPolynomial
  rw [map_sum]
  simp only [map_prod, MvPolynomial.eval_X, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  obtain ⟨T, ⟨hT, _⟩, _⟩ := (KWSpectrum.Estimator.highest_weight μ).1
  have : 1 ≤ (Finset.univ.filter (QAlgorithms.Schur.IsSemistandardFilling μ)).card :=
    Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩
  exact_mod_cast this

/-- Rigidity of Schur polynomials: a nonnegative integer combination of Schur polynomials
(in `n` variables, all shapes of size `n`) equal to `s_Λ` is trivial. -/
theorem schur_poly_rigid {n : ℕ} (Λ : Shape n) (r : Shape n → ℕ)
    (h : ∀ x : Fin n → ℝ, MvPolynomial.eval x (QAlgorithms.Schur.schurPolynomial Λ) =
      ∑ μ : Shape n, (r μ : ℝ) * MvPolynomial.eval x (QAlgorithms.Schur.schurPolynomial μ)) :
    ∀ μ, r μ = if μ = Λ then 1 else 0 := by
  classical
  have hpoly : QAlgorithms.Schur.schurPolynomial Λ =
      ∑ μ : Shape n, MvPolynomial.C (r μ : ℝ) * QAlgorithms.Schur.schurPolynomial μ := by
    apply MvPolynomial.funext
    intro x
    rw [h x, map_sum]
    simp only [map_mul, MvPolynomial.eval_C]
  have hcoeff : ∀ m, MvPolynomial.coeff m (QAlgorithms.Schur.schurPolynomial Λ) =
      ∑ μ : Shape n, (r μ : ℝ) * MvPolynomial.coeff m (QAlgorithms.Schur.schurPolynomial μ) := by
    intro m
    rw [hpoly, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul]
  -- (a) r μ > 0 ⇒ μ dominated by Λ
  have hdomΛ : ∀ μ, r μ ≠ 0 → ∀ k, swbP_ps μ k ≤ swbP_ps Λ k := by
    intro μ hμ
    apply swbP_dom
    rw [hcoeff]
    apply ne_of_gt
    have hle : (r μ : ℝ) * MvPolynomial.coeff (swbP_row μ) (QAlgorithms.Schur.schurPolynomial μ) ≤
        ∑ ν : Shape n, (r ν : ℝ) *
          MvPolynomial.coeff (swbP_row μ) (QAlgorithms.Schur.schurPolynomial ν) :=
      Finset.single_le_sum (f := fun ν => (r ν : ℝ) *
          MvPolynomial.coeff (swbP_row μ) (QAlgorithms.Schur.schurPolynomial ν))
        (fun ν _ => mul_nonneg (Nat.cast_nonneg _) (swbP_coeff_nonneg _ _)) (Finset.mem_univ μ)
    rw [swbP_coeff_self, mul_one] at hle
    have : (0 : ℝ) < r μ := by exact_mod_cast Nat.pos_of_ne_zero hμ
    linarith
  -- (b) r Λ = 1
  have hrΛ : r Λ = 1 := by
    have h1 := hcoeff (swbP_row Λ)
    rw [swbP_coeff_self, Finset.sum_eq_single Λ] at h1
    · rw [swbP_coeff_self, mul_one] at h1
      exact_mod_cast h1.symm
    · intro ν _ hν
      by_cases hr : r ν = 0
      · rw [hr, Nat.cast_zero, zero_mul]
      · have hc : MvPolynomial.coeff (swbP_row Λ) (QAlgorithms.Schur.schurPolynomial ν) = 0 := by
          by_contra hc
          exact hν (swbP_antisymm ν Λ (swbP_dom ν Λ hc) (hdomΛ ν hr))
        rw [hc, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- (c) evaluation at 1
  have he := h (fun _ => 1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Λ), hrΛ, Nat.cast_one, one_mul] at he
  have hz : ∑ μ ∈ Finset.univ.erase Λ, (r μ : ℝ) *
      MvPolynomial.eval (fun _ => (1 : ℝ)) (QAlgorithms.Schur.schurPolynomial μ) = 0 := by linarith
  have hnn : ∀ μ ∈ Finset.univ.erase Λ, 0 ≤ (r μ : ℝ) *
      MvPolynomial.eval (fun _ => (1 : ℝ)) (QAlgorithms.Schur.schurPolynomial μ) :=
    fun μ _ => mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (swbP_eval_one_pos μ))
  intro μ
  by_cases hμ : μ = Λ
  · rw [if_pos hμ, hμ, hrΛ]
  · rw [if_neg hμ]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz μ (Finset.mem_erase.mpr ⟨hμ, Finset.mem_univ _⟩)
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact_mod_cast h0
    · have := swbP_eval_one_pos μ
      linarith


end RandomDimReduction.Channel


-- ===== SWB_Core

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise Kronecker

namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma trace_kron {a b : Type} [Fintype a] [Fintype b] (A : Op a) (B : Op b) :
    (Matrix.kronecker A B).trace = A.trace * B.trace := Matrix.trace_kronecker A B

/-- Block lift `⊕_μ M_μ ⊗ 1`. -/
def liftK {n d : ℕ} {r s : Shape n → ℕ} (M : ∀ μ : Shape n, Matrix (Fin (r μ)) (Fin (s μ)) ℂ) :
    Matrix (Σ μ : Shape n, Fin (r μ) × Fin (weylDim d μ)) (Σ μ : Shape n, Fin (s μ) × Fin (weylDim d μ)) ℂ :=
  Matrix.blockDiagonal' fun μ => Matrix.kronecker (M μ) (1 : Op (Fin (weylDim d μ)))

lemma liftK_mul {n d : ℕ} {r s t : Shape n → ℕ} (M : ∀ μ : Shape n, Matrix (Fin (r μ)) (Fin (s μ)) ℂ)
    (N : ∀ μ : Shape n, Matrix (Fin (s μ)) (Fin (t μ)) ℂ) :
    liftK (d := d) M * liftK (d := d) N = liftK (d := d) (fun μ => M μ * N μ) := by
  unfold liftK
  rw [← Matrix.blockDiagonal'_mul]
  congr 1
  funext μ
  change (M μ ⊗ₖ (1 : Op (Fin (weylDim d μ)))) * (N μ ⊗ₖ (1 : Op (Fin (weylDim d μ)))) =
    (M μ * N μ) ⊗ₖ (1 : Op (Fin (weylDim d μ)))
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

lemma liftK_conjTranspose {n d : ℕ} {r s : Shape n → ℕ}
    (M : ∀ μ : Shape n, Matrix (Fin (r μ)) (Fin (s μ)) ℂ) :
    (liftK (d := d) M)ᴴ = liftK (d := d) (fun μ => (M μ)ᴴ) := by
  unfold liftK
  rw [Matrix.blockDiagonal'_conjTranspose]
  congr 1
  funext μ
  change (M μ ⊗ₖ (1 : Op (Fin (weylDim d μ))))ᴴ = (M μ)ᴴ ⊗ₖ (1 : Op (Fin (weylDim d μ)))
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

lemma liftK_one {n d : ℕ} {r : Shape n → ℕ} :
    liftK (d := d) (fun μ => (1 : Op (Fin (r μ)))) = 1 := by
  unfold liftK
  have : (fun μ : Shape n => Matrix.kronecker (1 : Op (Fin (r μ))) (1 : Op (Fin (weylDim d μ)))) =
      fun μ => 1 := by
    funext μ
    exact Matrix.one_kronecker_one
  rw [this]
  exact Matrix.blockDiagonal'_one

/-- Block diagonal `⊕_μ 1_{r μ} ⊗ ν_μ(A)`. -/
def nuBlocks {n d : ℕ} {κ : SpechtModel n} (S : SchurTransform κ d) (r : Shape n → ℕ)
    (A : Op (Fin d)) :
    Matrix (Σ μ : Shape n, Fin (r μ) × Fin (weylDim d μ)) (Σ μ : Shape n, Fin (r μ) × Fin (weylDim d μ)) ℂ :=
  Matrix.blockDiagonal' fun μ => Matrix.kronecker (1 : Op (Fin (r μ))) (S.nu μ A)

lemma liftK_nuBlocks {n d : ℕ} {κ : SpechtModel n} (S : SchurTransform κ d) {r s : Shape n → ℕ}
    (M : ∀ μ : Shape n, Matrix (Fin (r μ)) (Fin (s μ)) ℂ) (A : Op (Fin d)) :
    nuBlocks S r A * liftK (d := d) M = liftK (d := d) M * nuBlocks S s A := by
  unfold liftK nuBlocks
  rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1
  funext μ
  change ((1 : Op (Fin (r μ))) ⊗ₖ S.nu μ A) * (M μ ⊗ₖ (1 : Op (Fin (weylDim d μ)))) =
    (M μ ⊗ₖ (1 : Op (Fin (weylDim d μ)))) * ((1 : Op (Fin (s μ))) ⊗ₖ S.nu μ A)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

lemma tensor_conj_schur {n d : ℕ} {κ : SpechtModel n} (S : SchurTransform κ d) (A : Op (Fin d)) :
    S.U * tensor n A * S.Uᴴ = nuBlocks S spechtDim A := by
  have h := S.intertwines 1 A
  rw [tensorPermutation_one, Matrix.mul_one] at h
  have h2 : (fun lam => (κ.action lam 1 : Op (Fin (spechtDim lam)))) = fun lam => 1 := by
    funext lam; rw [map_one]; rfl
  rw [h]
  unfold nuBlocks
  congr 1
  funext lam
  rw [map_one]
  rfl

lemma tensor_mul_Uh {n d : ℕ} {κ : SpechtModel n} (S : SchurTransform κ d) (A : Op (Fin d)) :
    tensor n A * S.Uᴴ = S.Uᴴ * nuBlocks S spechtDim A := by
  rw [← tensor_conj_schur S A]
  simp only [← Matrix.mul_assoc, S.right_unitary, Matrix.one_mul]

/-- The tensor Young operator in Schur coordinates. -/
theorem young_schur {n d : ℕ} (hn : 0 < n) {κ : SpechtModel n} (S : SchurTransform κ d)
    (Λ : Shape n) (h : height Λ ≤ d) :
    S.U * QAlgorithms.Schur.tensorYoungOperator (shapeAt Λ h) * S.Uᴴ =
      liftK (d := d) (fun μ => youngK κ Λ μ) := by
  have hsp := spechtDim_pos_of_model hn κ
  change S.U * (∑ a ∈ QAlgorithms.Schur.rowPermutations Λ,
      ∑ b ∈ QAlgorithms.Schur.columnPermutations Λ,
        (((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ) • QAlgorithms.Schur.tensorPermutation d n (a*b)) * S.Uᴴ = _
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [schur_intertwines_permutation S hsp]
  ext ⟨μ, i⟩ ⟨ν, j⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, liftK, youngK]
  by_cases hμν : μ = ν
  · subst hμν
    simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, smul_eq_mul, mul_assoc]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hμν]

lemma Uh_conj_U {n d : ℕ} {κ : SpechtModel n} (S : SchurTransform κ d) (X : Op (Word n d)) :
    S.Uᴴ * (S.U * X * S.Uᴴ) * S.U = X := by
  simp only [← Matrix.mul_assoc, S.right_unitary, Matrix.one_mul]
  rw [Matrix.mul_assoc, S.right_unitary, Matrix.mul_one]

theorem schur_Z {n d : ℕ} (hn : 0 < n) {κ : SpechtModel n} (S : SchurTransform κ d)
    (Λ : Shape n) (h : height Λ ≤ d) :
    ∃ Z : Matrix (Word n d) (Σ μ : Shape n, Fin (rk (youngK κ Λ μ)) × Fin (weylDim d μ)) ℂ,
      Zᴴ * Z = 1 ∧
      (∃ X1 : Matrix (Σ μ : Shape n, Fin (rk (youngK κ Λ μ)) × Fin (weylDim d μ)) (Word n d) ℂ,
        QAlgorithms.Schur.tensorYoungOperator (shapeAt Λ h) = Z * X1) ∧
      (∃ X2 : Matrix (Word n d) (Σ μ : Shape n, Fin (rk (youngK κ Λ μ)) × Fin (weylDim d μ)) ℂ,
        Z = QAlgorithms.Schur.tensorYoungOperator (shapeAt Λ h) * X2) ∧
      ∀ A : Op (Fin d), tensor n A * Z = Z * nuBlocks S (fun μ => rk (youngK κ Λ μ)) A := by
  choose J hJ1 hJ2 C hC using fun μ => range_isometry (youngK κ Λ μ)
  have hY : QAlgorithms.Schur.tensorYoungOperator (shapeAt Λ h) =
      S.Uᴴ * liftK (d := d) (fun μ => youngK κ Λ μ) * S.U := by
    rw [← young_schur hn S Λ h, Uh_conj_U]
  refine ⟨S.Uᴴ * liftK (d := d) J, ?_,
    ⟨liftK (d := d) (fun μ => (J μ)ᴴ * youngK κ Λ μ) * S.U, ?_⟩,
    ⟨S.Uᴴ * liftK (d := d) C, ?_⟩, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc S.U, S.left_unitary, Matrix.one_mul, liftK_conjTranspose, liftK_mul]
    have : (fun μ => (J μ)ᴴ * J μ) = fun μ => (1 : Op (Fin (rk (youngK κ Λ μ)))) := funext hJ1
    rw [this]
    exact liftK_one
  · rw [hY, Matrix.mul_assoc S.Uᴴ (liftK J), ← Matrix.mul_assoc (liftK J), liftK_mul]
    have : (fun μ => J μ * ((J μ)ᴴ * youngK κ Λ μ)) = fun μ => youngK κ Λ μ :=
      funext fun μ => (hJ2 μ).symm
    rw [this, Matrix.mul_assoc]
  · rw [hY, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc S.U, S.left_unitary,
      Matrix.one_mul, liftK_mul]
    have : (fun μ => youngK κ Λ μ * C μ) = J := funext fun μ => (hC μ).symm
    rw [this]
  · intro A
    rw [← Matrix.mul_assoc, tensor_mul_Uh, Matrix.mul_assoc, liftK_nuBlocks, ← Matrix.mul_assoc]

theorem trace_polyRep_schur {n d : ℕ} (hn : 0 < n) {κ : SpechtModel n} (S : SchurTransform κ d)
    (Λ : Shape n) (h : height Λ ≤ d) (A : Op (Fin d)) :
    LinearMap.trace ℂ _ (QAlgorithms.Schur.polynomialRepresentation (shapeAt Λ h) A) =
      ∑ μ, (rk (youngK κ Λ μ) : ℂ) * (S.nu μ A).trace := by
  obtain ⟨Z, hZ, ⟨X1, h1⟩, ⟨X2, h2⟩, hT⟩ := schur_Z hn S Λ h
  rw [show QAlgorithms.Schur.polynomialRepresentation (shapeAt Λ h) A =
      compr (QAlgorithms.Schur.schurModule (shapeAt Λ h)) (tensor n A) from rfl,
    trace_compr_of_isometry (QAlgorithms.Schur.schurModule (shapeAt Λ h))
      (QAlgorithms.Schur.tensorYoungOperator (shapeAt Λ h)) rfl Z hZ X1 h1 X2 h2, Matrix.mul_assoc, hT A, ← Matrix.mul_assoc,
    hZ, Matrix.one_mul]
  unfold nuBlocks
  rw [Matrix.trace_blockDiagonal']
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [trace_kron, Matrix.trace_one, Fintype.card_fin]

theorem trace_nu {n d : ℕ} (hn : 0 < n) {κ : SpechtModel n} (S : SchurTransform κ d)
    (μ : Shape n) (h : height μ ≤ d) (A : Op (Fin d)) :
    (S.nu μ A).trace =
      LinearMap.trace ℂ _ (QAlgorithms.Schur.polynomialRepresentation (shapeAt μ h) A) := by
  have h17 := KWSpectrum.Estimator.eq_17 (shapeAt μ h) A
  have hf : (Module.finrank ℂ (QAlgorithms.Schur.spechtSpace (shapeAt μ h)) : ℂ) = spechtDim μ := rfl
  rw [hf] at h17
  have hpos : (spechtDim μ : ℂ) ≠ 0 := by exact_mod_cast (spechtDim_pos_of_model hn κ μ).ne'
  have hi : QAlgorithms.Schur.isotypicProjector (shapeAt μ h) = isotypic d μ := by
    rw [isotypic, dif_pos h]
  have key : (QAlgorithms.piKron n A * QAlgorithms.Schur.isotypicProjector (shapeAt μ h)).trace =
      (S.nu μ A).trace * (spechtDim μ : ℂ) := by
    rw [hi]
    change (tensor n A * isotypic d μ).trace = _
    have e1 : (tensor n A * isotypic d μ).trace =
        ((S.U * tensor n A * S.Uᴴ) * (S.U * isotypic d μ * S.Uᴴ)).trace := by
      rw [show (S.U * tensor n A * S.Uᴴ) * (S.U * isotypic d μ * S.Uᴴ) =
          S.U * (tensor n A * isotypic d μ) * S.Uᴴ by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S.Uᴴ S.U, S.right_unitary,
          Matrix.one_mul]]
      rw [Matrix.trace_mul_cycle, S.right_unitary, Matrix.one_mul]
    rw [e1, tensor_conj_schur, schur_isotypic hn S, nuBlocks, schurSector,
      ← Matrix.blockDiagonal'_mul, Matrix.trace_blockDiagonal', Finset.sum_eq_single μ]
    · rw [if_pos rfl, Matrix.mul_one, trace_kron, Matrix.trace_one, Fintype.card_fin,
        mul_comm]
    · intro ν _ hν
      rw [if_neg hν, Matrix.mul_zero, Matrix.trace_zero]
    · intro hμ; exact absurd (Finset.mem_univ μ) hμ
  rw [key] at h17
  exact mul_right_cancel₀ hpos h17

lemma shapeAt_self {n : ℕ} (Λ : Shape n) (h : height Λ ≤ n) : shapeAt Λ h = Λ := rfl

theorem youngK_rk {n : ℕ} (hn : 0 < n) (κ : SpechtModel n) (S' : SchurTransform κ n)
    (Λ μ : Shape n) : rk (youngK κ Λ μ) = if μ = Λ then 1 else 0 := by
  apply schur_poly_rigid Λ (fun μ => rk (youngK κ Λ μ))
  intro x
  have hdiag (ν : Shape n) :
      LinearMap.trace ℂ _ (QAlgorithms.Schur.polynomialRepresentation (shapeAt ν ν.2.2)
        (Matrix.diagonal fun j => (x j : ℂ))) =
        ((MvPolynomial.eval x (QAlgorithms.Schur.schurPolynomial ν) : ℝ) : ℂ) := by
    have := KWSpectrum.Estimator.eq_20 (shapeAt ν ν.2.2) 1 (one_mem _) x
    rw [Matrix.one_mul, star_one, Matrix.mul_one] at this
    exact this
  have ht := trace_polyRep_schur hn S' Λ Λ.2.2 (Matrix.diagonal fun j => (x j : ℂ))
  rw [hdiag Λ] at ht
  have hν : ∀ ν : Shape n, (S'.nu ν (Matrix.diagonal fun j => (x j : ℂ))).trace =
      ((MvPolynomial.eval x (QAlgorithms.Schur.schurPolynomial ν) : ℝ) : ℂ) :=
    fun ν => (trace_nu hn S' ν ν.2.2 _).trans (hdiag ν)
  simp_rw [hν] at ht
  apply Complex.ofReal_injective
  rw [ht]
  push_cast
  rfl

end RandomDimReduction.Channel


-- ===== SWB_KeyP

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Selector of the unique nonzero block. -/
def selF {n d : ℕ} (r : Shape n → ℕ) (Λ : Shape n) :
    Matrix (Σ μ : Shape n, Fin (r μ) × Fin (weylDim d μ)) (Fin (weylDim d Λ)) ℂ :=
  fun x k => if x.1 = Λ ∧ x.2.2.val = k.val then 1 else 0

lemma selF_isometry {n d : ℕ} (r : Shape n → ℕ) (Λ : Shape n) (hr : ∀ μ, r μ = if μ = Λ then 1 else 0) :
    (selF (d := d) r Λ)ᴴ * selF (d := d) r Λ = 1 := by
  ext k k'
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single Λ]
  · have h1 : r Λ = 1 := by rw [hr]; simp
    simp only [selF, Matrix.conjTranspose_apply, true_and, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (r Λ))]
    · rw [Finset.sum_eq_single (⟨k.val, k.2⟩ : Fin (weylDim d Λ))]
      · simp [Matrix.one_apply, Fin.ext_iff]
      · intro j _ hj
        have : j.val ≠ k.val := fun h => hj (Fin.ext h)
        simp [this]
      · simp
    · intro a _ ha
      exact absurd (Fin.ext (by omega)) ha
    · simp
  · intro μ _ hμ
    simp [selF, hμ]
  · simp

lemma selF_coisometry {n d : ℕ} (r : Shape n → ℕ) (Λ : Shape n) (hr : ∀ μ, r μ = if μ = Λ then 1 else 0) :
    selF (d := d) r Λ * (selF (d := d) r Λ)ᴴ = 1 := by
  ext ⟨μ, a, j⟩ ⟨μ', a', j'⟩
  have hμ : μ = Λ := by
    by_contra h
    have h0 := a.isLt
    have h2 := hr μ
    rw [if_neg h] at h2
    omega
  have hμ' : μ' = Λ := by
    by_contra h
    have h0 := a'.isLt
    have h2 := hr μ'
    rw [if_neg h] at h2
    omega
  subst hμ
  subst hμ'
  have h1 : r μ' = 1 := by rw [hr]; simp
  have ha : a = a' := Fin.ext (by omega)
  subst ha
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨j.val, j.2⟩ : Fin (weylDim d μ'))]
  · by_cases hj : j = j'
    · subst hj; simp [selF]
    · have : j.val ≠ j'.val := fun h => hj (Fin.ext h)
      rw [Matrix.one_apply_ne (by simp [hj])]
      simp [selF, this, Ne.symm this]
  · intro k _ hk
    have : j.val ≠ k.val := fun h => hk (Fin.ext h.symm)
    simp [selF, this]
  · simp

lemma nuBlocks_selF {n d : ℕ} {κ : SpechtModel n} (S : SchurTransform κ d) (r : Shape n → ℕ)
    (Λ : Shape n) (A : Op (Fin d)) :
    nuBlocks S r A * selF (d := d) r Λ = selF (d := d) r Λ * S.nu Λ A := by
  ext ⟨μ, a, j⟩ k
  by_cases hμ : μ = Λ
  · subst hμ
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single μ, Matrix.mul_apply,
      Finset.sum_eq_single (⟨j.val, j.2⟩ : Fin (weylDim d μ))]
    · simp only [nuBlocks, selF, Matrix.blockDiagonal'_apply_eq, Fintype.sum_prod_type,
        true_and, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single (⟨k.val, k.2⟩ : Fin (weylDim d μ))]
      · simp
      · intro j' _ hj'
        have : j'.val ≠ k.val := fun h => hj' (Fin.ext h)
        simp [this]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro k' _ hk'
      have : j.val ≠ k'.val := fun h => hk' (Fin.ext h.symm)
      simp [selF, this]
    · simp
    · intro ν _ hν
      apply Finset.sum_eq_zero
      intro x _
      simp [nuBlocks, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hν)]
    · simp
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro x _; simp [selF, hμ]
    · intro x _
      by_cases hx : x.1 = μ
      · simp [selF, hx, hμ]
      · obtain ⟨ν, y⟩ := x
        simp only at hx
        simp [nuBlocks, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hx)]

theorem key_V {n d : ℕ} (hn : 0 < n) (κ : SpechtModel n) (S' : SchurTransform κ n)
    (S : SchurTransform κ d) (Λ : Shape n) (h : height Λ ≤ d) :
    ∃ V : Matrix (Word n d) (Fin (weylDim d Λ)) ℂ, Vᴴ * V = 1 ∧
      (∃ X1 : Matrix (Fin (weylDim d Λ)) (Word n d) ℂ,
        QAlgorithms.Schur.tensorYoungOperator (shapeAt Λ h) = V * X1) ∧
      (∃ X2 : Matrix (Word n d) (Fin (weylDim d Λ)) ℂ,
        V = QAlgorithms.Schur.tensorYoungOperator (shapeAt Λ h) * X2) ∧
      ∀ A : Op (Fin d), tensor n A * V = V * S.nu Λ A := by
  obtain ⟨Z, hZ, ⟨X1, h1⟩, ⟨X2, h2⟩, hT⟩ := schur_Z hn S Λ h
  have hr := youngK_rk hn κ S' Λ
  set F := selF (d := d) (fun μ => rk (youngK κ Λ μ)) Λ
  refine ⟨Z * F, ?_, ⟨Fᴴ * X1, ?_⟩, ⟨X2 * F, ?_⟩, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, hZ, Matrix.one_mul]
    exact selF_isometry _ Λ hr
  · rw [h1, Matrix.mul_assoc, ← Matrix.mul_assoc F, selF_coisometry _ Λ hr, Matrix.one_mul]
  · rw [← Matrix.mul_assoc, ← h2]
  · intro A
    rw [← Matrix.mul_assoc, hT, Matrix.mul_assoc, nuBlocks_selF, ← Matrix.mul_assoc]

end RandomDimReduction.Channel


-- ===== SWB_Key

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Words on cells versus words on positions, through the public cell numbering. -/
def wordEquiv {n d : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    (MixedCloning.Optimal.Cell lam.val → Fin d) ≃ (Fin n → Fin d) :=
  Equiv.arrowCongr (QAlgorithms.Schur.cellNumbering lam) (Equiv.refl _)

lemma wordEquiv_apply {n d : ℕ} (lam : QAlgorithms.Schur.Partition d n)
    (w : MixedCloning.Optimal.Cell lam.val → Fin d) :
    wordEquiv lam w = w ∘ (QAlgorithms.Schur.cellNumbering lam).symm := rfl

lemma cellTensor_eq {n d : ℕ} (lam : QAlgorithms.Schur.Partition d n) (A : Op (Fin d)) :
    MixedCloning.Optimal.cellTensor lam.val A =
      (tensor n A).submatrix (wordEquiv lam) (wordEquiv lam) := by
  ext i j
  simp only [MixedCloning.Optimal.cellTensor, Matrix.submatrix_apply, tensor, wordEquiv_apply,
    Function.comp_apply]
  exact (Equiv.prod_comp (QAlgorithms.Schur.cellNumbering lam).symm
    (fun c => A (i c) (j c))).symm

lemma permCongr_symm_apply' {α β : Type} (e : α ≃ β) (p : Equiv.Perm α) (x : β) :
    (e.permCongr p).symm x = e (p.symm (e.symm x)) := rfl

lemma cellPermutation_eq {n d : ℕ} (lam : QAlgorithms.Schur.Partition d n)
    (p : Equiv.Perm (MixedCloning.Optimal.Cell lam.val))
    (i j : MixedCloning.Optimal.Cell lam.val → Fin d) :
    MixedCloning.Optimal.cellPermutation lam.val d p i j =
      QAlgorithms.Schur.tensorPermutation d n ((QAlgorithms.Schur.cellNumbering lam).permCongr p)
        (wordEquiv lam i) (wordEquiv lam j) := by
  simp only [MixedCloning.Optimal.cellPermutation, QAlgorithms.Schur.tensorPermutation,
    Matrix.of_apply, wordEquiv_apply]
  congr 1
  apply propext
  constructor
  · intro h; subst h; funext t; simp [permCongr_symm_apply']
  · intro h
    funext c
    have := congrFun h (QAlgorithms.Schur.cellNumbering lam c)
    simpa [permCongr_symm_apply'] using this

lemma youngOperator_eq {n d : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    MixedCloning.Optimal.youngOperator lam.val d =
      (QAlgorithms.Schur.tensorYoungOperator lam).submatrix (wordEquiv lam) (wordEquiv lam) := by
  have hrow : QAlgorithms.Schur.rowPermutations lam =
      (Finset.univ.filter (fun p : Equiv.Perm (MixedCloning.Optimal.Cell lam.val) =>
        ∀ c, (p c).val.1 = c.val.1)).map (QAlgorithms.Schur.cellNumbering lam).permCongr.toEmbedding := by
    ext π
    simp only [QAlgorithms.Schur.rowPermutations, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map_equiv, Equiv.permCongr_symm, Equiv.permCongr_apply, Equiv.symm_symm]
    constructor
    · intro h c; have := h (QAlgorithms.Schur.cellNumbering lam c); simpa using this
    · intro h i; have := h ((QAlgorithms.Schur.cellNumbering lam).symm i); simpa using this
  have hcol : QAlgorithms.Schur.columnPermutations lam =
      (Finset.univ.filter (fun p : Equiv.Perm (MixedCloning.Optimal.Cell lam.val) =>
        ∀ c, (p c).val.2 = c.val.2)).map (QAlgorithms.Schur.cellNumbering lam).permCongr.toEmbedding := by
    ext π
    simp only [QAlgorithms.Schur.columnPermutations, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map_equiv, Equiv.permCongr_symm, Equiv.permCongr_apply, Equiv.symm_symm]
    constructor
    · intro h c; have := h (QAlgorithms.Schur.cellNumbering lam c); simpa using this
    · intro h i; have := h ((QAlgorithms.Schur.cellNumbering lam).symm i); simpa using this
  ext i j
  simp only [MixedCloning.Optimal.youngOperator, QAlgorithms.Schur.tensorYoungOperator,
    Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, hrow, hcol, Finset.sum_map,
    Equiv.coe_toEmbedding, cellPermutation_eq, Equiv.Perm.sign_permCongr, Equiv.permCongr_mul]

/-- Key lemma: the representation `q` on our Schur module is unitarily equivalent to the
`Λ`-block `ν_Λ` of any Schur transform. -/
theorem key_q {n d : ℕ} (hn : 0 < n) (κ : SpechtModel n) (S' : SchurTransform κ n)
    (S : SchurTransform κ d) (Λ : Shape n) (h : height Λ ≤ d)
    (b : MixedCloning.Optimal.SchurBasis Λ.val d) :
    ∃ W : Matrix (MixedCloning.Optimal.SchurIndex Λ.val d) (Fin (weylDim d Λ)) ℂ,
      W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
      ∀ A : Op (Fin d), MixedCloning.Optimal.q Λ.val b A = W * S.nu Λ A * Wᴴ := by
  obtain ⟨V, hV, ⟨X1, h1⟩, ⟨X2, h2⟩, hT⟩ := key_V hn κ S' S Λ h
  obtain ⟨ew, hY, hTt⟩ : ∃ ew : (MixedCloning.Optimal.Cell Λ.val → Fin d) ≃ (Fin n → Fin d),
      MixedCloning.Optimal.youngOperator Λ.val d =
        (QAlgorithms.Schur.tensorYoungOperator (shapeAt Λ h)).submatrix ew ew ∧
      ∀ A : Op (Fin d), MixedCloning.Optimal.cellTensor Λ.val A = (tensor n A).submatrix ew ew :=
    ⟨wordEquiv (shapeAt Λ h), youngOperator_eq (shapeAt Λ h), cellTensor_eq (shapeAt Λ h)⟩
  set Y := MixedCloning.Optimal.youngOperator Λ.val d
  let Vt : Matrix (MixedCloning.Optimal.Cell Λ.val → Fin d) (Fin (weylDim d Λ)) ℂ :=
    V.submatrix ew id
  have hVt : Vtᴴ * Vt = 1 := by
    simp only [Vt, Matrix.conjTranspose_submatrix]
    rw [Matrix.submatrix_mul_equiv Vᴴ V id ew id, hV, Matrix.submatrix_id_id]
  have hV1 : Y = Vt * X1.submatrix id ew := by
    rw [hY, h1]
    exact (Matrix.submatrix_mul_equiv V X1 ew (Equiv.refl _) ew).symm
  have hV2 : Vt = Y * X2.submatrix ew id := by
    rw [hY]
    simp only [Vt]
    rw [Matrix.submatrix_mul_equiv _ X2 ew ew id, ← h2]
  have hVT (A : Op (Fin d)) : MixedCloning.Optimal.cellTensor Λ.val A * Vt = Vt * S.nu Λ A := by
    rw [hTt]
    simp only [Vt]
    rw [Matrix.submatrix_mul_equiv _ V ew ew id, hT A]
    exact (Matrix.submatrix_mul_equiv V (S.nu Λ A) ew (Equiv.refl _) id)
  set B := basisMatrix b
  obtain ⟨h3, C, h4⟩ := range_factor b Y rfl
  have hB := basisMatrix_isometry b
  have hp : B * Bᴴ = Vt * Vtᴴ := proj_eq B Vt Y hB hVt _ hV1 _ hV2 _ h3 C h4
  refine ⟨Bᴴ * Vt, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Bᴴ * Vt * (Vtᴴ * B) = Bᴴ * (Vt * Vtᴴ) * B := by simp only [Matrix.mul_assoc]
      _ = (Bᴴ * B) * (Bᴴ * B) := by rw [← hp]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hB, Matrix.one_mul]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Vtᴴ * B * (Bᴴ * Vt) = Vtᴴ * (B * Bᴴ) * Vt := by simp only [Matrix.mul_assoc]
      _ = (Vtᴴ * Vt) * (Vtᴴ * Vt) := by rw [hp]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVt, Matrix.one_mul]
  · intro A
    have hq : MixedCloning.Optimal.q Λ.val b A =
        Bᴴ * MixedCloning.Optimal.cellTensor Λ.val A * B := toMatrix_compr b _
    rw [hq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Bᴴ * MixedCloning.Optimal.cellTensor Λ.val A * B
        = Bᴴ * MixedCloning.Optimal.cellTensor Λ.val A * (B * Bᴴ) * B := by
          rw [Matrix.mul_assoc _ (B * Bᴴ), Matrix.mul_assoc B, hB, Matrix.mul_one]
      _ = Bᴴ * (MixedCloning.Optimal.cellTensor Λ.val A * Vt) * Vtᴴ * B := by
          rw [hp]; simp only [Matrix.mul_assoc]
      _ = Bᴴ * Vt * S.nu Λ A * (Vtᴴ * B) := by
          rw [hVT]; simp only [Matrix.mul_assoc]

end RandomDimReduction.Channel


-- ===== SWB_Twirl

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma swbT_continuous_tensor {a b : Type} (n : ℕ) : Continuous (tensor (a := a) (b := b) n) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_finsetProd _ fun t _ => (continuous_apply (j t)).comp (continuous_apply (i t))

/-- Schur coordinates of a tensor power. -/
lemma swbT_block {n d : ℕ} {κ : SpechtModel n} (S : SchurTransform κ d) (A : Op (Fin d)) :
    S.U * tensor n A * S.Uᴴ =
      Matrix.blockDiagonal' (fun lam => Matrix.kronecker (1 : Op (Fin (spechtDim lam))) (S.nu lam A)) := by
  have h := S.intertwines 1 A
  rw [tensorPermutation_one, Matrix.mul_one] at h
  rw [h]
  congr 1
  funext lam
  rw [map_one]
  rfl

/-- Embedding of the `Λ`-Weyl factor (first Specht coordinate) into Schur coordinates. -/
def swbT_iota {n : ℕ} (d : ℕ) (Λ : Shape n) : Matrix (SchurIndex n d) (Fin (weylDim d Λ)) ℂ :=
  fun p k => if p.1 = Λ ∧ p.2.1.val = 0 ∧ p.2.2.val = k.val then 1 else 0

lemma swbT_iota_star {n d : ℕ} (Λ : Shape n) (p : SchurIndex n d) (k : Fin (weylDim d Λ)) :
    star (swbT_iota d Λ p k) = swbT_iota d Λ p k := by
  unfold swbT_iota
  split_ifs <;> simp

lemma swbT_sum_iota {n d : ℕ} (Λ : Shape n) (h : 0 < spechtDim Λ) (j : Fin (weylDim d Λ))
    (F : SchurIndex n d → ℂ) :
    ∑ p, swbT_iota d Λ p j * F p = F ⟨Λ, (⟨0, h⟩, j)⟩ := by
  rw [Finset.sum_eq_single ⟨Λ, (⟨0, h⟩, j)⟩]
  · simp [swbT_iota]
  · rintro ⟨μ, i, j'⟩ _ hne
    unfold swbT_iota
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2, h3⟩
    apply hne
    simp only at h1 h2 h3
    subst h1
    have hi : i = ⟨0, h⟩ := Fin.ext h2
    have hj : j' = j := Fin.ext h3
    subst hi hj
    rfl
  · intro hh
    exact absurd (Finset.mem_univ _) hh

lemma swbT_sum_iota' {n d : ℕ} (Λ : Shape n) (h : 0 < spechtDim Λ) (j : Fin (weylDim d Λ))
    (F : SchurIndex n d → ℂ) :
    ∑ p, F p * swbT_iota d Λ p j = F ⟨Λ, (⟨0, h⟩, j)⟩ := by
  simp_rw [mul_comm (F _)]
  exact swbT_sum_iota Λ h j F

lemma swbT_sandwich {n d : ℕ} (Λ M : Shape n) (hΛ : 0 < spechtDim Λ) (hM : 0 < spechtDim M)
    (G : Op (SchurIndex n d)) (j : Fin (weylDim d Λ)) (k : Fin (weylDim d M)) :
    ((swbT_iota d Λ)ᴴ * G * swbT_iota d M) j k = G ⟨Λ, (⟨0, hΛ⟩, j)⟩ ⟨M, (⟨0, hM⟩, k)⟩ := by
  rw [Matrix.mul_apply]
  have h1 : ∀ q, ((swbT_iota d Λ)ᴴ * G) j q = G ⟨Λ, (⟨0, hΛ⟩, j)⟩ q := by
    intro q
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, swbT_iota_star]
    exact swbT_sum_iota Λ hΛ j (fun p => G p q)
  simp only [h1]
  exact swbT_sum_iota' M hM k _

lemma swbT_iota_isometry {n d : ℕ} (Λ : Shape n) (hΛ : 0 < spechtDim Λ) :
    (swbT_iota d Λ)ᴴ * swbT_iota d Λ = 1 := by
  ext j k
  have h := swbT_sandwich (d := d) Λ Λ hΛ hΛ 1 j k
  rw [Matrix.mul_one] at h
  rw [h]
  simp [Matrix.one_apply]

lemma swbT_block_iota {n d : ℕ} (Λ : Shape n) (hΛ : 0 < spechtDim Λ)
    (N : ∀ μ : Shape n, Op (Fin (weylDim d μ))) :
    Matrix.blockDiagonal' (fun μ => Matrix.kronecker (1 : Op (Fin (spechtDim μ))) (N μ)) *
      swbT_iota d Λ = swbT_iota d Λ * N Λ := by
  ext ⟨μ, i, j⟩ k
  rw [Matrix.mul_apply, swbT_sum_iota' Λ hΛ k, Matrix.mul_apply]
  by_cases hμ : μ = Λ
  · subst hμ
    simp only [Matrix.blockDiagonal'_apply_eq, Matrix.kronecker, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hi : i = ⟨0, hΛ⟩
      · subst hi
        simp [swbT_iota]
      · have hi' : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
        simp [swbT_iota, Matrix.one_apply, hi, hi']
    · intro a _ ha
      have : j.val ≠ a.val := fun h0 => ha (Fin.ext h0).symm
      simp [swbT_iota, this]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hμ]
    simp [swbT_iota, hμ]

theorem nu_unitary {n d : ℕ} (hn : 0 < n) {κ : SpechtModel n} (S : SchurTransform κ d)
    (Λ : Shape n) (V : Matrix.unitaryGroup (Fin d) ℂ) :
    S.nu Λ (V : Op (Fin d)) * (S.nu Λ (V : Op (Fin d)))ᴴ = 1 ∧
      (S.nu Λ (V : Op (Fin d)))ᴴ * S.nu Λ (V : Op (Fin d)) = 1 := by
  have hΛ := spechtDim_pos_of_model hn κ Λ
  set B := Matrix.blockDiagonal' (fun lam => Matrix.kronecker (1 : Op (Fin (spechtDim lam)))
    (S.nu lam (V : Op (Fin d)))) with hB
  have hV1 : (V : Op (Fin d)) * (V : Op (Fin d))ᴴ = 1 := Unitary.coe_mul_star_self V
  have hV2 : (V : Op (Fin d))ᴴ * (V : Op (Fin d)) = 1 := Unitary.coe_star_mul_self V
  have hT1 : tensor n (V : Op (Fin d)) * (tensor n (V : Op (Fin d)))ᴴ = 1 := by
    rw [← tensor_conjTranspose, ← tensor_mul, hV1, tensor_one]
  have hT2 : (tensor n (V : Op (Fin d)))ᴴ * tensor n (V : Op (Fin d)) = 1 := by
    rw [← tensor_conjTranspose, ← tensor_mul, hV2, tensor_one]
  have hBdef : B = S.U * tensor n (V : Op (Fin d)) * S.Uᴴ := (swbT_block S _).symm
  have hBc : Bᴴ = S.U * (tensor n (V : Op (Fin d)))ᴴ * S.Uᴴ := by
    rw [hBdef]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hB1 : B * Bᴴ = 1 := by
    rw [hBc, hBdef]
    calc S.U * tensor n (V : Op (Fin d)) * S.Uᴴ * (S.U * (tensor n (V : Op (Fin d)))ᴴ * S.Uᴴ)
        = S.U * tensor n (V : Op (Fin d)) * (S.Uᴴ * S.U) * (tensor n (V : Op (Fin d)))ᴴ * S.Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [S.right_unitary, Matrix.mul_one, Matrix.mul_assoc S.U, hT1, Matrix.mul_one,
            S.left_unitary]
  have hB2 : Bᴴ * B = 1 := by
    rw [hBc, hBdef]
    calc S.U * (tensor n (V : Op (Fin d)))ᴴ * S.Uᴴ * (S.U * tensor n (V : Op (Fin d)) * S.Uᴴ)
        = S.U * (tensor n (V : Op (Fin d)))ᴴ * (S.Uᴴ * S.U) * tensor n (V : Op (Fin d)) * S.Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [S.right_unitary, Matrix.mul_one, Matrix.mul_assoc S.U, hT2, Matrix.mul_one,
            S.left_unitary]
  have hι := swbT_iota_isometry (d := d) Λ hΛ
  have hBι : B * swbT_iota d Λ = swbT_iota d Λ * S.nu Λ (V : Op (Fin d)) :=
    swbT_block_iota Λ hΛ (fun μ => S.nu μ (V : Op (Fin d)))
  -- B† ι = ι ν†
  have hBcι : Bᴴ * swbT_iota d Λ = swbT_iota d Λ * (S.nu Λ (V : Op (Fin d)))ᴴ := by
    have := swbT_block_iota (d := d) Λ hΛ (fun μ => (S.nu μ (V : Op (Fin d)))ᴴ)
    rw [← this, hB, Matrix.blockDiagonal'_conjTranspose]
    congr 2
    funext lam
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Matrix.one_apply, star_mul', apply_ite star, star_one, star_zero]
    by_cases hac : a = c
    · subst hac; simp
    · simp [hac, Ne.symm hac]
  constructor
  · calc S.nu Λ (V : Op (Fin d)) * (S.nu Λ (V : Op (Fin d)))ᴴ
        = (swbT_iota d Λ)ᴴ * (swbT_iota d Λ * S.nu Λ (V : Op (Fin d)) *
            (S.nu Λ (V : Op (Fin d)))ᴴ) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hι, Matrix.one_mul]
      _ = (swbT_iota d Λ)ᴴ * (B * (Bᴴ * swbT_iota d Λ)) := by
          rw [hBcι, ← Matrix.mul_assoc B, hBι]
      _ = 1 := by rw [← Matrix.mul_assoc B, hB1, Matrix.one_mul, hι]
  · calc (S.nu Λ (V : Op (Fin d)))ᴴ * S.nu Λ (V : Op (Fin d))
        = (swbT_iota d Λ)ᴴ * (swbT_iota d Λ * (S.nu Λ (V : Op (Fin d)))ᴴ *
            S.nu Λ (V : Op (Fin d))) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hι, Matrix.one_mul]
      _ = (swbT_iota d Λ)ᴴ * (Bᴴ * (B * swbT_iota d Λ)) := by
          rw [hBι, ← Matrix.mul_assoc Bᴴ, hBcι]
      _ = 1 := by rw [← Matrix.mul_assoc Bᴴ, hB2, Matrix.one_mul, hι]


lemma swbT_continuous_conj {n d : ℕ} (Z : Op (Word n d)) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      tensor n (U : Op (Fin d)) * Z * (tensor n (U : Op (Fin d)))ᴴ) := by
  have hT : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => tensor n (U : Op (Fin d))) :=
    (swbT_continuous_tensor (a := Fin d) (b := Fin d) n).comp continuous_subtype_val
  exact (hT.matrix_mul continuous_const).matrix_mul hT.matrix_conjTranspose

/-- The twirl of `ν_Λ ⋅ X ⋅ ν_M†` read off from Lemma 5.4. -/
lemma swbT_twirl_sandwich {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) {κ : SpechtModel n}
    (S : SchurTransform κ d) (Λ M : Shape n)
    (X : Matrix (Fin (weylDim d Λ)) (Fin (weylDim d M)) ℂ) :
    ∫ U, S.nu Λ (U : Op (Fin d)) * X * (S.nu M (U : Op (Fin d)))ᴴ ∂MixedCloning.Optimal.haar d =
      (swbT_iota d Λ)ᴴ *
        twirlBlocks S (S.Uᴴ * (swbT_iota d Λ * X * (swbT_iota d M)ᴴ) * S.U) * swbT_iota d M := by
  have hΛ := spechtDim_pos_of_model hn κ Λ
  have hM := spechtDim_pos_of_model hn κ M
  set G := swbT_iota d Λ * X * (swbT_iota d M)ᴴ with hG
  set Z := S.Uᴴ * G * S.U with hZ
  let Φl : (Word n d → Word n d → ℂ) →ₗ[ℂ] Matrix (Fin (weylDim d Λ)) (Fin (weylDim d M)) ℂ :=
    { toFun := fun Y => (swbT_iota d Λ)ᴴ * (S.U * Matrix.of Y * S.Uᴴ) * swbT_iota d M
      map_add' := by
        intro Y Y'
        change (swbT_iota d Λ)ᴴ * (S.U * Matrix.of (Y + Y') * S.Uᴴ) * swbT_iota d M = _
        rw [show Matrix.of (Y + Y') = Matrix.of Y + Matrix.of Y' from rfl]
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro c Y
        change (swbT_iota d Λ)ᴴ * (S.U * Matrix.of (c • Y) * S.Uᴴ) * swbT_iota d M = _
        rw [show Matrix.of (c • Y) = c • Matrix.of Y from rfl]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
        rfl }
  let Φ := LinearMap.toContinuousLinearMap Φl
  have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      S.nu Λ (U : Op (Fin d)) * X * (S.nu M (U : Op (Fin d)))ᴴ =
        Φ (Matrix.of.symm (tensor n (U : Op (Fin d)) * Z * (tensor n (U : Op (Fin d)))ᴴ)) := by
    intro U
    have hBΛ := swbT_block_iota (d := d) Λ hΛ (fun μ => S.nu μ (U : Op (Fin d)))
    have hBM := swbT_block_iota (d := d) M hM (fun μ => S.nu μ (U : Op (Fin d)))
    rw [← swbT_block S] at hBΛ hBM
    have hBMc := congrArg Matrix.conjTranspose hBM
    rw [Matrix.conjTranspose_mul (S.U * tensor n (U : Op (Fin d)) * S.Uᴴ) (swbT_iota d M),
      Matrix.conjTranspose_mul (swbT_iota d M) (S.nu M (U : Op (Fin d)))] at hBMc
    have hBc : (S.U * tensor n (U : Op (Fin d)) * S.Uᴴ)ᴴ =
        S.U * (tensor n (U : Op (Fin d)))ᴴ * S.Uᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    change _ = (swbT_iota d Λ)ᴴ * (S.U * (tensor n (U : Op (Fin d)) * Z *
      (tensor n (U : Op (Fin d)))ᴴ) * S.Uᴴ) * swbT_iota d M
    have key : S.U * (tensor n (U : Op (Fin d)) * Z * (tensor n (U : Op (Fin d)))ᴴ) * S.Uᴴ =
        (S.U * tensor n (U : Op (Fin d)) * S.Uᴴ) * G * (S.U * tensor n (U : Op (Fin d)) * S.Uᴴ)ᴴ := by
      rw [hBc, hZ]
      simp only [Matrix.mul_assoc]
    rw [key]
    have e2 : (swbT_iota d Λ)ᴴ * ((S.U * tensor n (U : Op (Fin d)) * S.Uᴴ) * G *
        (S.U * tensor n (U : Op (Fin d)) * S.Uᴴ)ᴴ) * swbT_iota d M =
        (swbT_iota d Λ)ᴴ * ((S.U * tensor n (U : Op (Fin d)) * S.Uᴴ) * swbT_iota d Λ) * X *
          ((swbT_iota d M)ᴴ * (S.U * tensor n (U : Op (Fin d)) * S.Uᴴ)ᴴ) * swbT_iota d M := by
      rw [hG]
      simp only [Matrix.mul_assoc]
    rw [e2, hBΛ, hBMc]
    have hιΛ := swbT_iota_isometry (d := d) Λ hΛ
    have hιM := swbT_iota_isometry (d := d) M hM
    calc S.nu Λ (U : Op (Fin d)) * X * (S.nu M (U : Op (Fin d)))ᴴ
        = ((swbT_iota d Λ)ᴴ * swbT_iota d Λ) * S.nu Λ (U : Op (Fin d)) * X *
            (S.nu M (U : Op (Fin d)))ᴴ * ((swbT_iota d M)ᴴ * swbT_iota d M) := by
          rw [hιΛ, hιM, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hint : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (Matrix.of.symm (tensor n (U : Op (Fin d)) * Z * (tensor n (U : Op (Fin d)))ᴴ) :
        Word n d → Word n d → ℂ)) (MixedCloning.Optimal.haar d) :=
    (show Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (Matrix.of.symm (tensor n (U : Op (Fin d)) * Z * (tensor n (U : Op (Fin d)))ᴴ) :
        Word n d → Word n d → ℂ)) from swbT_continuous_conj Z).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hpt]
  refine (Φ.integral_comp_comm hint).trans ?_
  change (swbT_iota d Λ)ᴴ * (S.U * twirl n d Z * S.Uᴴ) * swbT_iota d M = _
  rw [lemma_5_4 n d hn hd κ S Z]

theorem nu_twirl_off {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) {κ : SpechtModel n}
    (S : SchurTransform κ d) (Λ M : Shape n) (hΛM : Λ ≠ M)
    (X : Matrix (Fin (weylDim d Λ)) (Fin (weylDim d M)) ℂ) :
    ∫ U, S.nu Λ (U : Op (Fin d)) * X * (S.nu M (U : Op (Fin d)))ᴴ ∂MixedCloning.Optimal.haar d = 0 := by
  rw [swbT_twirl_sandwich hn hd S Λ M X]
  ext j k
  rw [swbT_sandwich Λ M (spechtDim_pos_of_model hn κ Λ) (spechtDim_pos_of_model hn κ M)]
  simp only [twirlBlocks]
  rw [Matrix.blockDiagonal'_apply_ne _ _ _ hΛM]
  rfl

theorem nu_twirl {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) {κ : SpechtModel n} (S : SchurTransform κ d)
    (Λ : Shape n) (X : Op (Fin (weylDim d Λ))) :
    ∫ U, S.nu Λ (U : Op (Fin d)) * X * (S.nu Λ (U : Op (Fin d)))ᴴ ∂MixedCloning.Optimal.haar d =
      (X.trace / (weylDim d Λ : ℂ)) • 1 := by
  have hΛ := spechtDim_pos_of_model hn κ Λ
  rw [swbT_twirl_sandwich hn hd S Λ Λ X]
  set G := swbT_iota d Λ * X * (swbT_iota d Λ)ᴴ with hG
  have hUG : S.U * (S.Uᴴ * G * S.U) * S.Uᴴ = G := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, S.left_unitary, Matrix.one_mul, Matrix.mul_assoc,
      S.left_unitary, Matrix.mul_one]
  have hGX : ∀ l l' : Fin (weylDim d Λ), G ⟨Λ, (⟨0, hΛ⟩, l)⟩ ⟨Λ, (⟨0, hΛ⟩, l')⟩ = X l l' := by
    intro l l'
    rw [← swbT_sandwich Λ Λ hΛ hΛ G l l', hG]
    have hι := swbT_iota_isometry (d := d) Λ hΛ
    have : (swbT_iota d Λ)ᴴ * (swbT_iota d Λ * X * (swbT_iota d Λ)ᴴ) * swbT_iota d Λ =
        ((swbT_iota d Λ)ᴴ * swbT_iota d Λ) * X * ((swbT_iota d Λ)ᴴ * swbT_iota d Λ) := by
      simp only [Matrix.mul_assoc]
    rw [this, hι, Matrix.one_mul, Matrix.mul_one]
  ext j k
  rw [swbT_sandwich Λ Λ hΛ hΛ]
  simp only [twirlBlocks]
  rw [Matrix.blockDiagonal'_apply_eq]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, WildeQIT.partialTraceRight,
    Matrix.of_apply, schurBlock, hUG, hGX, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [Matrix.trace]
  simp only [Matrix.diag]
  split_ifs <;> ring

end RandomDimReduction.Channel


-- ===== SWB_C5

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

lemma swbC_schurCount_zero (L : YoungDiagram) (d : ℕ) (h : d < height L) : schurCount L d = 0 := by
  unfold schurCount
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨T, hT⟩ => ?_⟩
  let f : Fin (height L) → Fin d := fun i =>
    T ⟨(i.val, 0), YoungDiagram.mem_iff_lt_colLen.mpr i.isLt⟩
  have hf : StrictMono f := by
    intro i j hij
    exact hT.2 _ _ rfl hij
  have := Fintype.card_le_of_injective f hf.injective
  simp at this
  omega

lemma swbC_finrank_zero (L : YoungDiagram) (d : ℕ) (h : d < height L) :
    Module.finrank ℂ (schurModule L d) = 0 := by
  rw [schurModule_finrank, swbC_schurCount_zero L d h]

lemma swbC_isEmpty (L : YoungDiagram) (d : ℕ) (h : d < height L) : IsEmpty (SchurIndex L d) := by
  unfold SchurIndex
  rw [swbC_finrank_zero L d h]
  infer_instance

lemma swbC_card_cells (L : YoungDiagram) : Fintype.card (Cell L) = L.card := by
  simp [Cell, YoungDiagram.card]

/-- The polynomial representation at a scalar matrix. -/
lemma swbC_q_smul_one (L : YoungDiagram) (d : ℕ) (b : SchurBasis L d) (z : ℂ) :
    q L b (z • (1 : Op (Fin d))) = (z ^ L.card) • 1 := by
  have hT : cellTensor L (z • (1 : Op (Fin d))) = (z ^ L.card) • (1 : Op (Cell L → Fin d)) := by
    ext i j
    simp only [cellTensor, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hij : i = j
    · subst hij
      simp [Finset.prod_const]
    · rw [if_neg hij]
      obtain ⟨c, hc⟩ : ∃ c, i c ≠ j c := by
        by_contra hh
        push Not at hh
        exact hij (funext hh)
      exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])
  have hP : polynomialRepresentation L (z • (1 : Op (Fin d))) = (z ^ L.card) • LinearMap.id := by
    apply LinearMap.ext
    intro v
    simp only [polynomialRepresentation, hT, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearMap.smul_apply, LinearMap.id_coe, id_eq]
    rw [map_smul]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_coe,
      id_eq, map_smul, ContinuousLinearMap.coe_coe]
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [q, hP, map_smul, LinearMap.toMatrix_id]

lemma swbC_q_one_of_card_zero (L : YoungDiagram) (d : ℕ) (b : SchurBasis L d) (h0 : L.card = 0)
    (A : Op (Fin d)) : q L b A = 1 := by
  have hA : A = (1 : ℂ) • A := (one_smul _ _).symm
  have hcell : IsEmpty (Cell L) := by
    rw [← Fintype.card_eq_zero_iff, swbC_card_cells, h0]
  have hT : cellTensor L A = cellTensor L ((1 : ℂ) • (1 : Op (Fin d))) := by
    ext i j
    simp [cellTensor]
  rw [show q L b A = q L b ((1 : ℂ) • (1 : Op (Fin d))) by
    simp only [q, polynomialRepresentation, hT], swbC_q_smul_one]
  simp

lemma swbC_schurCount_card_zero (L : YoungDiagram) (d : ℕ) (h0 : L.card = 0) :
    schurCount L d = 1 := by
    have hcell : IsEmpty (Cell L) := by
      rw [← Fintype.card_eq_zero_iff, swbC_card_cells, h0]
    unfold schurCount
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨isEmptyElim, fun a => isEmptyElim a, fun a => isEmptyElim a⟩, ?_⟩
    intro T
    apply Subtype.ext
    funext a
    exact isEmptyElim a

lemma swbC_subsingleton_of_card_zero (L : YoungDiagram) (d : ℕ) (h0 : L.card = 0) :
    Subsingleton (SchurIndex L d) := by
  unfold SchurIndex
  rw [schurModule_finrank, swbC_schurCount_card_zero L d h0]
  infer_instance

lemma swbC_colLen_le_card (L : YoungDiagram) : L.colLen 0 ≤ L.card := by
  have hs : (Finset.range (L.colLen 0)).image (fun k => (k, 0)) ⊆ L.cells := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hk)
  have hb := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range] at hb
  exact hb

lemma swbC_height_pos (L : YoungDiagram) (h : 0 < L.card) : 0 < height L := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h
  have h0 : ((0 : ℕ), (0 : ℕ)) ∈ L := L.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc
  exact YoungDiagram.mem_iff_lt_colLen.mp h0

/-- Conjugation by a unitary matrix as a continuous linear equivalence. -/
def swbC_conj {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (W : Matrix a b ℂ) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) :
    Matrix b b ℂ ≃L[ℂ] Matrix a a ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun Y => W * Y * Wᴴ
      invFun := fun Y => Wᴴ * Y * W
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp
      left_inv := fun Y => by
        simp only
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h1,
          Matrix.mul_one]
      right_inv := fun Y => by
        simp only
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h2,
          Matrix.mul_one] }

lemma swbC_conj_apply {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (W : Matrix a b ℂ) (h1 : Wᴴ * W = 1) (h2 : W * Wᴴ = 1) (Y : Matrix b b ℂ) :
    swbC_conj W h1 h2 Y = W * Y * Wᴴ := rfl

/-- Main-case package: `q` is a unitary conjugate of a representation `ν` with the twirl formula. -/
lemma swbC_key (L : YoungDiagram) (d : ℕ) (b : SchurBasis L d) (hn : 0 < L.card)
    (hd : height L ≤ d) :
    ∃ (w : ℕ) (ν : Op (Fin d) → Op (Fin w)) (W : Matrix (SchurIndex L d) (Fin w) ℂ),
      W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧ (∀ A, q L b A = W * ν A * Wᴴ) ∧
      (∀ V : Matrix.unitaryGroup (Fin d) ℂ, ν (V : Op (Fin d)) * (ν (V : Op (Fin d)))ᴴ = 1) ∧
      ∀ X : Op (Fin w), ∫ U, ν (U : Op (Fin d)) * X * (ν (U : Op (Fin d)))ᴴ ∂haar d =
        (X.trace / (w : ℂ)) • 1 := by
  have hd1 : 1 ≤ d := le_trans (swbC_height_pos L hn) hd
  obtain ⟨κ, hκ⟩ := RandomDimReduction.Channel.schur_coordinates_exist L.card hn
  let S' := (hκ L.card hn).some
  let S := (hκ d hd1).some
  let Λ : RandomDimReduction.Channel.Shape L.card := ⟨L, rfl, swbC_colLen_le_card L⟩
  obtain ⟨W, h1, h2, h3⟩ := RandomDimReduction.Channel.key_q hn κ S' S Λ hd b
  refine ⟨_, S.nu Λ, W, h1, h2, h3, fun V => (RandomDimReduction.Channel.nu_unitary hn S Λ V).1,
    fun X => RandomDimReduction.Channel.nu_twirl hn hd1 S Λ X⟩

lemma swbC_q_unitary (L : YoungDiagram) (d : ℕ) (b : SchurBasis L d)
    (V : Matrix.unitaryGroup (Fin d) ℂ) :
    q L b (V : Op (Fin d)) * (q L b (V : Op (Fin d)))ᴴ = 1 := by
  by_cases hh : d < height L
  · have := swbC_isEmpty L d hh
    ext i
    exact isEmptyElim i
  by_cases h0 : L.card = 0
  · rw [swbC_q_one_of_card_zero L d b h0]
    simp
  obtain ⟨w, ν, W, h1, h2, h3, h4, -⟩ := swbC_key L d b (Nat.pos_of_ne_zero h0) (by omega)
  rw [h3, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc W * ν V * Wᴴ * (W * ((ν V)ᴴ * Wᴴ)) = W * ν V * (Wᴴ * W) * (ν V)ᴴ * Wᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h2, Matrix.mul_one, Matrix.mul_assoc W, h4, Matrix.mul_one, h1]

theorem SWB_q_twirl (L : YoungDiagram) (d : ℕ) (b : SchurBasis L d) (X : Op (SchurIndex L d)) :
    ∫ U, q L b (U : Op (Fin d)) * X * (q L b (U : Op (Fin d)))ᴴ ∂haar d =
      (X.trace / (schurCount L d : ℂ)) • 1 := by
  by_cases hh : d < height L
  · have := swbC_isEmpty L d hh
    ext i
    exact isEmptyElim i
  by_cases h0 : L.card = 0
  · have := swbC_subsingleton_of_card_zero L d h0
    simp only [swbC_q_one_of_card_zero L d b h0, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one, integral_const, probReal_univ, one_smul]
    have hc : (schurCount L d : ℂ) = 1 := by
      rw [swbC_schurCount_card_zero L d h0]; simp
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst hij
    simp [hc, Matrix.trace, Fintype.sum_subsingleton _ i]
  obtain ⟨w, ν, W, h1, h2, h3, h4, h5⟩ := swbC_key L d b (Nat.pos_of_ne_zero h0) (by omega)
  have hint : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      q L b (U : Op (Fin d)) * X * (q L b (U : Op (Fin d)))ᴴ =
        swbC_conj W h2 h1 (ν U * (Wᴴ * X * W) * (ν U)ᴴ) := by
    intro U
    rw [swbC_conj_apply, h3, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  simp_rw [hint]
  refine (ContinuousLinearEquiv.integral_comp_comm (μ := haar d) (swbC_conj W h2 h1)
    (fun U : Matrix.unitaryGroup (Fin d) ℂ => ν U * (Wᴴ * X * W) * (ν U)ᴴ)).trans ?_
  rw [h5]
  change W * (((Wᴴ * X * W).trace / (w : ℂ)) • (1 : Op (Fin w))) * Wᴴ = _
  have htr : (Wᴴ * X * W).trace = X.trace := by
    rw [Matrix.trace_mul_cycle, h1, Matrix.one_mul]
  have hw : (w : ℂ) = (schurCount L d : ℂ) := by
    have := congrArg Matrix.trace h1
    have h' := congrArg Matrix.trace h2
    rw [Matrix.trace_mul_comm, h'] at this
    simp only [Matrix.trace_one, Fintype.card_fin, SchurIndex] at this
    rw [← schurModule_finrank]
    exact_mod_cast this
  rw [htr, hw, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]

theorem SWB_q_schur_lemma (L : YoungDiagram) (d : ℕ) (b : SchurBasis L d) (T : Op (SchurIndex L d))
    (hT : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      q L b (V : Op (Fin d)) * T = T * q L b (V : Op (Fin d))) :
    ∃ z : ℂ, T = z • 1 := by
  refine ⟨T.trace / (schurCount L d : ℂ), ?_⟩
  rw [← SWB_q_twirl L d b T]
  have : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      q L b (U : Op (Fin d)) * T * (q L b (U : Op (Fin d)))ᴴ = T := by
    intro U
    rw [hT, Matrix.mul_assoc, swbC_q_unitary, Matrix.mul_one]
  simp_rw [this]
  simp

lemma swbC_key2 (L M : YoungDiagram) (d : ℕ) (b : SchurBasis L d) (c : SchurBasis M d)
    (hLM : L ≠ M) (hc : M.card = L.card) (hn : 0 < L.card) (hdL : height L ≤ d)
    (hdM : height M ≤ d) :
    ∃ (wL wM : ℕ) (νL : Op (Fin d) → Op (Fin wL)) (νM : Op (Fin d) → Op (Fin wM))
      (WL : Matrix (SchurIndex L d) (Fin wL) ℂ) (WM : Matrix (SchurIndex M d) (Fin wM) ℂ),
      WL * WLᴴ = 1 ∧ WLᴴ * WL = 1 ∧ WM * WMᴴ = 1 ∧ WMᴴ * WM = 1 ∧
      (∀ A, q L b A = WL * νL A * WLᴴ) ∧ (∀ A, q M c A = WM * νM A * WMᴴ) ∧
      (∀ V : Matrix.unitaryGroup (Fin d) ℂ, νM (V : Op (Fin d)) * (νM (V : Op (Fin d)))ᴴ = 1) ∧
      ∀ X : Matrix (Fin wL) (Fin wM) ℂ,
        ∫ U, νL (U : Op (Fin d)) * X * (νM (U : Op (Fin d)))ᴴ ∂haar d = 0 := by
  have hd1 : 1 ≤ d := le_trans (swbC_height_pos L hn) hdL
  obtain ⟨κ, hκ⟩ := RandomDimReduction.Channel.schur_coordinates_exist L.card hn
  let S' := (hκ L.card hn).some
  let S := (hκ d hd1).some
  let Λ : RandomDimReduction.Channel.Shape L.card := ⟨L, rfl, swbC_colLen_le_card L⟩
  let Μ : RandomDimReduction.Channel.Shape L.card :=
    ⟨M, hc, by rw [← hc]; exact swbC_colLen_le_card M⟩
  have hne : Λ ≠ Μ := fun h => hLM (congrArg Subtype.val h)
  obtain ⟨WL, h1, h2, h3⟩ := RandomDimReduction.Channel.key_q hn κ S' S Λ hdL b
  obtain ⟨WM, k1, k2, k3⟩ := RandomDimReduction.Channel.key_q hn κ S' S Μ hdM c
  exact ⟨_, _, S.nu Λ, S.nu Μ, WL, WM, h1, h2, k1, k2, h3, k3,
    fun V => (RandomDimReduction.Channel.nu_unitary hn S Μ V).1,
    fun X => RandomDimReduction.Channel.nu_twirl_off hn hd1 S Λ Μ hne X⟩

lemma swbC_exists_root (a b : ℕ) (hab : b < a) : ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ a ≠ z ^ b := by
  set k := a - b with hk
  have hk0 : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    exact_mod_cast this.ne'
  refine ⟨Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  intro h
  have hz : Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I) ^ k = -1 := by
    rw [← Complex.exp_nat_mul]
    have : (k : ℂ) * (((Real.pi / k : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      push_cast
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
      field_simp
    rw [this, Complex.exp_pi_mul_I]
  have ha : a = b + k := by omega
  rw [ha, pow_add, hz] at h
  have h0 : Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I) ^ b ≠ 0 :=
    pow_ne_zero _ (Complex.exp_ne_zero _)
  have : Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I) ^ b * (-1 - 1) = 0 := by
    rw [mul_sub, h]; ring
  rcases mul_eq_zero.mp this with h' | h'
  · exact h0 h'
  · norm_num at h'

lemma swbC_scalar_unitary (z : ℂ) (hz : ‖z‖ = 1) (d : ℕ) :
    z • (1 : Op (Fin d)) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, Matrix.one_mul]
  have : z * star z = 1 := by
    rw [show star z = (starRingEnd ℂ) z from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  rw [this, one_smul]

theorem SWB_q_inequivalent (L M : YoungDiagram) (d : ℕ) (hLM : L ≠ M)
    (b : SchurBasis L d) (c : SchurBasis M d) (T : Matrix (SchurIndex L d) (SchurIndex M d) ℂ)
    (hT : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      q L b (V : Op (Fin d)) * T = T * q M c (V : Op (Fin d))) :
    T = 0 := by
  by_cases hcard : L.card = M.card
  · by_cases h0 : L.card = 0
    · exfalso
      apply hLM
      have hL : L.cells = ∅ := Finset.card_eq_zero.mp h0
      have hM : M.cells = ∅ := Finset.card_eq_zero.mp (show M.card = 0 by omega)
      exact YoungDiagram.ext (by rw [hL, hM])
    by_cases hhL : d < height L
    · have := swbC_isEmpty L d hhL
      ext i
      exact isEmptyElim i
    by_cases hhM : d < height M
    · have := swbC_isEmpty M d hhM
      ext i j
      exact isEmptyElim j
    obtain ⟨wL, wM, νL, νM, WL, WM, h1, h2, k1, k2, h3, k3, k4, h5⟩ :=
      swbC_key2 L M d b c hLM hcard.symm (Nat.pos_of_ne_zero h0) (by omega) (by omega)
    set T' := WLᴴ * T * WM with hT'
    have hint : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        νL (U : Op (Fin d)) * T' * (νM (U : Op (Fin d)))ᴴ = T' := by
      intro U
      have hU : WL * νL U * WLᴴ * T = T * (WM * νM U * WMᴴ) := by
        have := hT U
        rwa [h3, k3] at this
      have e1 : νL U * T' = T' * νM U := by
        calc νL U * T' = (WLᴴ * WL) * νL U * (WLᴴ * T * WM) := by rw [h2, Matrix.one_mul]
          _ = WLᴴ * (WL * νL U * WLᴴ * T) * WM := by simp only [Matrix.mul_assoc]
          _ = WLᴴ * (T * (WM * νM U * WMᴴ)) * WM := by rw [hU]
          _ = WLᴴ * T * WM * νM U * (WMᴴ * WM) := by simp only [Matrix.mul_assoc]
          _ = T' * νM U := by rw [k2, Matrix.mul_one]
      rw [e1, Matrix.mul_assoc, k4, Matrix.mul_one]
    have hzero := h5 T'
    simp_rw [hint] at hzero
    simp only [integral_const, probReal_univ, one_smul] at hzero
    calc T = (WL * WLᴴ) * T * (WM * WMᴴ) := by rw [h1, k1, Matrix.one_mul, Matrix.mul_one]
      _ = WL * T' * WMᴴ := by simp only [hT', Matrix.mul_assoc]
      _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  · have hz : ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ L.card ≠ z ^ M.card := by
      rcases lt_or_gt_of_ne hcard with h | h
      · obtain ⟨z, hz, hne⟩ := swbC_exists_root M.card L.card h
        exact ⟨z, hz, Ne.symm hne⟩
      · exact swbC_exists_root L.card M.card h
    obtain ⟨z, hz, hne⟩ := hz
    have := hT ⟨z • (1 : Op (Fin d)), swbC_scalar_unitary z hz d⟩
    simp only [swbC_q_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] at this
    have h2 : (z ^ L.card - z ^ M.card) • T = 0 := by rw [sub_smul, this, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

end MixedCloning.Optimal


section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
open MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution (L M : YoungDiagram) (d : ℕ) (hLM : L ≠ M)
    (b : SchurBasis L d) (c : SchurBasis M d) (T : Matrix (SchurIndex L d) (SchurIndex M d) ℂ)
    (hT : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      q L b (V : Op (Fin d)) * T = T * q M c (V : Op (Fin d))) :
    T = 0 :=
  MixedCloning.Optimal.SWB_q_inequivalent L M d hLM b c T hT

end
