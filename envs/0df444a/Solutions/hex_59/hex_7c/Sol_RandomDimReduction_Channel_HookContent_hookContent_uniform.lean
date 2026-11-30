-- Prove2me | solution 1 for RandomDimReduction.Channel.HookContent.hookContent_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:38.151345+00:00
-- url     : https://prove2.me/submissions/4a9b7843-55cd-475b-b8e3-63035846af26

-- Self-contained proof of RandomDimReduction.Channel.RTP_efficient.
import Definitions.hex_02.hex_d8.Def_GTAlternating_Bases_Model
import Definitions.hex_c0.hex_d2.Def_OAI_RepresentationTheory_Saxl_PieriRestriction
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_25.hex_20.Def_QAlgorithms_Defs_TensorPermutationRepresentations
import Definitions.hex_8a.hex_1e.Def_RDR_HookContent_Forward
import Definitions.hex_25.hex_26.Def_RandomDimReduction_Channel_Circuits
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_5e.hex_b9.Def_RandomDimReduction_Channel_Moment
import Definitions.hex_3a.hex_04.Def_RandomDimReduction_Channel_Representations
import Definitions.hex_52.hex_05.Def_RandomDimReduction_Channel_Schur
import Definitions.hex_32.hex_60.Def_RandomDimReduction_Channel_Tensor
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Lean.Elab.Tactic.Omega
import Mathlib
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Iterate
import Mathlib.Data.List.Lex
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.WithBot
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_46.hex_77.Thm_OAI_Saxl_irreducible_equiv_specht
import Theorems.hex_29.hex_c3.Thm_OAI_Saxl_pieri_strip_restriction
import Theorems.hex_23.hex_9b.Thm_OAI_Saxl_polytabloid_rowWord
import Theorems.hex_5b.hex_bd.Thm_OAI_Saxl_specht_irreducible
import Theorems.hex_65.hex_af.Thm_OAI_Saxl_specht_rows_of_hom
import Theorems.hex_2b.hex_95.Thm_QAlgorithms_Papers_Independent_Extend50_P31_irreducible_twirl
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_49.hex_81.Thm_QAlgorithms_Papers_Independent_Next46_P26_hookLengthFormula
import Theorems.hex_32.hex_3f.Thm_QAlgorithms_Papers_Independent_Renew46_P26_lemma_5_4
import Theorems.hex_24.hex_be.Thm_QAlgorithms_Papers_Independent_Renew46_P26_local_yjm_relations
import Theorems.hex_ac.hex_11.Thm_RandomDimReduction_Channel_spechtModel_properties

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option linter.defProp false


-- BEGIN Solutions.BooleanPrograms
section p2mFlat_Solutions_BooleanPrograms

/- Adapted from the accepted proof of QAlgorithms.gf2_nullvector_circuit,
submission 63bb1527-8a3c-4873-a725-6590f479b916. -/
set_option autoImplicit false
noncomputable section
open QAlgorithms Classical
open scoped BigOperators
namespace RandomDimReduction.Channel.BooleanPrograms
@[simp] lemma bool_false : false = (0 : Bool) := rfl
@[simp] lemma bool_true : true = (1 : Bool) := rfl
end RandomDimReduction.Channel.BooleanPrograms
end
end p2mFlat_Solutions_BooleanPrograms
-- END Solutions.BooleanPrograms
attribute [-simp] RandomDimReduction.Channel.BooleanPrograms.bool_false RandomDimReduction.Channel.BooleanPrograms.bool_true





























-- BEGIN Solutions.ProjectorAlgebra
section p2mFlat_Solutions_ProjectorAlgebra
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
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

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ProjectorAlgebra
-- END Solutions.ProjectorAlgebra

-- BEGIN Solutions.SpechtTrace
section p2mFlat_Solutions_SpechtTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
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
end
end p2mFlat_Solutions_SpechtTrace
-- END Solutions.SpechtTrace

-- BEGIN Solutions.SpechtModelExistence
section p2mFlat_Solutions_SpechtModelExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma leftRegular_one (n : ℕ) : QAlgorithms.Schur.leftRegular (1 : Equiv.Perm (Fin n)) = 1 := by
  ext g h
  simp [QAlgorithms.Schur.leftRegular,Matrix.one_apply]

lemma leftRegular_mul {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    QAlgorithms.Schur.leftRegular (p*q) = QAlgorithms.Schur.leftRegular p * QAlgorithms.Schur.leftRegular q := by
  ext g h
  simp only [QAlgorithms.Schur.leftRegular,Matrix.mul_apply,Matrix.of_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_assoc]

lemma leftRegular_mul_matrix {n : ℕ} (p : Equiv.Perm (Fin n))
    (B : Op (Equiv.Perm (Fin n))) (g h : Equiv.Perm (Fin n)) :
    (QAlgorithms.Schur.leftRegular p * B) g h = B (p⁻¹*g) h := by
  have he (t : Equiv.Perm (Fin n)) : (g = p*t) ↔ t = p⁻¹*g := by
    constructor
    · intro hg
      rw [hg,inv_mul_cancel_left]
    · rintro rfl
      simp
  simp only [Matrix.mul_apply,QAlgorithms.Schur.leftRegular,Matrix.of_apply,he,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma matrix_mul_leftRegular {n : ℕ} (p : Equiv.Perm (Fin n))
    (B : Op (Equiv.Perm (Fin n))) (g h : Equiv.Perm (Fin n)) :
    (B * QAlgorithms.Schur.leftRegular p) g h = B g (p*h) := by
  simp only [Matrix.mul_apply,QAlgorithms.Schur.leftRegular,Matrix.of_apply,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma leftRegular_youngRight_commute {n : ℕ} (lam : Shape n) (p : Equiv.Perm (Fin n)) :
    QAlgorithms.Schur.leftRegular p * QAlgorithms.Schur.youngRightOperator lam =
      QAlgorithms.Schur.youngRightOperator lam * QAlgorithms.Schur.leftRegular p := by
  ext g h
  rw [leftRegular_mul_matrix,matrix_mul_leftRegular]
  simp only [QAlgorithms.Schur.youngRightOperator,Matrix.of_apply,inv_mul_eq_iff_eq_mul,mul_assoc]

lemma leftRegular_preserves_specht {n : ℕ} (lam : Shape n) (p : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) (hx : x ∈ QAlgorithms.Schur.spechtSpace lam) :
    Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x ∈ QAlgorithms.Schur.spechtSpace lam := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) y, ?_⟩
  have h := congrArg (fun A : Op (Equiv.Perm (Fin n)) => Matrix.toEuclideanLin A y)
    (leftRegular_youngRight_commute lam p)
  simpa only [Matrix.toEuclideanLin,Matrix.toLpLin_mul_same,LinearMap.comp_apply] using h.symm

lemma spechtRepresentation_coe {n : ℕ} (lam : Shape n) (p : Equiv.Perm (Fin n))
    (x : QAlgorithms.Schur.spechtSpace lam) :
    (QAlgorithms.Schur.spechtRepresentation lam p x).val =
      Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x.val := by
  change (QAlgorithms.Schur.spechtSpace lam).starProjection
    (Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x.val) = _
  exact (QAlgorithms.Schur.spechtSpace lam).starProjection_eq_self_iff.mpr
    (leftRegular_preserves_specht lam p x.val x.property)

lemma leftRegular_toEuclideanLin {n : ℕ} (p : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :
    Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft p) x := by
  ext g
  have he (t : Equiv.Perm (Fin n)) : (g = p*t) ↔ t = p⁻¹*g := by
    constructor
    · intro hg
      rw [hg,inv_mul_cancel_left]
    · rintro rfl
      simp
  simp [Matrix.toEuclideanLin,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,
    QAlgorithms.Schur.leftRegular,he,LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft']

lemma spechtRepresentation_one {n : ℕ} (lam : Shape n) :
    QAlgorithms.Schur.spechtRepresentation lam 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [spechtRepresentation_coe,leftRegular_one]
  simp [Matrix.toEuclideanLin]

lemma spechtRepresentation_mul {n : ℕ} (lam : Shape n) (p q : Equiv.Perm (Fin n)) :
    QAlgorithms.Schur.spechtRepresentation lam (p*q) =
      (QAlgorithms.Schur.spechtRepresentation lam p).comp (QAlgorithms.Schur.spechtRepresentation lam q) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply,spechtRepresentation_coe,leftRegular_mul,
    Matrix.toEuclideanLin,Matrix.toLpLin_mul_same]

noncomputable def spechtIsometry {n : ℕ} (lam : Shape n) (p : Equiv.Perm (Fin n)) :
    QAlgorithms.Schur.spechtSpace lam ≃ₗᵢ[ℂ] QAlgorithms.Schur.spechtSpace lam where
  toLinearEquiv :=
    { toLinearMap := QAlgorithms.Schur.spechtRepresentation lam p
      invFun := QAlgorithms.Schur.spechtRepresentation lam p⁻¹
      left_inv x := by
        change QAlgorithms.Schur.spechtRepresentation lam p⁻¹ (QAlgorithms.Schur.spechtRepresentation lam p x) = x
        have h := congrArg (fun L => L x) (spechtRepresentation_mul lam p⁻¹ p)
        simpa only [inv_mul_cancel,spechtRepresentation_one,LinearMap.id_apply,LinearMap.comp_apply] using h.symm
      right_inv x := by
        change QAlgorithms.Schur.spechtRepresentation lam p (QAlgorithms.Schur.spechtRepresentation lam p⁻¹ x) = x
        have h := congrArg (fun L => L x) (spechtRepresentation_mul lam p p⁻¹)
        simpa only [mul_inv_cancel,spechtRepresentation_one,LinearMap.id_apply,LinearMap.comp_apply] using h.symm }
  norm_map' x := by
    change ‖(QAlgorithms.Schur.spechtRepresentation lam p x).val‖ = ‖x.val‖
    rw [spechtRepresentation_coe,leftRegular_toEuclideanLin]
    exact LinearIsometryEquiv.norm_map _ _

lemma standardSpecht_toMatrix {n : ℕ} (lam : Shape n) (p : Equiv.Perm (Fin n)) :
    standardSpecht lam p = LinearMap.toMatrix (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis
      (QAlgorithms.Schur.spechtRepresentation lam p) := by
  ext i j
  simp only [standardSpecht,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]

noncomputable def standardSpechtHom {n : ℕ} (lam : Shape n) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin (spechtDim lam)) ℂ where
  toFun p := ⟨standardSpecht lam p, by
    have h := (spechtIsometry lam p).toMatrix_mem_unitaryGroup
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam))
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam))
    change LinearMap.toMatrix
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis
      (QAlgorithms.Schur.spechtRepresentation lam p) ∈ _ at h
    rw [← standardSpecht_toMatrix] at h
    exact h⟩
  map_one' := by
    apply Subtype.ext
    change standardSpecht lam 1 = 1
    simp only [standardSpecht_toMatrix,spechtRepresentation_one,LinearMap.toMatrix_id]
    rfl
  map_mul' p q := by
    apply Subtype.ext
    change standardSpecht lam (p*q) = standardSpecht lam p * standardSpecht lam q
    simp only [standardSpecht_toMatrix,spechtRepresentation_mul]
    exact LinearMap.toMatrix_comp
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis
      (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).toBasis _ _

noncomputable def canonicalSpechtModel (n : ℕ) : SpechtModel n where
  action lam := standardSpechtHom lam
  labelled lam := ⟨1,by
    intro p
    change (1 : Op (Fin (spechtDim lam))) * standardSpecht lam p *
      (1 : Op (Fin (spechtDim lam)))ᴴ = standardSpecht lam p
    simp⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SpechtModelExistence
-- END Solutions.SpechtModelExistence

-- BEGIN Solutions.RegularWordOrbit
section p2mFlat_Solutions_RegularWordOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def regularWordOrbitMap {n d : ℕ} (w : Fin n → Fin d) :
    EuclideanSpace ℂ (Equiv.Perm (Fin n)) →ₗ[ℂ] OAI.Saxl.WordSpace n d where
  toFun x := ∑ g : Equiv.Perm (Fin n),(x g) • OAI.Saxl.wordRep n d g (Pi.single w 1)
  map_add' x y := by
    simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z x := by
    simp only [PiLp.smul_apply,RingHom.id_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

def regularKet {n : ℕ} (g : Equiv.Perm (Fin n)) : EuclideanSpace ℂ (Equiv.Perm (Fin n)) :=
  WithLp.toLp 2 (Pi.single g 1)

lemma leftRegular_apply_vector {n : ℕ} (p : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n)) :
    Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x g=x (p⁻¹*g) := by
  have he (h : Equiv.Perm (Fin n)) : (g=p*h) ↔ h=p⁻¹*g := by
    constructor
    · intro hg;rw [hg,inv_mul_cancel_left]
    · rintro rfl;simp
  simp [Matrix.toEuclideanLin,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,QAlgorithms.Schur.leftRegular,he]

lemma regularWordOrbitMap_intertwines {n d : ℕ} (w : Fin n → Fin d) (p : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :
    regularWordOrbitMap w (Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x)=
      OAI.Saxl.wordRep n d p (regularWordOrbitMap w x) := by
  change (∑ g : Equiv.Perm (Fin n),
    (Matrix.toEuclideanLin (QAlgorithms.Schur.leftRegular p) x g) • OAI.Saxl.wordRep n d g (Pi.single w 1))=_
  simp only [leftRegular_apply_vector]
  calc
    _ = ∑ g : Equiv.Perm (Fin n),(x g) • OAI.Saxl.wordRep n d (p*g) (Pi.single w 1) := by
      have he := (Equiv.sum_comp (Equiv.mulLeft p)
        (fun g => (x (p⁻¹*g)) • OAI.Saxl.wordRep n d g (Pi.single w 1))).symm
      change (∑ g : Equiv.Perm (Fin n),(x (p⁻¹*g)) • OAI.Saxl.wordRep n d g (Pi.single w 1))=
        ∑ g : Equiv.Perm (Fin n),(x (p⁻¹*(p*g))) • OAI.Saxl.wordRep n d (p*g) (Pi.single w 1) at he
      simpa only [inv_mul_cancel_left] using he
    _ = _ := by
      change _=OAI.Saxl.wordRep n d p (∑ g : Equiv.Perm (Fin n),(x g) • OAI.Saxl.wordRep n d g (Pi.single w 1))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro g hg
      rw [map_smul,map_mul,Module.End.mul_apply]

lemma regularKet_expansion {n : ℕ} (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :
    x=∑ g : Equiv.Perm (Fin n),(x g) • regularKet g := by
  ext h
  simp [regularKet,Pi.single_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RegularWordOrbit
-- END Solutions.RegularWordOrbit

-- BEGIN Solutions.QuantumSpechtTableau
section p2mFlat_Solutions_QuantumSpechtTableau

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def quantumSpechtTableau {n : ℕ} (lam : Shape n) : OAI.Saxl.Tableau n lam.val :=
  (QAlgorithms.Schur.cellNumbering lam).symm

lemma quantumSpecht_rowPermutations {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) :
    g ∈ QAlgorithms.Schur.rowPermutations lam ↔
      ∀ i,(quantumSpechtTableau lam (g i)).val.1=(quantumSpechtTableau lam i).val.1 := by
  simp only [QAlgorithms.Schur.rowPermutations,Finset.mem_filter,Finset.mem_univ,true_and,quantumSpechtTableau]

lemma quantumSpecht_columnPermutations {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) :
    g ∈ QAlgorithms.Schur.columnPermutations lam ↔
      g ∈ OAI.Saxl.columnGroup (quantumSpechtTableau lam) := by
  simp only [QAlgorithms.Schur.columnPermutations,Finset.mem_filter,Finset.mem_univ,true_and,
    quantumSpechtTableau,OAI.Saxl.columnGroup,Subgroup.mem_mk,Set.mem_setOf_eq]
  rfl

lemma quantumSpecht_rowWord_comp {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n))
    (hg : g ∈ QAlgorithms.Schur.rowPermutations lam) :
    OAI.Saxl.rowWord (quantumSpechtTableau lam) ∘ g=OAI.Saxl.rowWord (quantumSpechtTableau lam) := by
  funext i
  apply Fin.ext
  exact (quantumSpecht_rowPermutations lam g).mp hg i

lemma quantumSpecht_sum_columnPermutations {n : ℕ} (lam : Shape n)
    {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin n) → M) :
    ∑ g ∈ QAlgorithms.Schur.columnPermutations lam,f g=
      ∑ g : OAI.Saxl.columnGroup (quantumSpechtTableau lam),f g.val := by
  apply Finset.sum_bij (fun g hg => (⟨g,(quantumSpecht_columnPermutations lam g).mp hg⟩ :
    OAI.Saxl.columnGroup (quantumSpechtTableau lam)))
  · intro g hg;exact Finset.mem_univ _
  · intro g hg h hh he;exact congrArg Subtype.val he
  · intro g hg;exact ⟨g.val,(quantumSpecht_columnPermutations lam g.val).mpr g.property,rfl⟩
  · intro g hg;rfl

lemma quantumSpecht_rowPermutations_nonempty {n : ℕ} (lam : Shape n) :
    (QAlgorithms.Schur.rowPermutations lam).Nonempty := by
  refine ⟨1,?_⟩
  rw [quantumSpecht_rowPermutations]
  intro i
  rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_QuantumSpechtTableau
-- END Solutions.QuantumSpechtTableau

-- BEGIN Solutions.WeightedRightOrbit
section p2mFlat_Solutions_WeightedRightOrbit

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma sum_weighted_right_orbit {G V : Type*} [Monoid G] [Fintype G] [DecidableEq G]
    [AddCommGroup V] [Module ℂ V] (R C : Finset G) (s : G → ℂ) (v : G → V) (h : G) :
    (∑ g : G,(∑ a ∈ R,∑ b ∈ C,if g=h*a*b then s b else 0) • v g)=
      ∑ a ∈ R,∑ b ∈ C,s b • v (h*a*b) := by
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [ite_smul,zero_smul]
  simp

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WeightedRightOrbit
-- END Solutions.WeightedRightOrbit

-- BEGIN Solutions.YoungRightOrbit
section p2mFlat_Solutions_YoungRightOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma toEuclideanLin_regularKet {n : ℕ} (A : Op (Equiv.Perm (Fin n))) (h g : Equiv.Perm (Fin n)) :
    Matrix.toEuclideanLin A (regularKet h) g=A g h := by
  change (A *ᵥ Pi.single h 1) g=A g h
  rw [Matrix.mulVec_single_one]
  rfl

lemma youngRight_orbit_ket {n : ℕ} (lam : Shape n) (h : Equiv.Perm (Fin n)) :
    regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam))
      (Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator lam) (regularKet h))=
      ∑ a ∈ QAlgorithms.Schur.rowPermutations lam,
        OAI.Saxl.wordRep n (lam.val.colLen 0) (h*a) (OAI.Saxl.polytabloid (quantumSpechtTableau lam)) := by
  let t := quantumSpechtTableau lam
  change (∑ g : Equiv.Perm (Fin n),
    (Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator lam) (regularKet h) g) •
      OAI.Saxl.wordRep n (lam.val.colLen 0) g (Pi.single (OAI.Saxl.rowWord t) 1))=_
  simp only [toEuclideanLin_regularKet,QAlgorithms.Schur.youngRightOperator,Matrix.of_apply]
  rw [sum_weighted_right_orbit]
  apply Finset.sum_congr rfl
  intro a ha
  rw [quantumSpecht_sum_columnPermutations]
  simp only [OAI.Saxl.polytabloid,map_sum,map_smul,map_mul,Module.End.mul_apply,t]
  apply Finset.sum_congr
  · ext g;simp
  · intro g hg;rfl

lemma youngRight_orbit_mem {n : ℕ} (lam : Shape n)
    (x : EuclideanSpace ℂ (Equiv.Perm (Fin n))) :
    regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam))
      (Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator lam) x) ∈
      OAI.Saxl.spechtSub (quantumSpechtTableau lam) := by
  rw [regularKet_expansion x]
  simp only [map_sum,map_smul]
  apply Submodule.sum_mem
  intro g hg
  apply Submodule.smul_mem
  rw [youngRight_orbit_ket]
  apply Submodule.sum_mem
  intro a ha
  exact (OAI.Saxl.spechtSub (quantumSpechtTableau lam)).apply_mem_toSubmodule _ (OAI.Saxl.mem_cyclic _ _)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungRightOrbit
-- END Solutions.YoungRightOrbit

-- BEGIN Solutions.PermutationCharacters
section p2mFlat_Solutions_PermutationCharacters

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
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
end
end p2mFlat_Solutions_PermutationCharacters
-- END Solutions.PermutationCharacters

-- BEGIN Solutions.RepresentationSchur
section p2mFlat_Solutions_RepresentationSchur

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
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

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RepresentationSchur
-- END Solutions.RepresentationSchur

-- BEGIN Solutions.CharacterIrreducible
section p2mFlat_Solutions_CharacterIrreducible

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise MonoidAlgebra
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma matrix_character_trace {G : Type} [Group G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) (g : G) :
    (matrixRepresentation r).character g = (r g : Op (Fin d)).trace := by
  exact Matrix.trace_toLin_eq _ (EuclideanSpace.basisFun (Fin d) ℂ).toBasis

lemma matrix_irreducible_of_end_finrank {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 0 < d)
    (he : Module.finrank ℂ (Representation.IntertwiningMap (matrixRepresentation r) (matrixRepresentation r)) = 1) :
    Irreducible r := by
  let rho := matrixRepresentation r
  haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  haveI : NeZero (Nat.card G : ℂ) := ⟨by simp [Nat.card_eq_fintype_card]⟩
  haveI : Nontrivial rho.asModule := by
    change Nontrivial (EuclideanSpace ℂ (Fin d))
    infer_instance
  haveI : Nontrivial (Submodule ℂ[G] rho.asModule) := by
    let x : rho.asModule := EuclideanSpace.basisFun (Fin d) ℂ 0
    have hx : x ≠ 0 := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.ne_zero 0
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have hmem : x ∈ (⊥ : Submodule ℂ[G] rho.asModule) := by rw [h]; trivial
    exact hx hmem
  have hid : (1 : Module.End ℂ[G] rho.asModule) ≠ 0 := by
    intro h
    have := congrArg (fun f : Module.End ℂ[G] rho.asModule => f (EuclideanSpace.basisFun (Fin d) ℂ 0)) h
    exact (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.ne_zero 0 this
  have hEnd : Module.finrank ℂ (Module.End ℂ[G] rho.asModule) = 1 := by
    rw [← (Representation.IntertwiningMap.equivAlgEnd (ρ := rho)).toLinearEquiv.finrank_eq]
    exact he
  haveI : IsSimpleModule ℂ[G] rho.asModule := by
    apply (isSimpleModule_iff ℂ[G] rho.asModule).mpr
    refine { toNontrivial := inferInstance, eq_bot_or_eq_top := ?_ }
    intro S
    obtain ⟨T, hST⟩ := exists_isCompl S
    let P := S.projection T hST
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
      (1 : Module.End ℂ[G] rho.asModule) hid).mp hEnd P
    by_cases hcz : c = 0
    · left
      have hp : P = 0 := by simpa [hcz] using hc.symm
      have hh := S.range_projection hST
      rw [show S.projection T hST = 0 from hp, LinearMap.range_zero] at hh
      exact hh.symm
    · right
      rw [← S.range_projection hST]
      apply LinearMap.range_eq_top.mpr
      intro x
      refine ⟨c⁻¹ • x, ?_⟩
      change P (c⁻¹ • x) = x
      rw [← hc]
      simp [smul_smul, hcz]
  haveI : rho.IsIrreducible :=
    (Representation.irreducible_iff_isSimpleModule_asModule rho).mpr inferInstance
  refine ⟨hd, ?_⟩
  intro S hS
  let S' : Subrepresentation rho := ⟨S, fun g x hx => hS g x hx⟩
  rcases eq_bot_or_eq_top S' with hb | ht
  · left
    exact congrArg Subrepresentation.toSubmodule hb
  · right
    exact congrArg Subrepresentation.toSubmodule ht

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CharacterIrreducible
-- END Solutions.CharacterIrreducible

-- BEGIN Solutions.SpechtProperties
section p2mFlat_Solutions_SpechtProperties

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma spechtDim_pos {n : ℕ} (lam : Shape n) : 0 < spechtDim lam := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hp := (KWSpectrum.Estimator.eq_2_4_projections lam).1
  apply hp
  have hz' : Module.finrank ℂ (QAlgorithms.Schur.spechtSpace lam) = 0 := hz
  simp [QAlgorithms.Schur.isotypicProjector, hz']

lemma specht_char_one {n : ℕ} (κ : SpechtModel n) (lam : Shape n) :
    QAlgorithms.Schur.spechtCharacter lam 1 = (spechtDim lam : ℂ) := by
  rw [← SpechtModel_trace κ lam 1, map_one]
  simp

lemma specht_char_inner {n : ℕ} (κ : SpechtModel n) (lam mu : Shape n) :
    (n.factorial : ℂ)⁻¹ * ∑ g : Equiv.Perm (Fin n),
      QAlgorithms.Schur.spechtCharacter lam g * QAlgorithms.Schur.spechtCharacter mu g⁻¹ =
      if lam = mu then 1 else 0 := by
  have hN : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hl : (spechtDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (spechtDim_pos lam))
  have hm : (spechtDim mu : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (spechtDim_pos mu))
  by_cases h : lam = mu
  · subst mu
    rw [if_pos rfl]
    have hp := (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.1
    have he := congrArg (fun A : Op (Word n n) => A id id) hp
    rw [isotypic_product_identity_entry, isotypic_identity_entry, specht_char_one κ] at he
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

lemma SpechtModel_irreducible {n : ℕ} (κ : SpechtModel n) (lam : Shape n) :
    Irreducible (κ.action lam) := by
  apply matrix_irreducible_of_end_finrank _ (spechtDim_pos lam)
  haveI : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (by simp [Nat.card_eq_fintype_card])
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (matrixRepresentation (κ.action lam)) (matrixRepresentation (κ.action lam))
  simp only [matrix_character_trace, SpechtModel_trace, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin] at h
  rw [specht_char_inner κ lam lam, if_pos rfl] at h
  exact_mod_cast h.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SpechtProperties
-- END Solutions.SpechtProperties

-- BEGIN Solutions.RepresentationEquivIrreducible
section p2mFlat_Solutions_RepresentationEquivIrreducible

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma representationEquiv_irreducible_iff {A G V W : Type*} [Field A] [Monoid G]
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    {rho : Representation A G V} {sig : Representation A G W} (e : rho.Equiv sig) :
    rho.IsIrreducible ↔ sig.IsIrreducible := by
  let f := Representation.IntertwiningMap.equivLinearMapAsModule rho sig e.toIntertwiningMap
  have hf : Function.Bijective f := e.toLinearEquiv.bijective
  rw [Representation.irreducible_iff_isSimpleModule_asModule,
    Representation.irreducible_iff_isSimpleModule_asModule]
  exact LinearMap.isSimpleModule_iff_of_bijective f hf

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RepresentationEquivIrreducible
-- END Solutions.RepresentationEquivIrreducible

-- BEGIN Solutions.QuantumSpechtRepresentation
section p2mFlat_Solutions_QuantumSpechtRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def quantumSpechtRep {n : ℕ} (lam : Shape n) :
    Representation ℂ (Equiv.Perm (Fin n)) (QAlgorithms.Schur.spechtSpace lam) where
  toFun g := QAlgorithms.Schur.spechtRepresentation lam g
  map_one' := spechtRepresentation_one lam
  map_mul' p q := spechtRepresentation_mul lam p q

def quantumSpechtCoordinates {n : ℕ} (lam : Shape n) :
    (quantumSpechtRep lam).Equiv (matrixRepresentation (standardSpechtHom lam)) :=
  {toLinearEquiv := (stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)).repr.toLinearEquiv
   isIntertwining' g := by
    apply LinearMap.ext
    intro x
    ext i
    let b : OrthonormalBasis (Fin (spechtDim lam)) ℂ (QAlgorithms.Schur.spechtSpace lam) :=
      stdOrthonormalBasis ℂ (QAlgorithms.Schur.spechtSpace lam)
    change b.repr (QAlgorithms.Schur.spechtRepresentation lam g x) i=
      (standardSpecht lam g *ᵥ (fun j => b.repr x j)) i
    rw [OrthonormalBasis.repr_apply_apply]
    change inner ℂ (b i) (QAlgorithms.Schur.spechtRepresentation lam g x)=
      ∑ j : Fin (spechtDim lam),inner ℂ (b i) (QAlgorithms.Schur.spechtRepresentation lam g (b j))*b.repr x j
    conv_lhs => rw [← b.sum_repr x,map_sum,CStarModule.inner_sum_right]
    simp only [map_smul,CStarModule.inner_smul_right_complex,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring}


lemma quantumSpechtRep_irreducible {n : ℕ} (lam : Shape n) : (quantumSpechtRep lam).IsIrreducible := by
  have hm : (matrixRepresentation (standardSpechtHom lam)).IsIrreducible :=
    matrixRepresentation_irreducible _ (SpechtModel_irreducible (canonicalSpechtModel n) lam)
  exact (representationEquiv_irreducible_iff (quantumSpechtCoordinates lam)).mpr hm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_QuantumSpechtRepresentation
-- END Solutions.QuantumSpechtRepresentation

-- BEGIN Solutions.QuantumSpechtSaxl
section p2mFlat_Solutions_QuantumSpechtSaxl

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def quantumSpechtToSaxl {n : ℕ} (lam : Shape n) :
    QAlgorithms.Schur.spechtSpace lam →ₗ[ℂ] OAI.Saxl.Specht (quantumSpechtTableau lam) :=
  {toFun := fun x => ⟨regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam)) x.val,by
      obtain ⟨y,hy⟩ := x.property
      rw [← hy]
      exact youngRight_orbit_mem lam y⟩
   map_add' x y := by apply Subtype.ext;exact map_add _ x.val y.val
   map_smul' z x := by apply Subtype.ext;exact map_smul _ z x.val}

def quantumSpechtSaxlIntertwiner {n : ℕ} (lam : Shape n) :
    Representation.IntertwiningMap (quantumSpechtRep lam) (OAI.Saxl.spechtRep (quantumSpechtTableau lam)) :=
  {toLinearMap := quantumSpechtToSaxl lam
   isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam))
      (QAlgorithms.Schur.spechtRepresentation lam g x).val=
      OAI.Saxl.wordRep n (lam.val.colLen 0) g
        (regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam)) x.val)
    rw [spechtRepresentation_coe]
    exact regularWordOrbitMap_intertwines _ g x.val}

lemma youngRight_orbit_rowWord {n : ℕ} (lam : Shape n) :
    regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam))
      (Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator lam) (regularKet 1))
      (OAI.Saxl.rowWord (quantumSpechtTableau lam))=
        ((QAlgorithms.Schur.rowPermutations lam).card:ℂ) := by
  have he := congrFun (youngRight_orbit_ket lam 1) (OAI.Saxl.rowWord (quantumSpechtTableau lam))
  rw [he]
  simp only [Finset.sum_apply,one_mul]
  calc
    _ = ∑ a ∈ QAlgorithms.Schur.rowPermutations lam,(1:ℂ) := by
      apply Finset.sum_congr rfl
      intro a ha
      change OAI.Saxl.polytabloid (quantumSpechtTableau lam)
        (OAI.Saxl.rowWord (quantumSpechtTableau lam) ∘ a)=1
      rw [quantumSpecht_rowWord_comp lam a ha,OAI.Saxl.polytabloid_rowWord]
    _ = _ := by simp

lemma quantumSpechtSaxlIntertwiner_ne_zero {n : ℕ} (lam : Shape n) : quantumSpechtSaxlIntertwiner lam≠0 := by
  intro he
  let y := Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator lam) (regularKet 1)
  let x : QAlgorithms.Schur.spechtSpace lam := ⟨y,⟨regularKet 1,rfl⟩⟩
  have hz := congrArg (fun f : Representation.IntertwiningMap (quantumSpechtRep lam)
      (OAI.Saxl.spechtRep (quantumSpechtTableau lam)) => (f x).val (OAI.Saxl.rowWord (quantumSpechtTableau lam))) he
  change regularWordOrbitMap (OAI.Saxl.rowWord (quantumSpechtTableau lam)) y
    (OAI.Saxl.rowWord (quantumSpechtTableau lam))=0 at hz
  rw [show y=Matrix.toEuclideanLin (QAlgorithms.Schur.youngRightOperator lam) (regularKet 1) from rfl,
    youngRight_orbit_rowWord] at hz
  exact (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (quantumSpecht_rowPermutations_nonempty lam))) hz

def quantumSpechtSaxlEquiv {n : ℕ} (lam : Shape n) :
    (quantumSpechtRep lam).Equiv (OAI.Saxl.spechtRep (quantumSpechtTableau lam)) := by
  haveI := quantumSpechtRep_irreducible lam
  haveI := OAI.Saxl.specht_irreducible (quantumSpechtTableau lam)
  exact (quantumSpechtSaxlIntertwiner lam).ofBijective
    ((Representation.IsIrreducible.bijective_or_eq_zero (quantumSpechtSaxlIntertwiner lam)).resolve_right
      (quantumSpechtSaxlIntertwiner_ne_zero lam))

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_QuantumSpechtSaxl
-- END Solutions.QuantumSpechtSaxl

-- BEGIN Solutions.WeightedBraid
section p2mFlat_Solutions_WeightedBraid

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma weighted_braid {V : Type} [AddCommGroup V] [Module ℂ V]
    (P Q : V →ₗ[ℂ] V) (v0 v1 v2 v12 v21 v121 : V) (a b c x y z : ℂ)
    (hP0 : P v0=a • v0+x • v1) (hQ0 : Q v0=b • v0+y • v2)
    (hP1 : P v1=(-a) • v1+x • v0) (hQ1 : Q v1=c • v1+z • v21)
    (hP2 : P v2=c • v2+z • v12) (hQ2 : Q v2=(-b) • v2+y • v0)
    (hP21 : P v21=b • v21+y • v121) (hQ12 : Q v12=a • v12+x • v121)
    (hx : x^2=1-a^2) (hy : y^2=1-b^2) (hc : a*b=(a+b)*c) :
    P (Q (P v0))=Q (P (Q v0)) := by
  have h0 : a^2*b+x^2*c=b^2*a+y^2*c := by
    rw [hx,hy]
    linear_combination (a-b)*hc
  have h1 : a*x*(b-c)=b*x*c := by linear_combination x*hc
  have h2 : a*y*c=b*y*(a-c) := by linear_combination -y*hc
  calc
    _ = (a^2*b+x^2*c) • v0+(a*x*(b-c)) • v1+(a*y*c) • v2+
        (a*y*z) • v12+(x*z*b) • v21+(x*z*y) • v121 := by
      simp only [hP0,hQ0,hQ1,hP1,hP2,hP21,map_add,map_smul]
      module
    _ = (b^2*a+y^2*c) • v0+(b*x*c) • v1+(b*y*(a-c)) • v2+
        (a*y*z) • v12+(x*z*b) • v21+(x*z*y) • v121 := by rw [h0,h1,h2]
    _ = _ := by
      simp only [hQ0,hP0,hP2,hQ1,hQ2,hQ12,map_add,map_smul]
      module

lemma inverse_difference_identity (r s : ℝ) (hr : r≠0) (hs : s≠0) (ht : r+s≠0) :
    r⁻¹*s⁻¹=(r⁻¹+s⁻¹)*(r+s)⁻¹ := by field_simp;ring

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WeightedBraid
-- END Solutions.WeightedBraid

-- BEGIN Solutions.YoungTableauOrder
section p2mFlat_Solutions_YoungTableauOrder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tableauShape_card {n : ℕ} (T : YoungTableau n) : (tableauShape T).cells.card=n := by
  change (Finset.univ.image T.val).card=n
  rw [Finset.card_image_of_injective _ T.property.1,Finset.card_fin]

lemma tableau_box_le_index {n : ℕ} (T : YoungTableau n) (i j : Fin n)
    (h : T.val i ≤ T.val j) : i ≤ j := by
  have hj : j.val+1 ≤ n := by omega
  obtain ⟨k,hk,he⟩ := T.property.2 (j.val+1) hj h ⟨j,by omega,rfl⟩
  have hki : k=i := T.property.1 he
  subst k
  exact Fin.le_iff_val_le_val.mpr (by omega)

lemma tableau_box_lt_index {n : ℕ} (T : YoungTableau n) (i j : Fin n)
    (h : T.val i < T.val j) : i < j := by
  have hle := tableau_box_le_index T i j h.le
  have hne : i≠j := by intro he;subst j;exact (lt_irrefl _) h
  exact lt_of_le_of_ne hle hne

lemma tableau_cell_index {n : ℕ} (T : YoungTableau n) (j : Fin n) (c : ℕ×ℕ)
    (hc : c ≤ T.val j) : ∃ i : Fin n,i ≤ j ∧ T.val i=c := by
  obtain ⟨i,hi,he⟩ := T.property.2 (j.val+1) (by omega) hc ⟨j,by omega,rfl⟩
  exact ⟨i,by exact Fin.le_iff_val_le_val.mpr (by omega),he⟩

lemma tableau_no_cell_between_adjacent {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (c : ℕ×ℕ) (hleft : T.val i.val < c) (hright : c < T.val (nextPosition i)) : False := by
  obtain ⟨j,hj,he⟩ := tableau_cell_index T (nextPosition i) c hright.le
  have hil : i.val < j := tableau_box_lt_index T i.val j (he ▸ hleft)
  have hjl : j < nextPosition i := tableau_box_lt_index T j (nextPosition i) (he ▸ hright)
  have hival : i.val.val < j.val := hil
  have hjval : j.val < i.val.val+1 := hjl
  omega

lemma tableau_adjacent_incomparable {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hrow : (T.val i.val).1≠(T.val (nextPosition i)).1)
    (hcol : (T.val i.val).2≠(T.val (nextPosition i)).2) :
    ¬ T.val i.val ≤ T.val (nextPosition i) ∧ ¬ T.val (nextPosition i) ≤ T.val i.val := by
  constructor
  · intro h
    have h1 : (T.val i.val).1 < (T.val (nextPosition i)).1 := lt_of_le_of_ne h.1 hrow
    have h2 : (T.val i.val).2 < (T.val (nextPosition i)).2 := lt_of_le_of_ne h.2 hcol
    let c : ℕ×ℕ := ((T.val i.val).1,(T.val (nextPosition i)).2)
    apply tableau_no_cell_between_adjacent T i c
    · change T.val i.val < ((T.val i.val).1,(T.val (nextPosition i)).2)
      exact lt_of_le_of_ne ⟨le_rfl,h.2⟩ (by intro he;have hv := congrArg (fun c : ℕ×ℕ => c.2) he;exact hcol hv)
    · change ((T.val i.val).1,(T.val (nextPosition i)).2) < T.val (nextPosition i)
      exact lt_of_le_of_ne ⟨h.1,le_rfl⟩ (by intro he;have hv := congrArg (fun c : ℕ×ℕ => c.1) he;exact hrow hv)
  · intro h
    have he := tableau_box_le_index T (nextPosition i) i.val h
    change i.val.val+1 ≤ i.val.val at he
    omega

def tableauCellsFunction {lam : YoungDiagram} (T : GTAlternating.Bases.SYT lam) :
    Fin lam.cells.card → {c : ℕ×ℕ // c ∈ lam.cells} := fun i =>
  ⟨T.val.val i,by
    have hm : T.val.val i ∈ (tableauShape T.val).cells := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    simpa only [T.property] using hm⟩

instance standardTableauFinite (lam : YoungDiagram) : Finite (GTAlternating.Bases.SYT lam) :=
  Finite.of_injective tableauCellsFunction (by
    intro T U he
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun he i))

instance standardTableauFintype (lam : YoungDiagram) : Fintype (GTAlternating.Bases.SYT lam) := Fintype.ofFinite _

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauOrder
-- END Solutions.YoungTableauOrder

-- BEGIN Solutions.YoungTableauAdjacent
section p2mFlat_Solutions_YoungTableauAdjacent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma adjacent_positions_ne {n : ℕ} (i : Adjacent n) : i.val≠nextPosition i := by
  intro h
  have he := congrArg Fin.val h
  change i.val.val=i.val.val+1 at he
  omega

lemma tableau_adjacent_same_row {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hrow : (T.val i.val).1=(T.val (nextPosition i)).1) :
    (T.val (nextPosition i)).2=(T.val i.val).2+1 := by
  have hlt : (T.val i.val).2 < (T.val (nextPosition i)).2 := by
    by_contra hh
    have he := tableau_box_le_index T (nextPosition i) i.val ⟨le_of_eq hrow.symm,by omega⟩
    change i.val.val+1 ≤ i.val.val at he
    omega
  by_contra hne
  have hgap : (T.val i.val).2+1 < (T.val (nextPosition i)).2 := by omega
  let c : ℕ×ℕ := ((T.val i.val).1,(T.val i.val).2+1)
  apply tableau_no_cell_between_adjacent T i c
  · dsimp only [c]
    apply lt_of_le_of_ne
    · exact ⟨le_rfl,by omega⟩
    · intro he
      have hv := congrArg (fun c : ℕ×ℕ => c.2) he
      dsimp [c] at hv
      omega
  · dsimp only [c]
    apply lt_of_le_of_ne
    · exact ⟨le_of_eq hrow,by omega⟩
    · intro he
      have hv := congrArg (fun c : ℕ×ℕ => c.2) he
      dsimp [c] at hv
      omega

lemma tableau_adjacent_same_column {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hcol : (T.val i.val).2=(T.val (nextPosition i)).2) :
    (T.val (nextPosition i)).1=(T.val i.val).1+1 := by
  have hlt : (T.val i.val).1 < (T.val (nextPosition i)).1 := by
    by_contra hh
    have he := tableau_box_le_index T (nextPosition i) i.val ⟨by omega,le_of_eq hcol.symm⟩
    change i.val.val+1 ≤ i.val.val at he
    omega
  by_contra hne
  have hgap : (T.val i.val).1+1 < (T.val (nextPosition i)).1 := by omega
  let c : ℕ×ℕ := ((T.val i.val).1+1,(T.val i.val).2)
  apply tableau_no_cell_between_adjacent T i c
  · dsimp only [c]
    apply lt_of_le_of_ne
    · exact ⟨by omega,le_rfl⟩
    · intro he
      have hv := congrArg (fun c : ℕ×ℕ => c.1) he
      dsimp [c] at hv
      omega
  · dsimp only [c]
    apply lt_of_le_of_ne
    · exact ⟨by omega,le_of_eq hcol⟩
    · intro he
      have hv := congrArg (fun c : ℕ×ℕ => c.1) he
      dsimp [c] at hv
      omega

lemma tableau_adjacent_content_ne {n : ℕ} (T : YoungTableau n) (i : Adjacent n) :
    boxContent (T.val i.val)≠boxContent (T.val (nextPosition i)) := by
  intro hcontent
  have hinc : (T.val i.val).1 < (T.val (nextPosition i)).1 := by
    by_contra hh
    have hrow : (T.val (nextPosition i)).1 ≤ (T.val i.val).1 := by omega
    have hcol : (T.val (nextPosition i)).2 ≤ (T.val i.val).2 := by dsimp [boxContent] at hcontent;omega
    have he := tableau_box_le_index T (nextPosition i) i.val ⟨hrow,hcol⟩
    change i.val.val+1 ≤ i.val.val at he
    omega
  have hcol : (T.val i.val).2 < (T.val (nextPosition i)).2 := by dsimp [boxContent] at hcontent;omega
  have hrne : (T.val i.val).1≠(T.val (nextPosition i)).1 := ne_of_lt hinc
  have hcne : (T.val i.val).2≠(T.val (nextPosition i)).2 := ne_of_lt hcol
  exact (tableau_adjacent_incomparable T i hrne hcne).1 ⟨hinc.le,hcol.le⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauAdjacent
-- END Solutions.YoungTableauAdjacent

-- BEGIN Solutions.YoungTableauSwap
section p2mFlat_Solutions_YoungTableauSwap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma adjacent_swap_prefix_index {n m : ℕ} (i : Adjacent n) (k j : Fin n)
    (hk : k.val < m) (hj : j ≤ adjacentPerm i k) (hbad : ¬(k=i.val ∧ j=i.val)) :
    (adjacentPerm i j).val < m := by
  by_cases hj0 : j=i.val
  · subst j
    rw [adjacentPerm,Equiv.swap_apply_left]
    by_cases hk1 : k=nextPosition i
    · subst k;exact hk
    · have hk0 : k≠i.val := by intro he;exact hbad ⟨he,rfl⟩
      rw [show adjacentPerm i k=k from Equiv.swap_apply_of_ne_of_ne hk0 hk1] at hj
      have hlt : i.val < k := lt_of_le_of_ne hj (Ne.symm hk0)
      have hv : i.val.val < k.val := hlt
      change i.val.val+1 < m
      omega
  · by_cases hj1 : j=nextPosition i
    · subst j
      rw [adjacentPerm,Equiv.swap_apply_right]
      by_cases hk0 : k=i.val
      · subst k;exact hk
      · by_cases hk1 : k=nextPosition i
        · subst k
          rw [adjacentPerm,Equiv.swap_apply_right] at hj
          have hv : i.val.val+1 ≤ i.val.val := hj
          omega
        · rw [show adjacentPerm i k=k from Equiv.swap_apply_of_ne_of_ne hk0 hk1] at hj
          have hv : i.val.val+1 ≤ k.val := hj
          change i.val.val < m
          omega
    · rw [show adjacentPerm i j=j from Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      by_cases hk0 : k=i.val
      · subst k
        rw [adjacentPerm,Equiv.swap_apply_left] at hj
        have hlt : j < nextPosition i := lt_of_le_of_ne hj hj1
        have hv : j.val < i.val.val+1 := hlt
        omega
      · by_cases hk1 : k=nextPosition i
        · subst k
          rw [adjacentPerm,Equiv.swap_apply_right] at hj
          have hv : j.val ≤ i.val.val := hj
          change i.val.val+1 < m at hk
          omega
        · rw [show adjacentPerm i k=k from Equiv.swap_apply_of_ne_of_ne hk0 hk1] at hj
          exact lt_of_le_of_lt (show j.val ≤ k.val from hj) hk

def swapYoungTableau {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hrow : (T.val i.val).1≠(T.val (nextPosition i)).1)
    (hcol : (T.val i.val).2≠(T.val (nextPosition i)).2) : YoungTableau n :=
  ⟨T.val ∘ adjacentPerm i,⟨T.property.1.comp (adjacentPerm i).injective,by
    intro m hm b a hab hb
    obtain ⟨k,hk,hkb⟩ := hb
    change T.val (adjacentPerm i k)=b at hkb
    obtain ⟨j,hj,hja⟩ := tableau_cell_index T (adjacentPerm i k) a (by rw [hkb];exact hab)
    have hbad : ¬(k=i.val ∧ j=i.val) := by
      rintro ⟨rfl,rfl⟩
      apply (tableau_adjacent_incomparable T i hrow hcol).1
      have hcell : T.val i.val ≤ T.val (adjacentPerm i i.val) := by rw [hja,hkb];exact hab
      simpa only [adjacentPerm,Equiv.swap_apply_left] using hcell
    refine ⟨adjacentPerm i j,adjacent_swap_prefix_index i k j hk hj hbad,?_⟩
    change T.val (adjacentPerm i (adjacentPerm i j))=a
    simpa only [adjacentPerm,Equiv.swap_apply_self] using hja⟩⟩

lemma swapYoungTableau_shape {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hrow : (T.val i.val).1≠(T.val (nextPosition i)).1)
    (hcol : (T.val i.val).2≠(T.val (nextPosition i)).2) :
    tableauShape (swapYoungTableau T i hrow hcol)=tableauShape T := by
  apply YoungDiagram.ext
  ext a
  simp only [tableauShape,swapYoungTableau,Finset.mem_image,Function.comp_apply]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨adjacentPerm i j,Finset.mem_univ _,he⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨adjacentPerm i j,Finset.mem_univ _,by simpa only [adjacentPerm,Equiv.swap_apply_self] using he⟩

def swapStandardTableau {lam : YoungDiagram} (T : GTAlternating.Bases.SYT lam)
    (i : Adjacent lam.cells.card)
    (hrow : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hcol : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) : GTAlternating.Bases.SYT lam :=
  ⟨swapYoungTableau T.val i hrow hcol,(swapYoungTableau_shape T.val i hrow hcol).trans T.property⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauSwap
-- END Solutions.YoungTableauSwap

-- BEGIN Solutions.YoungStandardSwap
section p2mFlat_Solutions_YoungStandardSwap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma swapStandardTableau_apply {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (hr : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hc : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) (j : Fin lam.cells.card) :
    (swapStandardTableau T i hr hc).val.val j=T.val.val (adjacentPerm i j) := rfl

lemma swapStandardTableau_lower {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (hr : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hc : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) :
    (swapStandardTableau T i hr hc).val.val i.val=T.val.val (nextPosition i) := by
  simp only [swapStandardTableau_apply,adjacentPerm,Equiv.swap_apply_left]

lemma swapStandardTableau_upper {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (hr : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hc : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) :
    (swapStandardTableau T i hr hc).val.val (nextPosition i)=T.val.val i.val := by
  simp only [swapStandardTableau_apply,adjacentPerm,Equiv.swap_apply_right]

lemma swapStandardTableau_ne {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (hr : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hc : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) : swapStandardTableau T i hr hc≠T := by
  intro he
  have h := congrArg (fun U : SYT lam => U.val.val i.val) he
  rw [swapStandardTableau_lower] at h
  exact (adjacent_positions_ne i).symm (T.val.property.1 h)

lemma standardTableau_boxOf_injective {lam : YoungDiagram} (T U : SYT lam)
    (h : ∀ k : ℕ,boxOf T.val k=boxOf U.val k) : T=U := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  simpa only [boxOf,dif_pos k.isLt] using h k.val

lemma swapStandardTableau_boxOf {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (hr : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hc : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) (k : ℕ) :
    boxOf (swapStandardTableau T i hr hc).val k=
      boxOf T.val (if k=i.val.val then i.val.val+1 else if k=i.val.val+1 then i.val.val else k) := by
  by_cases hk0 : k=i.val.val
  · subst k
    simp [boxOf,swapStandardTableau,swapYoungTableau,adjacentPerm,nextPosition,i.property,i.val.isLt]
  · by_cases hk1 : k=i.val.val+1
    · subst k
      simp [boxOf,swapStandardTableau,swapYoungTableau,adjacentPerm,nextPosition,i.property,i.val.isLt]
    · simp only [if_neg hk0,if_neg hk1]
      by_cases hk : k < lam.cells.card
      · rw [boxOf,boxOf,dif_pos hk,dif_pos hk,swapStandardTableau_apply]
        have h0 : (⟨k,hk⟩:Fin lam.cells.card)≠i.val := by intro he;exact hk0 (congrArg Fin.val he)
        have h1 : (⟨k,hk⟩:Fin lam.cells.card)≠nextPosition i := by intro he;exact hk1 (congrArg Fin.val he)
        rw [adjacentPerm,Equiv.swap_apply_of_ne_of_ne h0 h1]
      · rw [boxOf,boxOf,dif_neg hk,dif_neg hk]

lemma swapVec_eq_standardSwap {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (hr : (T.val.val i.val).1≠(T.val.val (nextPosition i)).1)
    (hc : (T.val.val i.val).2≠(T.val.val (nextPosition i)).2) :
    swapVec T i.val.val=Finsupp.single (swapStandardTableau T i hr hc) 1 := by
  let U := swapStandardTableau T i hr hc
  have he : ∃ V : SYT lam,∀ k,boxOf V.val k=
      boxOf T.val (if k=i.val.val then i.val.val+1 else if k=i.val.val+1 then i.val.val else k) :=
    ⟨U,swapStandardTableau_boxOf T i hr hc⟩
  unfold swapVec
  rw [dif_pos he]
  congr 1
  apply standardTableau_boxOf_injective
  intro k
  exact (he.choose_spec k).trans (swapStandardTableau_boxOf T i hr hc k).symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungStandardSwap
-- END Solutions.YoungStandardSwap

-- BEGIN Solutions.YoungTableauContents
section p2mFlat_Solutions_YoungTableauContents

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tableau_strict_cell_index {n : ℕ} (T : YoungTableau n) (i j : Fin n) (c : ℕ×ℕ)
    (hl : T.val i < c) (hr : c < T.val j) : ∃ k : Fin n,i < k ∧ k < j ∧ T.val k=c := by
  obtain ⟨k,hk,he⟩ := tableau_cell_index T j c hr.le
  refine ⟨k,?_,?_,he⟩
  · apply tableau_box_lt_index T i k
    rw [he]
    exact hl
  · apply tableau_box_lt_index T k j
    rw [he]
    exact hr

lemma tableau_two_step_content_ne {n : ℕ} (T : YoungTableau n) (i j : Fin n)
    (hij : j.val=i.val+2) : boxContent (T.val i)≠boxContent (T.val j) := by
  intro he
  have hr : (T.val i).1 < (T.val j).1 := by
    by_contra hh
    have hrow : (T.val j).1 ≤ (T.val i).1 := by omega
    have hcol : (T.val j).2 ≤ (T.val i).2 := by dsimp [boxContent] at he;omega
    have hindex := tableau_box_le_index T j i ⟨hrow,hcol⟩
    have hv : j.val ≤ i.val := hindex
    omega
  have hc : (T.val i).2 < (T.val j).2 := by dsimp [boxContent] at he;omega
  let u : ℕ×ℕ := ((T.val i).1,(T.val i).2+1)
  let v : ℕ×ℕ := ((T.val i).1+1,(T.val i).2)
  have hul : T.val i < u := by
    dsimp only [u]
    apply lt_of_le_of_ne (show T.val i ≤ u from ⟨le_rfl,by dsimp [u];omega⟩)
    intro h
    have hv := congrArg (fun c : ℕ×ℕ => c.2) h
    try dsimp only [u,v] at hv
    omega
  have hur : u < T.val j := by
    dsimp only [u]
    apply lt_of_le_of_ne (show u ≤ T.val j from ⟨hr.le,by dsimp [u];omega⟩)
    intro h
    have hv := congrArg (fun c : ℕ×ℕ => c.1) h
    try dsimp only [u,v] at hv
    omega
  have hvl : T.val i < v := by
    dsimp only [v]
    apply lt_of_le_of_ne (show T.val i ≤ v from ⟨by dsimp [v];omega,le_rfl⟩)
    intro h
    have hv := congrArg (fun c : ℕ×ℕ => c.1) h
    try dsimp only [u,v] at hv
    omega
  have hvr : v < T.val j := by
    dsimp only [v]
    apply lt_of_le_of_ne (show v ≤ T.val j from ⟨by dsimp [v];omega,hc.le⟩)
    intro h
    have hv := congrArg (fun c : ℕ×ℕ => c.2) h
    try dsimp only [u,v] at hv
    omega
  obtain ⟨k,hik,hkj,hku⟩ := tableau_strict_cell_index T i j u hul hur
  obtain ⟨l,hil,hlj,hlv⟩ := tableau_strict_cell_index T i j v hvl hvr
  have hkl : k=l := by apply Fin.ext;have hik' : i.val < k.val := hik;have hkj' : k.val < j.val := hkj;have hil' : i.val < l.val := hil;have hlj' : l.val < j.val := hlj;omega
  have huv : u=v := hku.symm.trans ((congrArg T.val hkl).trans hlv)
  have hbad := congrArg (fun c : ℕ×ℕ => c.1) huv
  dsimp [u,v] at hbad
  omega

lemma tableau_adjacent_row_content {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hr : (T.val i.val).1=(T.val (nextPosition i)).1) :
    boxContent (T.val (nextPosition i))-boxContent (T.val i.val)=1 := by
  have hc := tableau_adjacent_same_row T i hr
  dsimp [boxContent]
  omega

lemma tableau_adjacent_column_content {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hc : (T.val i.val).2=(T.val (nextPosition i)).2) :
    boxContent (T.val (nextPosition i))-boxContent (T.val i.val)=-1 := by
  have hr := tableau_adjacent_same_column T i hc
  dsimp [boxContent]
  omega

lemma tableau_adjacent_other_content {n : ℕ} (T : YoungTableau n) (i : Adjacent n)
    (hr : (T.val i.val).1≠(T.val (nextPosition i)).1)
    (hc : (T.val i.val).2≠(T.val (nextPosition i)).2) :
    (2:ℤ) ≤ boxContent (T.val (nextPosition i))-boxContent (T.val i.val) ∨
      boxContent (T.val (nextPosition i))-boxContent (T.val i.val) ≤ -2 := by
  have hinc := tableau_adjacent_incomparable T i hr hc
  rcases lt_or_gt_of_ne hr with hr'|hr'
  · right
    have hc' : (T.val (nextPosition i)).2 < (T.val i.val).2 := by
      by_contra hh
      exact hinc.1 ⟨hr'.le,by omega⟩
    dsimp [boxContent]
    omega
  · left
    have hc' : (T.val i.val).2 < (T.val (nextPosition i)).2 := by
      by_contra hh
      exact hinc.2 ⟨hr'.le,by omega⟩
    dsimp [boxContent]
    omega

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauContents
-- END Solutions.YoungTableauContents

-- BEGIN Solutions.RepresentationReindex
section p2mFlat_Solutions_RepresentationReindex

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma reindex_mul {a b c a' b' c' : Type} [Fintype b] [Fintype b']
    (ea : a ≃ a') (eb : b ≃ b') (ec : c ≃ c') (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    (Matrix.reindex ea eb A * Matrix.reindex eb ec B : Matrix a' c' ℂ) = Matrix.reindex ea ec (A * B) :=
  Matrix.reindexLinearEquiv_mul ℂ ℂ ea eb ec A B

lemma reindex_one {a b : Type} [DecidableEq a] [DecidableEq b] (e : a ≃ b) :
    Matrix.reindex e e (1 : Op a) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

def reindexStarAlgEquiv {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) : Op a ≃⋆ₐ[ℂ] Op b :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_star' := by intro M; rfl
    map_smul' := by intro c M; rfl }

def reindexUnitaryHom {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) : Matrix.unitaryGroup a ℂ →* Matrix.unitaryGroup b ℂ where
  toFun U := ⟨Matrix.reindex e e (U : Op a), Unitary.map_mem (reindexStarAlgEquiv e) U.property⟩
  map_one' := by apply Subtype.ext; exact reindex_one e
  map_mul' U V := by apply Subtype.ext; exact (reindex_mul e e e _ _).symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RepresentationReindex
-- END Solutions.RepresentationReindex












-- BEGIN Solutions.TraceNormBounds
section p2mFlat_Solutions_TraceNormBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def inclusionMatrix {a b : Type} (e : a ↪ b) : Matrix b a ℂ :=
  fun y x => if y=e x then 1 else 0

lemma inclusionMatrix_isometry {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (e : a ↪ b) : (inclusionMatrix e)ᴴ * inclusionMatrix e = 1 := by
  ext x y
  simp [inclusionMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,e.injective.eq_iff,eq_comm]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TraceNormBounds
-- END Solutions.TraceNormBounds

-- BEGIN Solutions.ClassicalGatePrimitives
section p2mFlat_Solutions_ClassicalGatePrimitives

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def basisPermutationUnitary {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) :
    Matrix.unitaryGroup a ℂ := by
  let P : Op a := inclusionMatrix e.toEmbedding
  have hP : Pᴴ*P=1 := inclusionMatrix_isometry e.toEmbedding
  exact ⟨P,hP,mul_eq_one_comm.mp hP⟩

lemma basisPermutationUnitary_apply {a : Type} [Fintype a] [DecidableEq a]
    (e : a ≃ a) (x y : a) :
    (basisPermutationUnitary e : Op a) x y = if x=e y then 1 else 0 := by
  simp [basisPermutationUnitary,inclusionMatrix]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ClassicalGatePrimitives
-- END Solutions.ClassicalGatePrimitives

-- BEGIN Solutions.PermutationMatrixAlgebra
section p2mFlat_Solutions_PermutationMatrixAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise ENNReal
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma basisPermutation_mul {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) (A : Op a) :
    (basisPermutationUnitary e : Op a)*A = A.submatrix e.symm id := by
  ext x y
  simp only [Matrix.mul_apply,basisPermutationUnitary_apply,ite_mul,one_mul,zero_mul,
    ← e.symm_apply_eq,Matrix.submatrix_apply,id_eq]
  simp

lemma basisPermutation_conjTranspose {a : Type} [Fintype a] [DecidableEq a] (e : a ≃ a) :
    (basisPermutationUnitary e : Op a)ᴴ = (basisPermutationUnitary e.symm : Op a) := by
  ext x y
  simp only [Matrix.conjTranspose_apply,basisPermutationUnitary_apply]
  by_cases h : x=e.symm y
  · have hy : y=e x := by rw [h,e.apply_symm_apply]
    simp only [if_pos h,if_pos hy,star_one]
  · have hy : ¬y=e x := by intro hy;apply h;rw [hy,e.symm_apply_apply]
    simp only [if_neg h,if_neg hy,star_zero]

lemma basisPermutation_mul_basis {a : Type} [Fintype a] [DecidableEq a] (e f : a ≃ a) :
    (basisPermutationUnitary e : Op a)*(basisPermutationUnitary f : Op a) =
      (basisPermutationUnitary (f.trans e) : Op a) := by
  rw [basisPermutation_mul]
  ext x y
  simp only [Matrix.submatrix_apply,id_eq,basisPermutationUnitary_apply,Equiv.trans_apply,e.symm_apply_eq]
  split_ifs <;> rfl

lemma basisPermutation_refl {a : Type} [Fintype a] [DecidableEq a] :
    (basisPermutationUnitary (Equiv.refl a) : Op a)=1 := by
  ext x y
  simp [basisPermutationUnitary_apply,Matrix.one_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PermutationMatrixAlgebra
-- END Solutions.PermutationMatrixAlgebra

-- BEGIN Solutions.InvolutionReflection
section p2mFlat_Solutions_InvolutionReflection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma permutation_mul_diagonal {a : Type} [Fintype a] [DecidableEq a] (p : a ≃ a) (f : a → ℂ) :
    (basisPermutationUnitary p : Op a)*Matrix.diagonal f=
      Matrix.diagonal (fun i => f (p.symm i))*(basisPermutationUnitary p : Op a) := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : i=p j
  · subst i
    simp [basisPermutationUnitary_apply]
  · simp only [basisPermutationUnitary_apply,if_neg hi,zero_mul,mul_zero]

lemma involution_equiv_symm {a : Type} (p : a ≃ a) (hp : Function.Involutive p) : p.symm=p := by
  apply Equiv.ext
  intro i
  apply p.injective
  rw [p.apply_symm_apply,hp i]

def involutionReflectionMatrix {a : Type} [Fintype a] [DecidableEq a]
    (p : a ≃ a) (c b : a → ℝ) : Op a :=
  Matrix.diagonal (fun i => (c i:ℂ))+
    Matrix.diagonal (fun i => (b i:ℂ))*(basisPermutationUnitary p : Op a)

lemma involutionReflectionMatrix_unitary {a : Type} [Fintype a] [DecidableEq a]
    (p : a ≃ a) (hp : Function.Involutive p) (c b : a → ℝ)
    (hnorm : ∀ i,c i^2+b i^2=1) (hb : ∀ i,b (p i)=b i)
    (hcross : ∀ i,b i*(c i+c (p i))=0) :
    (involutionReflectionMatrix p c b)ᴴ*involutionReflectionMatrix p c b=1 := by
  let D : Op a := Matrix.diagonal (fun i => (c i:ℂ))
  let B : Op a := Matrix.diagonal (fun i => (b i:ℂ))
  let E : Op a := Matrix.diagonal (fun i => (c (p i):ℂ))
  let P : Op a := basisPermutationUnitary p
  let Y : Op a := B*P
  have hinv := involution_equiv_symm p hp
  have hPD : P*D=E*P := by
    simpa only [D,E,P,hinv] using permutation_mul_diagonal p (fun i => (c i:ℂ))
  have hPB : P*B=B*P := by
    simpa only [B,P,hinv,hb] using permutation_mul_diagonal p (fun i => (b i:ℂ))
  have hPP : P*P=1 := by
    have he : p.trans p=Equiv.refl _ := by apply Equiv.ext;exact hp
    rw [show P=(basisPermutationUnitary p : Op a) from rfl,basisPermutation_mul_basis,he,basisPermutation_refl]
  have hPstar : Pᴴ=P := by
    change (basisPermutationUnitary p : Op a)ᴴ=(basisPermutationUnitary p : Op a)
    rw [basisPermutation_conjTranspose,hinv]
  have hDstar : Dᴴ=D := by simp [D,Matrix.diagonal_conjTranspose]
  have hBstar : Bᴴ=B := by simp [B,Matrix.diagonal_conjTranspose]
  have hYstar : Yᴴ=Y := by
    change (B*P)ᴴ=B*P
    rw [Matrix.conjTranspose_mul,hPstar,hBstar,hPB]
  have hYsq : Y*Y=B*B := by
    change (B*P)*(B*P)=B*B
    rw [Matrix.mul_assoc,← Matrix.mul_assoc P B P,hPB,Matrix.mul_assoc,hPP,Matrix.mul_one]
  have hsum : D*D+B*B=1 := by
    dsimp only [D,B]
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext i
    have hi : (c i:ℂ)^2+(b i:ℂ)^2=1 := by exact_mod_cast hnorm i
    simpa only [pow_two] using hi
  have hzero : D*B+B*E=0 := by
    dsimp only [D,B,E]
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,Matrix.diagonal_add]
    apply Matrix.diagonal_eq_zero.mpr
    funext i
    have hi : (b i:ℂ)*((c i:ℂ)+(c (p i):ℂ))=0 := by exact_mod_cast hcross i
    change (c i:ℂ)*(b i:ℂ)+(b i:ℂ)*(c (p i):ℂ)=0
    linear_combination hi
  have hXY : D*Y+Y*D=0 := by
    change D*(B*P)+(B*P)*D=0
    rw [Matrix.mul_assoc B P D,hPD,← Matrix.mul_assoc B E P,← Matrix.mul_assoc D B P,
      ← Matrix.add_mul,hzero,Matrix.zero_mul]
  have hHerm : (D+Y)ᴴ=D+Y := by rw [Matrix.conjTranspose_add,hDstar,hYstar]
  change (D+Y)ᴴ*(D+Y)=1
  rw [hHerm]
  calc
    _ = (D*D+Y*Y)+(D*Y+Y*D) := by noncomm_ring
    _ = 1 := by rw [hYsq,hsum,hXY,add_zero]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_InvolutionReflection
-- END Solutions.InvolutionReflection

-- BEGIN Solutions.YoungTableauPartner
section p2mFlat_Solutions_YoungTableauPartner

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def tableauCanSwap {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card) : Prop :=
  (T.val.val i.val).1≠(T.val.val (nextPosition i)).1 ∧
  (T.val.val i.val).2≠(T.val.val (nextPosition i)).2

def tableauPartner {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) : SYT lam :=
  if h : tableauCanSwap T i then swapStandardTableau T i h.1 h.2 else T

lemma tableauPartner_of_canSwap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : tableauCanSwap T i) : tableauPartner i T=swapStandardTableau T i h.1 h.2 := dif_pos h

lemma tableauPartner_of_not_canSwap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : ¬tableauCanSwap T i) : tableauPartner i T=T := dif_neg h

lemma tableauCanSwap_partner {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : tableauCanSwap T i) : tableauCanSwap (tableauPartner i T) i := by
  rw [tableauPartner_of_canSwap i T h]
  exact ⟨by simpa only [swapStandardTableau_lower,swapStandardTableau_upper] using h.1.symm,
    by simpa only [swapStandardTableau_lower,swapStandardTableau_upper] using h.2.symm⟩

lemma tableauPartner_involutive {lam : YoungDiagram} (i : Adjacent lam.cells.card) :
    Function.Involutive (tableauPartner i) := by
  intro T
  by_cases h : tableauCanSwap T i
  · have h' := tableauCanSwap_partner i T h
    rw [tableauPartner_of_canSwap i _ h']
    apply Subtype.ext
    apply Subtype.ext
    funext j
    simp only [swapStandardTableau_apply,tableauPartner_of_canSwap i T h,
      adjacentPerm,Equiv.swap_apply_self]
  · rw [tableauPartner_of_not_canSwap i T h,tableauPartner_of_not_canSwap i T h]

def tableauPartnerEquiv {lam : YoungDiagram} (i : Adjacent lam.cells.card) : SYT lam ≃ SYT lam :=
  ⟨tableauPartner i,tableauPartner i,tableauPartner_involutive i,tableauPartner_involutive i⟩

def tableauContentDifference {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) : ℤ :=
  boxContent (T.val.val (nextPosition i))-boxContent (T.val.val i.val)

def tableauCosine {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) : ℝ :=
  (tableauContentDifference i T : ℝ)⁻¹

def tableauSine {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) : ℝ :=
  Real.sqrt (1-tableauCosine i T^2)

lemma tableauContentDifference_ne_zero {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    tableauContentDifference i T≠0 := by
  exact sub_ne_zero.mpr (tableau_adjacent_content_ne T.val i).symm

lemma tableauCosine_abs_le_one {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    |tableauCosine i T|≤1 := by
  have hi := Int.one_le_abs (tableauContentDifference_ne_zero i T)
  have hr : (1:ℝ)≤|(tableauContentDifference i T:ℝ)| := by exact_mod_cast hi
  simpa only [tableauCosine,abs_inv] using inv_le_one_of_one_le₀ hr

lemma tableauCosine_sq_le_one {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    tableauCosine i T^2≤1 := by
  have h := tableauCosine_abs_le_one i T
  have hp := (abs_le.mp h).1
  have hq := (abs_le.mp h).2
  nlinarith

lemma tableauCosine_sine_norm {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    tableauCosine i T^2+tableauSine i T^2=1 := by
  have h := Real.sq_sqrt (sub_nonneg.mpr (tableauCosine_sq_le_one i T))
  dsimp only [tableauSine]
  linarith

lemma tableauContentDifference_partner {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : tableauCanSwap T i) : tableauContentDifference i (tableauPartner i T)=-tableauContentDifference i T := by
  rw [tableauPartner_of_canSwap i T h]
  simp only [tableauContentDifference,swapStandardTableau_lower,swapStandardTableau_upper]
  ring

lemma tableauCosine_partner {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : tableauCanSwap T i) : tableauCosine i (tableauPartner i T)=-tableauCosine i T := by
  simp only [tableauCosine,tableauContentDifference_partner i T h,Int.cast_neg,inv_neg]

lemma tableauSine_partner {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    tableauSine i (tableauPartner i T)=tableauSine i T := by
  by_cases h : tableauCanSwap T i
  · simp only [tableauSine,tableauCosine_partner i T h,neg_sq]
  · rw [tableauPartner_of_not_canSwap i T h]

lemma tableauCosine_sq_of_not_canSwap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : ¬tableauCanSwap T i) : tableauCosine i T^2=1 := by
  simp only [tableauCanSwap,not_and_or,not_not] at h
  rcases h with hr|hc
  · have he := tableau_adjacent_row_content T.val i hr
    simp only [tableauCosine,tableauContentDifference,he,Int.cast_one,inv_one,one_pow]
  · have he := tableau_adjacent_column_content T.val i hc
    simp only [tableauCosine,tableauContentDifference,he,Int.cast_neg,Int.cast_one,inv_neg,inv_one,neg_one_sq]

lemma tableauSine_of_not_canSwap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : ¬tableauCanSwap T i) : tableauSine i T=0 := by
  simp only [tableauSine,tableauCosine_sq_of_not_canSwap i T h,sub_self,Real.sqrt_zero]

lemma tableauSine_cosine_cross {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    tableauSine i T*(tableauCosine i T+tableauCosine i (tableauPartner i T))=0 := by
  by_cases h : tableauCanSwap T i
  · rw [tableauCosine_partner i T h,add_neg_cancel,mul_zero]
  · rw [tableauSine_of_not_canSwap i T h,zero_mul]

def youngOrthogonalMatrix {lam : YoungDiagram} (i : Adjacent lam.cells.card) : Op (SYT lam) :=
  involutionReflectionMatrix (tableauPartnerEquiv i) (tableauCosine i) (tableauSine i)

lemma youngOrthogonalMatrix_unitary {lam : YoungDiagram} (i : Adjacent lam.cells.card) :
    (youngOrthogonalMatrix i)ᴴ*youngOrthogonalMatrix i=1 :=
  involutionReflectionMatrix_unitary _ (tableauPartner_involutive i) _ _
    (tableauCosine_sine_norm i) (tableauSine_partner i) (tableauSine_cosine_cross i)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauPartner
-- END Solutions.YoungTableauPartner

-- BEGIN Solutions.YoungOrthogonalAction
section p2mFlat_Solutions_YoungOrthogonalAction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngOrthogonalMatrix_apply {lam : YoungDiagram} (i : Adjacent lam.cells.card) (U T : SYT lam) :
    youngOrthogonalMatrix i U T=
      (if U=T then (tableauCosine i T:ℂ) else 0)+
      (if U=tableauPartner i T then (tableauSine i T:ℂ) else 0) := by
  unfold youngOrthogonalMatrix involutionReflectionMatrix
  rw [Matrix.add_apply,Matrix.diagonal_mul]
  simp only [Matrix.diagonal_apply,basisPermutationUnitary_apply,tableauPartnerEquiv,Equiv.coe_fn_mk]
  by_cases h : U=T
  · subst U
    by_cases h' : T=tableauPartner i T
    · simp only [if_true,if_pos h',mul_one]
    · simp only [if_true,if_neg h',mul_zero]
  · simp only [if_neg h]
    by_cases h' : U=tableauPartner i T
    · subst U
      simp [tableauSine_partner]
    · simp only [if_true,if_neg h',mul_zero]

lemma youngOrthogonalMatrix_single {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    youngOrthogonalMatrix i *ᵥ Pi.single T 1=
      (tableauCosine i T:ℂ) • Pi.single T 1+
      (tableauSine i T:ℂ) • Pi.single (tableauPartner i T) 1 := by
  ext U
  change (youngOrthogonalMatrix i *ᵥ Pi.single T 1) U=_
  rw [Matrix.mulVec_single]
  change youngOrthogonalMatrix i U T * 1=_
  rw [mul_one,youngOrthogonalMatrix_apply]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  split_ifs <;> simp_all

lemma sigma_single_orthogonal {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    sigma lam i.val.val (vT T)=
      (tableauCosine i T:ℂ) • vT T+
      (tableauSine i T:ℂ) • vT (tableauPartner i T) := by
  simp only [sigma,vT,Finsupp.linearCombination_single,one_smul,dif_pos i.property]
  have hnext : i.val.val+1 < lam.cells.card := i.property
  simp only [if_pos hnext,boxOf,dif_pos i.val.isLt,dif_pos hnext]
  by_cases hr : (T.val.val i.val).1=(T.val.val (nextPosition i)).1
  · have hc : tableauCosine i T=1 := by
      have h := tableau_adjacent_row_content T.val i hr
      simp only [tableauCosine,tableauContentDifference,h,Int.cast_one,inv_one]
    have hn : ¬tableauCanSwap T i := by intro h;exact h.1 hr
    rw [tableauSine_of_not_canSwap i T hn,hc]
    simp only [Complex.ofReal_one,Complex.ofReal_zero,one_smul,zero_smul,add_zero]
    simp only [nextPosition] at hr
    simp only [if_pos hr]
  · by_cases hcol : (T.val.val i.val).2=(T.val.val (nextPosition i)).2
    · have hc : tableauCosine i T = -1 := by
        have h := tableau_adjacent_column_content T.val i hcol
        simp only [tableauCosine,tableauContentDifference,h,Int.cast_neg,Int.cast_one,inv_neg,inv_one]
      have hn : ¬tableauCanSwap T i := by intro h;exact h.2 hcol
      rw [tableauSine_of_not_canSwap i T hn,hc]
      simp only [nextPosition] at hr hcol
      simp [hr,hcol]
    · have hs : tableauCanSwap T i := ⟨hr,hcol⟩
      have he : (Real.sqrt (1-1/(tableauContentDifference i T:ℝ)^2):ℂ)=
          (tableauSine i T:ℂ) := by
        congr 1
        simp only [tableauSine,tableauCosine,inv_pow,one_div]
      have hcast : (tableauContentDifference i T:ℂ)⁻¹=(tableauCosine i T:ℂ) := by
        simp only [tableauCosine,Complex.ofReal_inv,Int.cast_ofNat,Complex.ofReal_intCast]
      simp only [nextPosition] at hr hcol
      simp only [if_neg hr,if_neg hcol]
      change (tableauContentDifference i T:ℂ)⁻¹ • Finsupp.single T 1+
        (Real.sqrt (1-1/(tableauContentDifference i T:ℝ)^2):ℂ) • swapVec T i.val.val=_
      rw [hcast,he,swapVec_eq_standardSwap T i hs.1 hs.2,tableauPartner_of_canSwap i T hs]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungOrthogonalAction
-- END Solutions.YoungOrthogonalAction

-- BEGIN Solutions.YoungFormalWords
section p2mFlat_Solutions_YoungFormalWords

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev YoungWord (lam : YoungDiagram) := Fin lam.cells.card → ℕ×ℕ

def swapYoungWord {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) : YoungWord lam :=
  w ∘ adjacentPerm i

lemma swapYoungWord_involutive {lam : YoungDiagram} (i : Adjacent lam.cells.card) :
    Function.Involutive (swapYoungWord i) := by
  intro w
  funext j
  simp only [swapYoungWord,Function.comp_apply,adjacentPerm,Equiv.swap_apply_self]

def IsStandardWord {lam : YoungDiagram} (w : YoungWord lam) : Prop := ∃ T : SYT lam,T.val.val=w

def formalYoungVector {lam : YoungDiagram} (w : YoungWord lam) : V lam :=
  if h : IsStandardWord w then vT h.choose else 0

lemma standardWord_unique {lam : YoungDiagram} {T U : SYT lam} (h : T.val.val=U.val.val) : T=U := by
  apply Subtype.ext
  exact Subtype.ext h

lemma formalYoungVector_standard {lam : YoungDiagram} (T : SYT lam) :
    formalYoungVector T.val.val=vT T := by
  have h : IsStandardWord T.val.val := ⟨T,rfl⟩
  rw [formalYoungVector,dif_pos h]
  congr 1
  exact standardWord_unique h.choose_spec

lemma formalYoungVector_not_standard {lam : YoungDiagram} (w : YoungWord lam) (h : ¬IsStandardWord w) :
    formalYoungVector w=0 := dif_neg h

lemma tableauCanSwap_of_standard_swap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T U : SYT lam)
    (h : U.val.val=swapYoungWord i T.val.val) : tableauCanSwap T i := by
  have h0 : U.val.val i.val=T.val.val (nextPosition i) := by
    rw [h];simp only [swapYoungWord,Function.comp_apply,adjacentPerm,Equiv.swap_apply_left]
  have h1 : U.val.val (nextPosition i)=T.val.val i.val := by
    rw [h];simp only [swapYoungWord,Function.comp_apply,adjacentPerm,Equiv.swap_apply_right]
  constructor
  · intro hr
    have hc := tableau_adjacent_same_row T.val i hr
    have hle : U.val.val (nextPosition i)≤U.val.val i.val := by
      rw [h0,h1]
      exact ⟨hr.le,by omega⟩
    have he := tableau_box_le_index U.val (nextPosition i) i.val hle
    have hv : i.val.val+1 ≤ i.val.val := he
    omega
  · intro hc
    have hr := tableau_adjacent_same_column T.val i hc
    have hle : U.val.val (nextPosition i)≤U.val.val i.val := by
      rw [h0,h1]
      exact ⟨by omega,hc.le⟩
    have he := tableau_box_le_index U.val (nextPosition i) i.val hle
    have hv : i.val.val+1 ≤ i.val.val := he
    omega

lemma formalYoungVector_swap_standard {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : tableauCanSwap T i) : formalYoungVector (swapYoungWord i T.val.val)=vT (tableauPartner i T) := by
  rw [tableauPartner_of_canSwap i T h]
  exact formalYoungVector_standard (swapStandardTableau T i h.1 h.2)

lemma formalYoungVector_swap_not_standard {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam)
    (h : ¬tableauCanSwap T i) : formalYoungVector (swapYoungWord i T.val.val)=0 := by
  apply formalYoungVector_not_standard
  rintro ⟨U,hU⟩
  exact h (tableauCanSwap_of_standard_swap i T U hU)

def wordContentDifference {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) : ℤ :=
  boxContent (w (nextPosition i))-boxContent (w i.val)

def wordCosine {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) : ℝ :=
  (wordContentDifference i w:ℝ)⁻¹

def wordSine {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) : ℝ :=
  Real.sqrt (1-wordCosine i w^2)

lemma wordCosine_swap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) :
    wordCosine i (swapYoungWord i w)=-wordCosine i w := by
  simp only [wordCosine,wordContentDifference,swapYoungWord,Function.comp_apply,
    adjacentPerm,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [← neg_sub,Int.cast_neg,inv_neg]

lemma wordSine_swap {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) :
    wordSine i (swapYoungWord i w)=wordSine i w := by
  simp only [wordSine,wordCosine_swap,neg_sq]

lemma sigma_formalYoungVector {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) :
    sigma lam i.val.val (formalYoungVector w)=
      (wordCosine i w:ℂ) • formalYoungVector w+
      (wordSine i w:ℂ) • formalYoungVector (swapYoungWord i w) := by
  by_cases hw : IsStandardWord w
  · obtain ⟨T,rfl⟩ := hw
    rw [formalYoungVector_standard,sigma_single_orthogonal]
    by_cases h : tableauCanSwap T i
    · rw [formalYoungVector_swap_standard i T h]
      rfl
    · rw [formalYoungVector_swap_not_standard i T h,smul_zero,add_zero,
        tableauSine_of_not_canSwap i T h,Complex.ofReal_zero,zero_smul,add_zero]
      rfl
  · rw [formalYoungVector_not_standard w hw,map_zero,smul_zero,zero_add]
    by_cases hs : IsStandardWord (swapYoungWord i w)
    · obtain ⟨T,hT⟩ := hs
      have he : w=swapYoungWord i T.val.val := by
        rw [hT,swapYoungWord_involutive i w]
      have hn : ¬tableauCanSwap T i := by
        intro h
        apply hw
        rw [he]
        exact ⟨swapStandardTableau T i h.1 h.2,rfl⟩
      have hb : wordSine i w=0 := by
        rw [he,wordSine_swap]
        exact tableauSine_of_not_canSwap i T hn
      rw [hb,Complex.ofReal_zero,zero_smul]
    · rw [formalYoungVector_not_standard _ hs,smul_zero]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFormalWords
-- END Solutions.YoungFormalWords

-- BEGIN Solutions.YoungWordBraidCoordinates
section p2mFlat_Solutions_YoungWordBraidCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma nextPosition_eq_adjacent {n : ℕ} (i j : Adjacent n) (h : j.val.val=i.val.val+1) :
    nextPosition i=j.val := Fin.ext h.symm

lemma adjacent_triple_ne {n : ℕ} (i j : Adjacent n) (h : j.val.val=i.val.val+1) :
    i.val≠j.val ∧ i.val≠nextPosition j ∧ j.val≠nextPosition j := by
  have hv : (nextPosition j).val=j.val.val+1 := rfl
  constructor
  · intro he;have he' := congrArg Fin.val he;omega
  constructor <;> intro he <;> have he' := congrArg Fin.val he <;> omega

lemma adjacentPerm_braid {n : ℕ} (i j : Adjacent n) (h : j.val.val=i.val.val+1) :
    ∀ k,adjacentPerm i (adjacentPerm j (adjacentPerm i k))=
      adjacentPerm j (adjacentPerm i (adjacentPerm j k)) := by
  have hn := adjacent_triple_ne i j h
  have he := nextPosition_eq_adjacent i j h
  intro k
  simp only [adjacentPerm,he]
  by_cases hk0 : k=i.val
  · subst k
    simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hn.2.1.symm hn.2.2.symm,
      Equiv.swap_apply_of_ne_of_ne hn.1 hn.2.1]
  · by_cases hk1 : k=j.val
    · subst k
      simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hn.2.1.symm hn.2.2.symm,
        Equiv.swap_apply_of_ne_of_ne hn.1 hn.2.1]
    · by_cases hk2 : k=nextPosition j
      · subst k
        simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hn.2.1.symm hn.2.2.symm,
          Equiv.swap_apply_of_ne_of_ne hn.1 hn.2.1]
      · simp only [Equiv.swap_apply_of_ne_of_ne hk0 hk1,Equiv.swap_apply_of_ne_of_ne hk1 hk2]

lemma swapYoungWord_braid {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : j.val.val=i.val.val+1) (w : YoungWord lam) :
    swapYoungWord i (swapYoungWord j (swapYoungWord i w))=
      swapYoungWord j (swapYoungWord i (swapYoungWord j w)) := by
  funext k
  simp only [swapYoungWord,Function.comp_apply,adjacentPerm_braid i j h]

lemma wordDifference_adjacent_cross {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : j.val.val=i.val.val+1) (w : YoungWord lam) :
    wordContentDifference j (swapYoungWord i w)=wordContentDifference i w+wordContentDifference j w ∧
    wordContentDifference i (swapYoungWord j w)=wordContentDifference i w+wordContentDifference j w := by
  have hn := adjacent_triple_ne i j h
  have he := nextPosition_eq_adjacent i j h
  simp only [wordContentDifference,swapYoungWord,Function.comp_apply,adjacentPerm,he,
    Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hn.2.1.symm hn.2.2.symm,
    Equiv.swap_apply_of_ne_of_ne hn.1 hn.2.1]
  constructor <;> ring

lemma wordContentDifference_swap_self {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam) :
    wordContentDifference i (swapYoungWord i w)=-wordContentDifference i w := by
  simp only [wordContentDifference,swapYoungWord,Function.comp_apply,adjacentPerm,
    Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

lemma wordDifference_adjacent_double {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : j.val.val=i.val.val+1) (w : YoungWord lam) :
    wordContentDifference i (swapYoungWord j (swapYoungWord i w))=wordContentDifference j w ∧
    wordContentDifference j (swapYoungWord i (swapYoungWord j w))=wordContentDifference i w := by
  constructor
  · rw [(wordDifference_adjacent_cross i j h _).2,wordContentDifference_swap_self,
      (wordDifference_adjacent_cross i j h w).1]
    ring
  · rw [(wordDifference_adjacent_cross i j h _).1,wordContentDifference_swap_self,
      (wordDifference_adjacent_cross i j h w).2]
    ring

lemma wordSine_sq {lam : YoungDiagram} (i : Adjacent lam.cells.card) (w : YoungWord lam)
    (h : wordContentDifference i w≠0) : wordSine i w^2=1-wordCosine i w^2 := by
  have hint := Int.one_le_abs h
  have hr : (1:ℝ)≤|(wordContentDifference i w:ℝ)| := by exact_mod_cast hint
  have hc : |wordCosine i w|≤1 := by
    simpa only [wordCosine,abs_inv] using inv_le_one_of_one_le₀ hr
  have hs : wordCosine i w^2≤1 := by
    have h0 := (abs_le.mp hc).1
    have h1 := (abs_le.mp hc).2
    nlinarith
  exact Real.sq_sqrt (sub_nonneg.mpr hs)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungWordBraidCoordinates
-- END Solutions.YoungWordBraidCoordinates

-- BEGIN Solutions.YoungOrthogonalBraid
section p2mFlat_Solutions_YoungOrthogonalBraid

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma sigma_braid_formal {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (hij : j.val.val=i.val.val+1) (w : YoungWord lam)
    (hi : wordContentDifference i w≠0) (hj : wordContentDifference j w≠0)
    (ht : wordContentDifference i w+wordContentDifference j w≠0) :
    sigma lam i.val.val (sigma lam j.val.val (sigma lam i.val.val (formalYoungVector w)))=
      sigma lam j.val.val (sigma lam i.val.val (sigma lam j.val.val (formalYoungVector w))) := by
  let c := wordCosine j (swapYoungWord i w)
  let z := wordSine j (swapYoungWord i w)
  have hd := wordDifference_adjacent_cross i j hij w
  have hdd := wordDifference_adjacent_double i j hij w
  have hc0 : wordCosine i (swapYoungWord j w)=c := by
    dsimp only [wordCosine,c]
    rw [hd.1,hd.2]
  have hz0 : wordSine i (swapYoungWord j w)=z := by
    dsimp only [wordSine,z]
    rw [hc0]
  have hc1 : wordCosine i (swapYoungWord j (swapYoungWord i w))=wordCosine j w := by
    simp only [wordCosine,hdd.1]
  have hz1 : wordSine i (swapYoungWord j (swapYoungWord i w))=wordSine j w := by
    simp only [wordSine,hc1]
  have hc2 : wordCosine j (swapYoungWord i (swapYoungWord j w))=wordCosine i w := by
    simp only [wordCosine,hdd.2]
  have hz2 : wordSine j (swapYoungWord i (swapYoungWord j w))=wordSine i w := by
    simp only [wordSine,hc2]
  apply weighted_braid (sigma lam i.val.val) (sigma lam j.val.val)
    (formalYoungVector w) (formalYoungVector (swapYoungWord i w))
    (formalYoungVector (swapYoungWord j w))
    (formalYoungVector (swapYoungWord i (swapYoungWord j w)))
    (formalYoungVector (swapYoungWord j (swapYoungWord i w)))
    (formalYoungVector (swapYoungWord i (swapYoungWord j (swapYoungWord i w))))
    (wordCosine i w:ℂ) (wordCosine j w:ℂ) (c:ℂ)
    (wordSine i w:ℂ) (wordSine j w:ℂ) (z:ℂ)
  · exact sigma_formalYoungVector i w
  · exact sigma_formalYoungVector j w
  · simpa only [wordCosine_swap,wordSine_swap,swapYoungWord_involutive i w,swapYoungWord_involutive j w,Complex.ofReal_neg] using
      sigma_formalYoungVector i (swapYoungWord i w)
  · exact sigma_formalYoungVector j (swapYoungWord i w)
  · simpa only [hc0,hz0] using sigma_formalYoungVector i (swapYoungWord j w)
  · simpa only [wordCosine_swap,wordSine_swap,swapYoungWord_involutive i w,swapYoungWord_involutive j w,Complex.ofReal_neg] using
      sigma_formalYoungVector j (swapYoungWord j w)
  · simpa only [hc1,hz1] using sigma_formalYoungVector i (swapYoungWord j (swapYoungWord i w))
  · simpa only [hc2,hz2,swapYoungWord_braid i j hij w] using
      sigma_formalYoungVector j (swapYoungWord i (swapYoungWord j w))
  · exact_mod_cast wordSine_sq i w hi
  · exact_mod_cast wordSine_sq j w hj
  · have hr : (wordContentDifference i w:ℝ)≠0 := by exact_mod_cast hi
    have hs : (wordContentDifference j w:ℝ)≠0 := by exact_mod_cast hj
    have hsum : (wordContentDifference i w:ℝ)+(wordContentDifference j w:ℝ)≠0 := by exact_mod_cast ht
    have he := inverse_difference_identity (wordContentDifference i w:ℝ) (wordContentDifference j w:ℝ)
      hr hs hsum
    have hre : wordCosine i w*wordCosine j w=(wordCosine i w+wordCosine j w)*c := by
      dsimp only [wordCosine,c]
      rw [hd.1,Int.cast_add]
      exact he
    exact_mod_cast hre

lemma sigma_braid_single {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (hij : j.val.val=i.val.val+1) (T : SYT lam) :
    sigma lam i.val.val (sigma lam j.val.val (sigma lam i.val.val (vT T)))=
      sigma lam j.val.val (sigma lam i.val.val (sigma lam j.val.val (vT T))) := by
  have hi : wordContentDifference i T.val.val≠0 := tableauContentDifference_ne_zero i T
  have hj : wordContentDifference j T.val.val≠0 := tableauContentDifference_ne_zero j T
  have ht : wordContentDifference i T.val.val+wordContentDifference j T.val.val≠0 := by
    have he := nextPosition_eq_adjacent i j hij
    have hn := tableau_two_step_content_ne T.val i.val (nextPosition j) (by dsimp [nextPosition];omega)
    dsimp only [wordContentDifference]
    rw [he]
    intro h
    apply hn
    omega
  simpa only [formalYoungVector_standard] using sigma_braid_formal i j hij T.val.val hi hj ht

lemma sigma_braid {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (hij : j.val.val=i.val.val+1) :
    sigma lam i.val.val* sigma lam j.val.val* sigma lam i.val.val=
      sigma lam j.val.val* sigma lam i.val.val* sigma lam j.val.val := by
  apply Finsupp.lhom_ext'
  intro T
  apply LinearMap.ext
  intro z
  have h := sigma_braid_single i j hij T
  have he : Finsupp.single T z=z • vT T := by simp [vT]
  simpa only [LinearMap.comp_apply,Module.End.mul_apply,Finsupp.lsingle_apply,he,map_smul] using congrArg (fun x => z • x) h

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungOrthogonalBraid
-- END Solutions.YoungOrthogonalBraid

-- BEGIN Solutions.YoungTableauFar
section p2mFlat_Solutions_YoungTableauFar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma adjacentPerm_far_fixed {n : ℕ} (i j : Adjacent n)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) :
    adjacentPerm j i.val=i.val ∧ adjacentPerm j (nextPosition i)=nextPosition i := by
  constructor
  · apply Equiv.swap_apply_of_ne_of_ne <;> intro he <;>
      have hv := congrArg Fin.val he <;> (try simp only [nextPosition] at hv) <;> omega
  · apply Equiv.swap_apply_of_ne_of_ne <;> intro he <;>
      have hv := congrArg Fin.val he <;> (try simp only [nextPosition] at hv) <;> omega

lemma adjacentPerm_far_commute {n : ℕ} (i j : Adjacent n)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) :
    ∀ k,adjacentPerm j (adjacentPerm i k)=adjacentPerm i (adjacentPerm j k) := by
  have hi := adjacentPerm_far_fixed i j h
  have hj := adjacentPerm_far_fixed j i h.symm
  intro k
  by_cases hk0 : k=i.val
  · subst k
    simp only [adjacentPerm,Equiv.swap_apply_left] at hi ⊢
    rw [hi.2,hi.1,Equiv.swap_apply_left]
  · by_cases hk1 : k=nextPosition i
    · subst k
      simp only [adjacentPerm,Equiv.swap_apply_right] at hi ⊢
      rw [hi.1,hi.2,Equiv.swap_apply_right]
    · by_cases hk2 : k=j.val
      · subst k
        simp only [adjacentPerm,Equiv.swap_apply_left] at hj ⊢
        rw [hj.1,hj.2,Equiv.swap_apply_left]
      · by_cases hk3 : k=nextPosition j
        · subst k
          simp only [adjacentPerm,Equiv.swap_apply_right] at hj ⊢
          rw [hj.2,hj.1,Equiv.swap_apply_right]
        · simp only [adjacentPerm,Equiv.swap_apply_of_ne_of_ne hk0 hk1,
            Equiv.swap_apply_of_ne_of_ne hk2 hk3]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauFar
-- END Solutions.YoungTableauFar

-- BEGIN Solutions.YoungOrthogonalRelations
section p2mFlat_Solutions_YoungOrthogonalRelations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma sigma_involution_single {lam : YoungDiagram} (i : Adjacent lam.cells.card) (T : SYT lam) :
    sigma lam i.val.val (sigma lam i.val.val (vT T))=vT T := by
  have hs : (wordCosine i T.val.val:ℂ)^2+(wordSine i T.val.val:ℂ)^2=1 := by
    exact_mod_cast tableauCosine_sine_norm i T
  have he := sigma_formalYoungVector i T.val.val
  have h : sigma lam i.val.val (sigma lam i.val.val (formalYoungVector T.val.val))=
      ((wordCosine i T.val.val:ℂ)^2+(wordSine i T.val.val:ℂ)^2) • formalYoungVector T.val.val := by
    simp only [sigma_formalYoungVector,map_add,map_smul,wordCosine_swap,wordSine_swap,
      swapYoungWord_involutive i T.val.val,Complex.ofReal_neg]
    module
  rw [hs,one_smul,formalYoungVector_standard] at h
  exact h

lemma sigma_involution {lam : YoungDiagram} (i : Adjacent lam.cells.card) :
    sigma lam i.val.val*sigma lam i.val.val=1 := by
  apply Finsupp.lhom_ext'
  intro T
  apply LinearMap.ext
  intro z
  have h := sigma_involution_single i T
  have he : Finsupp.single T z=z • vT T := by simp [vT]
  simpa only [LinearMap.comp_apply,Finsupp.lsingle_apply,Module.End.mul_apply,Module.End.one_apply,he,map_smul] using
    congrArg (fun x => z • x) h

lemma wordCosine_far {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) (w : YoungWord lam) :
    wordCosine i (swapYoungWord j w)=wordCosine i w := by
  simp only [wordCosine,wordContentDifference,swapYoungWord,Function.comp_apply,
    (adjacentPerm_far_fixed i j h).1,(adjacentPerm_far_fixed i j h).2]

lemma wordSine_far {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) (w : YoungWord lam) :
    wordSine i (swapYoungWord j w)=wordSine i w := by simp only [wordSine,wordCosine_far i j h w]

lemma swapYoungWord_far {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) (w : YoungWord lam) :
    swapYoungWord i (swapYoungWord j w)=swapYoungWord j (swapYoungWord i w) := by
  funext k
  simp only [swapYoungWord,Function.comp_apply,adjacentPerm_far_commute i j h]

lemma sigma_far_formal {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) (w : YoungWord lam) :
    sigma lam i.val.val (sigma lam j.val.val (formalYoungVector w))=
      sigma lam j.val.val (sigma lam i.val.val (formalYoungVector w)) := by
  simp only [sigma_formalYoungVector,map_add,map_smul,wordCosine_far i j h,
    wordCosine_far j i h.symm,wordSine_far i j h,wordSine_far j i h.symm,
    swapYoungWord_far i j h w]
  module

lemma sigma_far {lam : YoungDiagram} (i j : Adjacent lam.cells.card)
    (h : i.val.val+1 < j.val.val ∨ j.val.val+1 < i.val.val) :
    sigma lam i.val.val*sigma lam j.val.val=sigma lam j.val.val*sigma lam i.val.val := by
  apply Finsupp.lhom_ext'
  intro T
  apply LinearMap.ext
  intro z
  have he : Finsupp.single T z=z • vT T := by simp [vT]
  have hr : sigma lam i.val.val (sigma lam j.val.val (vT T))=
      sigma lam j.val.val (sigma lam i.val.val (vT T)) := by
    simpa only [formalYoungVector_standard] using sigma_far_formal i j h T.val.val
  simpa only [LinearMap.comp_apply,Finsupp.lsingle_apply,Module.End.mul_apply,he,map_smul] using congrArg (fun x => z • x) hr

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungOrthogonalRelations
-- END Solutions.YoungOrthogonalRelations

-- BEGIN Solutions.FiniteCoxeterA
section p2mFlat_Solutions_FiniteCoxeterA

/- Coset-count argument adapted from accepted submission
4e23e7ec-ef3e-42c0-a668-3cbfba1354b7, CannonFloydParry.exists_mulEquiv_SigmaPres_SigmaPerm.
Only the first N generators need satisfy relations. -/
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.CoxeterA
variable {G : Type*} [Group G]

structure PartialCoxeter (N : ℕ) (t : ℕ → G) : Prop where
  sq : ∀ i,i < N → t i*t i=1
  cube : ∀ i,i+1 < N → (t i*t (i+1))^3=1
  comm : ∀ i j,i < N → j < N → i+2 ≤ j → t i*t j=t j*t i

/-  `⟨t₀, …, t_{n-1}⟩`. -/
def Sub (t : ℕ → G) (n : ℕ) : Subgroup G := Subgroup.closure (t '' Set.Iio n)

/-  `W t j s = t_{j+s-1} ⋯ t_{j+1} t_j`. -/
def W (t : ℕ → G) (j : ℕ) : ℕ → G
  | 0 => 1
  | s + 1 => t (j + s) * W t j s

variable {t : ℕ → G}

lemma W_succ (j s : ℕ) : W t j (s + 1) = t (j + s) * W t j s := rfl

lemma W_split (j a b : ℕ) : W t j (a + b) = W t (j + b) a * W t j b := by
  induction a with
  | zero => simp [W]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, W_succ, ih, W_succ,
      show j + b + a = j + (a + b) by omega, mul_assoc]

lemma W_bottom (j s : ℕ) : W t j (s + 1) = W t (j + 1) s * t j := by
  rw [W_split j s 1]; simp [W]

lemma Sub_mono {a b : ℕ} (h : a ≤ b) : Sub t a ≤ Sub t b :=
  Subgroup.closure_mono (Set.image_mono (Set.Iio_subset_Iio h))

lemma t_mem {i n : ℕ} (h : i < n) : t i ∈ Sub t n := Subgroup.subset_closure ⟨i, h, rfl⟩

lemma W_mem (j n : ℕ) : ∀ s, j + s ≤ n → W t j s ∈ Sub t n := by
  intro s
  induction s with
  | zero => intro; exact one_mem _
  | succ s ih => intro h; rw [W_succ]; exact mul_mem (t_mem (by omega)) (ih (by omega))

namespace PartialCoxeter

variable {N : ℕ} (h : PartialCoxeter N t)
include h

lemma inv (i : ℕ) (hi : i < N) : (t i)⁻¹ = t i := inv_eq_of_mul_eq_one_right (h.sq i hi)

lemma commute (x y : ℕ) (hx : x < N) (hy : y < N) (hxy : x + 2 ≤ y ∨ y + 2 ≤ x) : Commute (t x) (t y) := by
  rcases hxy with hxy | hxy
  · exact h.comm x y hx hy hxy
  · exact (h.comm y x hy hx hxy).symm

lemma braid (i : ℕ) (hi : i+1 < N) : t (i + 1) * t i * t (i + 1) = t i * t (i + 1) * t i := by
  have e : t (i + 1) * t i * t (i + 1) =
      (t i * t (i + 1) * t i)⁻¹ * (t i * t (i + 1)) ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul]; group
  rw [e, h.cube i hi, mul_one]
  simp only [mul_inv_rev, h.inv i (by omega), h.inv (i+1) hi]
  group

lemma W_comm (x j : ℕ) (hx : x < N) : ∀ s, j+s ≤ N → (∀ y, j ≤ y → y < j + s → x + 2 ≤ y ∨ y + 2 ≤ x) →
    Commute (t x) (W t j s) := by
  intro s
  induction s with
  | zero => intro _ _; exact Commute.one_right _
  | succ s ih =>
    intro hjs hy
    rw [W_succ]
    exact (h.commute x (j + s) hx (by omega) (hy _ (by omega) (by omega))).mul_right
      (ih (by omega) fun y h1 h2 => hy y h1 (by omega))

lemma step (k j i : ℕ) (hk : k+1 ≤ N) (hj : j ≤ k + 1) (hi : i < k + 1) :
    ∃ j', j' ≤ k + 1 ∧ ∃ h' ∈ Sub t k, W t j (k + 1 - j) * t i = h' * W t j' (k + 1 - j') := by
  rcases (show i + 2 ≤ j ∨ i + 1 = j ∨ i = j ∨ j < i by omega) with hc | hc | hc | hc
  · refine ⟨j, hj, t i, t_mem (by omega), ?_⟩
    exact (h.W_comm i j (by omega) _ (by omega) (fun y h1 _ => Or.inl (by omega))).eq.symm
  · subst hc
    refine ⟨i, by omega, 1, one_mem _, ?_⟩
    rw [one_mul, show k + 1 - i = (k + 1 - (i + 1)) + 1 by omega, W_bottom]
  · subst hc
    refine ⟨i + 1, by omega, 1, one_mem _, ?_⟩
    rw [one_mul, show k + 1 - i = (k + 1 - (i + 1)) + 1 by omega, W_bottom, mul_assoc, h.sq i (by omega),
      mul_one]
  · obtain ⟨a, b, ha, hb⟩ : ∃ a b, a = k - i ∧ b = i - 1 - j := ⟨_, _, rfl, rfl⟩
    obtain ⟨c, rfl⟩ : ∃ c, i = c + 1 := ⟨i - 1, by omega⟩
    have ht : k + 1 - j = (a + 2) + b := by omega
    have hcb : j + b = c := by omega
    refine ⟨j, hj, t c, t_mem (by omega), ?_⟩
    have e1 : W t j (k + 1 - j) = W t (c + 2) a * (t (c + 1) * t c) * W t j b := by
      rw [ht, W_split j (a + 2) b, hcb, W_split c a 2]
      simp [W]
    have cb : Commute (t (c + 1)) (W t j b) :=
      h.W_comm (c + 1) j (by omega) b (by omega) (fun y h1 h2 => Or.inr (by omega))
    have ca : Commute (t c) (W t (c + 2) a) :=
      h.W_comm c (c + 2) (by omega) a (by omega) (fun y h1 h2 => Or.inl (by omega))
    rw [e1]
    calc W t (c + 2) a * (t (c + 1) * t c) * W t j b * t (c + 1)
        = W t (c + 2) a * (t (c + 1) * t c) * (W t j b * t (c + 1)) := by group
      _ = W t (c + 2) a * (t (c + 1) * t c * t (c + 1)) * W t j b := by rw [← cb.eq]; group
      _ = W t (c + 2) a * (t c * t (c + 1) * t c) * W t j b := by rw [h.braid c (by omega)]
      _ = (W t (c + 2) a * t c) * (t (c + 1) * t c) * W t j b := by group
      _ = _ := by rw [← ca.eq]; group

lemma cover (k : ℕ) (hk : k+1 ≤ N) {g : G} (hg : g ∈ Sub t (k + 1)) :
    ∃ j, j ≤ k + 1 ∧ ∃ x ∈ Sub t k, g = x * W t j (k + 1 - j) := by
  unfold Sub at hg
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨k + 1, le_rfl, 1, one_mem _, by simp [W]⟩
  | mul_right x hx y hy ih =>
    obtain ⟨i, hi, rfl⟩ := hy
    obtain ⟨j, hj, z, hz, rfl⟩ := ih
    obtain ⟨j', hj', z', hz', e⟩ := h.step k j i hk hj hi
    exact ⟨j', hj', z * z', mul_mem hz hz', by rw [mul_assoc, e, mul_assoc]⟩
  | mul_inv_cancel x hx y hy ih =>
    obtain ⟨i, hi, rfl⟩ := hy
    obtain ⟨j, hj, z, hz, rfl⟩ := ih
    obtain ⟨j', hj', z', hz', e⟩ := h.step k j i hk hj hi
    exact ⟨j', hj', z * z', mul_mem hz hz', by rw [h.inv i (lt_of_lt_of_le hi hk), mul_assoc, e, mul_assoc]⟩

/-  `⟨t₀, …, t_{n-1}⟩` is finite, with at most `(n + 1)!` elements. -/
lemma finite_card (n : ℕ) (hn : n ≤ N) : Finite (Sub t n) ∧ Nat.card (Sub t n) ≤ (n + 1).factorial := by
  induction n with
  | zero =>
    have : Sub t 0 = ⊥ := by
      unfold Sub
      rw [show t '' Set.Iio 0 = ∅ by ext; simp, Subgroup.closure_empty]
    rw [this]
    exact ⟨inferInstance, by simp⟩
  | succ k ih =>
    obtain ⟨hfin, hcard⟩ := ih (by omega)
    let f : Sub t k × Fin (k + 2) → Sub t (k + 1) := fun p =>
      ⟨p.1 * W t p.2 (k + 1 - p.2), mul_mem (Sub_mono (by omega) p.1.2) (W_mem _ _ _ (by omega))⟩
    have hf : Function.Surjective f := by
      rintro ⟨g, hg⟩
      obtain ⟨j, hj, x, hx, rfl⟩ := h.cover k hn hg
      exact ⟨(⟨x, hx⟩, ⟨j, by omega⟩), rfl⟩
    refine ⟨Finite.of_surjective f hf, ?_⟩
    calc Nat.card (Sub t (k + 1)) ≤ Nat.card (Sub t k × Fin (k + 2)) :=
          Nat.card_le_card_of_surjective f hf
      _ = Nat.card (Sub t k) * (k + 2) := by rw [Nat.card_prod, Nat.card_fin]
      _ ≤ (k + 1).factorial * (k + 2) := Nat.mul_le_mul_right _ hcard
      _ = (k + 1 + 1).factorial := by rw [Nat.factorial_succ (k + 1)]; ring

end PartialCoxeter
end RandomDimReduction.Channel.CoxeterA
end
end p2mFlat_Solutions_FiniteCoxeterA
-- END Solutions.FiniteCoxeterA

-- BEGIN Solutions.SymmetricCoxeterPresentation
section p2mFlat_Solutions_SymmetricCoxeterPresentation

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.CoxeterA
open Equiv
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev typeASystem (n : ℕ) := (CoxeterMatrix.A n).toCoxeterSystem

def simpleSequence (n : ℕ) (i : ℕ) : (CoxeterMatrix.A n).Group :=
  if h : i < n then (typeASystem n).simple ⟨i,h⟩ else 1

lemma simpleSequence_relations (n : ℕ) : PartialCoxeter n (simpleSequence n) := by
  constructor
  · intro i hi
    simp only [simpleSequence,dif_pos hi]
    exact (typeASystem n).simple_mul_simple_self _
  · intro i hi
    have hi' : i < n := by omega
    have hne : (⟨i,hi'⟩:Fin n)≠⟨i+1,hi⟩ := by intro he;have := congrArg Fin.val he;dsimp at this;omega
    have hm : CoxeterMatrix.A n ⟨i,hi'⟩ ⟨i+1,hi⟩=3 := by simp [CoxeterMatrix.A,hne]
    simpa only [simpleSequence,dif_pos hi',dif_pos hi,hm] using
      (typeASystem n).simple_mul_simple_pow (⟨i,hi'⟩:Fin n) ⟨i+1,hi⟩
  · intro i j hi hj hij
    have hne : (⟨i,hi⟩:Fin n)≠⟨j,hj⟩ := by intro he;have := congrArg Fin.val he;dsimp at this;omega
    have hm : CoxeterMatrix.A n ⟨i,hi⟩ ⟨j,hj⟩=2 := by
      simp [CoxeterMatrix.A,hne,show ¬j+1=i by omega,show ¬i+1=j by omega]
    let a := (typeASystem n).simple (⟨i,hi⟩:Fin n)
    let b := (typeASystem n).simple (⟨j,hj⟩:Fin n)
    have hab : (a*b)^2=1 := by
      simpa only [hm] using (typeASystem n).simple_mul_simple_pow (⟨i,hi⟩:Fin n) ⟨j,hj⟩
    have ha : a⁻¹=a := (typeASystem n).inv_simple _
    have hb : b⁻¹=b := (typeASystem n).inv_simple _
    simp only [simpleSequence,dif_pos hi,dif_pos hj]
    change a*b=b*a
    calc
      _ = (a*b)⁻¹ := (inv_eq_of_mul_eq_one_right (by rw [← sq];exact hab)).symm
      _ = _ := by rw [mul_inv_rev,ha,hb]

lemma simpleSequence_sub_top (n : ℕ) : Sub (simpleSequence n) n=⊤ := by
  have he : simpleSequence n '' Set.Iio n=Set.range (typeASystem n).simple := by
    ext g
    constructor
    · rintro ⟨i,hi,rfl⟩
      change i < n at hi
      exact ⟨⟨i,hi⟩,by rw [simpleSequence,dif_pos hi]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.isLt,by rw [simpleSequence,dif_pos i.isLt]⟩
  unfold Sub
  rw [he,(typeASystem n).subgroup_closure_range_simple]

lemma typeA_finite_card (n : ℕ) : Finite (CoxeterMatrix.A n).Group ∧
    Nat.card (CoxeterMatrix.A n).Group ≤ (n+1).factorial := by
  obtain ⟨hfin,hcard⟩ := (simpleSequence_relations n).finite_card n le_rfl
  rw [simpleSequence_sub_top] at hfin hcard
  haveI := hfin
  have he : (⊤ : Subgroup (CoxeterMatrix.A n).Group) ≃ (CoxeterMatrix.A n).Group :=
    Subgroup.topEquiv.toEquiv
  refine ⟨Finite.of_equiv _ he,?_⟩
  simpa only [Nat.card_congr he] using hcard

lemma swap_adjacent_cube {α : Type} [DecidableEq α] (a b c : α) (hab : a≠b) (hbc : b≠c) (hac : a≠c) :
    (swap a b*swap b c)^3=1 := by
  have he : (swap a b*swap b c)^3=(swap a b*swap b c*swap a b)*(swap b c*swap a b*swap b c) := by
    simp only [pow_succ,pow_zero,one_mul]
    group
  have hL : swap a b*swap b c*swap a b=swap a c := by
    rw [swap_comm a b,swap_comm b c,swap_mul_swap_mul_swap (x:=c) (y:=b) (z:=a) hbc.symm hac.symm]
  have hR : swap b c*swap a b*swap b c=swap a c := by
    rw [swap_mul_swap_mul_swap (x:=a) (y:=b) (z:=c) hab hac,swap_comm]
  rw [he,hL,hR,swap_mul_self]

lemma finSwap_cube (n : ℕ) (i j : Fin n) (hij : i.val+1=j.val) :
    (swap i.castSucc i.succ*swap j.castSucc j.succ)^3=1 := by
  have he : j.castSucc=i.succ := Fin.ext hij.symm
  rw [he]
  apply swap_adjacent_cube
  · intro h;have := congrArg Fin.val h;simp only [Fin.val_castSucc,Fin.val_succ] at this;omega
  · intro h;have := congrArg Fin.val h;simp only [Fin.val_succ] at this;omega
  · intro h;have := congrArg Fin.val h;simp only [Fin.val_castSucc,Fin.val_succ] at this;omega

lemma finSwap_far (n : ℕ) (i j : Fin n) (hij : i.val+2 ≤ j.val ∨ j.val+2 ≤ i.val) :
    Commute (swap i.castSucc i.succ) (swap j.castSucc j.succ) := by
  have hd : Perm.Disjoint (swap i.castSucc i.succ) (swap j.castSucc j.succ) := by
    intro x
    by_cases hx : x=i.castSucc ∨ x=i.succ
    · right
      apply swap_apply_of_ne_of_ne
      · intro he
        rcases hx with hx|hx <;> have hv := congrArg Fin.val (hx.symm.trans he) <;>
          simp only [Fin.val_castSucc,Fin.val_succ] at hv <;> omega
      · intro he
        rcases hx with hx|hx <;> have hv := congrArg Fin.val (hx.symm.trans he) <;>
          simp only [Fin.val_castSucc,Fin.val_succ] at hv <;> omega
    · left
      push_neg at hx
      exact swap_apply_of_ne_of_ne hx.1 hx.2
  exact hd.commute

lemma adjacentSwaps_liftable (n : ℕ) :
    (CoxeterMatrix.A n).IsLiftable (fun i : Fin n => swap i.castSucc i.succ) := by
  intro i j
  by_cases he : i=j
  · subst j
    simp [CoxeterMatrix.A,swap_mul_self]
  · by_cases ha : j.val+1=i.val ∨ i.val+1=j.val
    · have hm : CoxeterMatrix.A n i j=3 := by simp [CoxeterMatrix.A,he,ha]
      rw [hm]
      rcases ha with ha|ha
      · have h := finSwap_cube n j i ha
        simpa only [mul_inv_rev,Equiv.swap_inv,← inv_pow,inv_one] using congrArg Inv.inv h
      · exact finSwap_cube n i j ha
    · have hm : CoxeterMatrix.A n i j=2 := by simp [CoxeterMatrix.A,he,ha]
      rw [hm,sq]
      have hc := finSwap_far n i j (by have hne := Fin.val_ne_of_ne he;omega)
      rw [mul_assoc,← mul_assoc (swap j.castSucc j.succ),← hc.eq,mul_assoc,swap_mul_self,mul_one,swap_mul_self]

def typeAToPerm (n : ℕ) : (CoxeterMatrix.A n).Group →* Equiv.Perm (Fin (n+1)) :=
  (typeASystem n).lift ⟨_,adjacentSwaps_liftable n⟩

lemma typeAToPerm_simple (n : ℕ) (i : Fin n) :
    typeAToPerm n ((typeASystem n).simple i)=swap i.castSucc i.succ :=
  (typeASystem n).lift_apply_simple (adjacentSwaps_liftable n) i

lemma typeAToPerm_surjective (n : ℕ) : Function.Surjective (typeAToPerm n) := by
  have hle : Submonoid.closure (Set.range (fun i : Fin n => swap i.castSucc i.succ)) ≤
      (typeAToPerm n).range.toSubmonoid := by
    apply Submonoid.closure_le.mpr
    rintro g ⟨i,rfl⟩
    exact ⟨(typeASystem n).simple i,typeAToPerm_simple n i⟩
  rw [Perm.mclosure_swap_castSucc_succ] at hle
  intro g
  exact hle trivial

lemma typeAToPerm_bijective (n : ℕ) : Function.Bijective (typeAToPerm n) := by
  obtain ⟨hfin,hcard⟩ := typeA_finite_card n
  haveI := hfin
  have hs := typeAToPerm_surjective n
  have hcod : Nat.card (Equiv.Perm (Fin (n+1)))=(n+1).factorial := by rw [Nat.card_perm,Nat.card_fin]
  have heq : Nat.card (CoxeterMatrix.A n).Group=Nat.card (Equiv.Perm (Fin (n+1))) :=
    le_antisymm (hcard.trans_eq hcod.symm) (Nat.card_le_card_of_surjective _ hs)
  obtain ⟨e⟩ := Finite.card_eq.mp heq
  exact ⟨(Finite.injective_iff_surjective_of_equiv e).mpr hs,hs⟩

noncomputable def typeAPermEquiv (n : ℕ) : (CoxeterMatrix.A n).Group ≃* Equiv.Perm (Fin (n+1)) :=
  MulEquiv.ofBijective (typeAToPerm n) (typeAToPerm_bijective n)

def symmetricGroupLift {G : Type*} [Monoid G] (n : ℕ) (f : Fin n → G)
    (hf : (CoxeterMatrix.A n).IsLiftable f) : Equiv.Perm (Fin (n+1)) →* G :=
  ((typeASystem n).lift ⟨f,hf⟩).comp (typeAPermEquiv n).symm.toMonoidHom

lemma symmetricGroupLift_adjacent {G : Type*} [Monoid G] (n : ℕ) (f : Fin n → G)
    (hf : (CoxeterMatrix.A n).IsLiftable f) (i : Fin n) :
    symmetricGroupLift n f hf (swap i.castSucc i.succ)=f i := by
  have he : typeAPermEquiv n ((typeASystem n).simple i)=swap i.castSucc i.succ := typeAToPerm_simple n i
  change (typeASystem n).lift ⟨f,hf⟩ ((typeAPermEquiv n).symm (swap i.castSucc i.succ))=f i
  rw [← he,MulEquiv.symm_apply_apply]
  exact (typeASystem n).lift_apply_simple hf i

end RandomDimReduction.Channel.CoxeterA
end
end p2mFlat_Solutions_SymmetricCoxeterPresentation
-- END Solutions.SymmetricCoxeterPresentation

-- BEGIN Solutions.YoungOrthogonalRepresentation
section p2mFlat_Solutions_YoungOrthogonalRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma involutions_braid_cube {G : Type*} [Monoid G] (P Q : G)
    (hP : P*P=1) (hQ : Q*Q=1) (hbraid : P*Q*P=Q*P*Q) : (P*Q)^3=1 := by
  calc
    _ = (P*Q*P)*(Q*P*Q) := by simp only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc]
    _ = (Q*P*Q)*(Q*P*Q) := by rw [hbraid]
    _ = Q*P*(Q*Q)*P*Q := by simp only [mul_assoc]
    _ = 1 := by rw [hQ,mul_one,mul_assoc Q P P,hP,mul_one,hQ]

lemma involutions_commute_square {G : Type*} [Monoid G] (P Q : G)
    (hP : P*P=1) (hQ : Q*Q=1) (hc : P*Q=Q*P) : (P*Q)^2=1 := by
  calc
    _ = P*(Q*P)*Q := by simp only [pow_two,mul_assoc]
    _ = P*(P*Q)*Q := by rw [← hc]
    _ = (P*P)*(Q*Q) := by simp only [mul_assoc]
    _ = 1 := by rw [hP,hQ,one_mul]

def shapeAdjacent {lam : YoungDiagram} {n : ℕ} (hn : lam.cells.card=n+1) (i : Fin n) :
    Adjacent lam.cells.card := ⟨⟨i.val,by omega⟩,by change i.val+1 < lam.cells.card;omega⟩

lemma young_sigma_liftable {lam : YoungDiagram} {n : ℕ} (hn : lam.cells.card=n+1) :
    (CoxeterMatrix.A n).IsLiftable (fun i : Fin n => sigma lam i.val) := by
  intro i j
  by_cases he : i=j
  · subst j
    have hm : CoxeterMatrix.A n i i=1 := by simp [CoxeterMatrix.A]
    rw [hm,pow_one]
    exact sigma_involution (shapeAdjacent hn i)
  · by_cases ha : i.val+1=j.val ∨ j.val+1=i.val
    · have hm : CoxeterMatrix.A n i j=3 := by simp only [CoxeterMatrix.A,Matrix.of_apply,if_neg he];split_ifs <;> omega
      rw [hm]
      apply involutions_braid_cube _ _ (sigma_involution (shapeAdjacent hn i))
        (sigma_involution (shapeAdjacent hn j))
      rcases ha with hij|hji
      · exact sigma_braid (shapeAdjacent hn i) (shapeAdjacent hn j) hij.symm
      · exact (sigma_braid (shapeAdjacent hn j) (shapeAdjacent hn i) hji.symm).symm
    · have hm : CoxeterMatrix.A n i j=2 := by simp only [CoxeterMatrix.A,Matrix.of_apply,if_neg he];split_ifs <;> omega
      rw [hm]
      apply involutions_commute_square _ _ (sigma_involution (shapeAdjacent hn i))
        (sigma_involution (shapeAdjacent hn j))
      apply sigma_far (shapeAdjacent hn i) (shapeAdjacent hn j)
      have hne := Fin.val_ne_of_ne he
      dsimp only [shapeAdjacent]
      omega

def youngOrthogonalRepresentationPlus (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) :
    Equiv.Perm (Fin (n+1)) →* Module.End ℂ (V lam) :=
  CoxeterA.symmetricGroupLift n _ (young_sigma_liftable hn)

lemma youngOrthogonalRepresentationPlus_adjacent (lam : YoungDiagram) (n : ℕ)
    (hn : lam.cells.card=n+1) (i : Fin n) :
    youngOrthogonalRepresentationPlus lam n hn (Equiv.swap i.castSucc i.succ)=sigma lam i.val :=
  CoxeterA.symmetricGroupLift_adjacent n _ (young_sigma_liftable hn) i

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungOrthogonalRepresentation
-- END Solutions.YoungOrthogonalRepresentation

-- BEGIN Solutions.YoungYjmRecurrence
section p2mFlat_Solutions_YoungYjmRecurrence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def plusAdjacent {n : ℕ} (i : Fin n) : Adjacent (n+1) :=
  ⟨i.castSucc,by change i.val+1 < n+1;omega⟩

def youngGroupAlgebraPlus (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) :
    SymmetricAlgebra (n+1) →ₐ[ℂ] Module.End ℂ (V lam) :=
  MonoidAlgebra.lift ℂ (Module.End ℂ (V lam)) (Equiv.Perm (Fin (n+1)))
    (youngOrthogonalRepresentationPlus lam n hn)

lemma youngGroupAlgebraPlus_single (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (g : Equiv.Perm (Fin (n+1))) (z : ℂ) :
    youngGroupAlgebraPlus lam n hn (MonoidAlgebra.single g z)=z • youngOrthogonalRepresentationPlus lam n hn g := by
  simp [youngGroupAlgebraPlus,MonoidAlgebra.lift_single]

lemma youngGroupAlgebraPlus_adjacent (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (i : Fin n) : youngGroupAlgebraPlus lam n hn (adjacentElement (plusAdjacent i))=sigma lam i.val := by
  simp only [adjacentElement,swapAlgebraElement,youngGroupAlgebraPlus_single,one_smul]
  change youngOrthogonalRepresentationPlus lam n hn (Equiv.swap i.castSucc i.succ)=_
  exact youngOrthogonalRepresentationPlus_adjacent lam n hn i

def youngYjmPlus (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) (i : Fin (n+1)) :
    Module.End ℂ (V lam) := youngGroupAlgebraPlus lam n hn (yjm i)

lemma youngYjmPlus_succ (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) (i : Fin n) :
    youngYjmPlus lam n hn i.succ=
      sigma lam i.val*youngYjmPlus lam n hn i.castSucc*sigma lam i.val+sigma lam i.val := by
  have he := congrArg (youngGroupAlgebraPlus lam n hn) (local_yjm_relations (plusAdjacent i)).2
  simp only [map_add,map_mul,map_one,youngGroupAlgebraPlus_adjacent] at he
  change sigma lam i.val*youngYjmPlus lam n hn i.castSucc+1=
    youngYjmPlus lam n hn i.succ*sigma lam i.val at he
  have hi := sigma_involution (shapeAdjacent hn i)
  change sigma lam i.val*sigma lam i.val=1 at hi
  have h := congrArg (fun x => x*sigma lam i.val) he
  rw [add_mul,one_mul,mul_assoc (youngYjmPlus lam n hn i.succ),hi,mul_one] at h
  exact h.symm

lemma youngYjmPlus_zero (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) :
    youngYjmPlus lam n hn 0=0 := by
  have he : yjm (0 : Fin (n+1))=0 := by simp [yjm]
  change youngGroupAlgebraPlus lam n hn _=0
  rw [he,map_zero]

lemma tableau_first_box {n : ℕ} (T : YoungTableau n) (i : Fin n) (hi : i.val=0) : T.val i=(0,0) := by
  obtain ⟨j,hj,hv⟩ := tableau_cell_index T i (0,0) ⟨Nat.zero_le _,Nat.zero_le _⟩
  have he : j=i := Fin.ext (by have hj' : j.val ≤ i.val := hj;omega)
  simpa only [he] using hv

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungYjmRecurrence
-- END Solutions.YoungYjmRecurrence

-- BEGIN Solutions.WeightedSpectralStep
section p2mFlat_Solutions_WeightedSpectralStep

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma weighted_spectral_step {V : Type} [AddCommGroup V] [Module ℂ V]
    (P Q : V →ₗ[ℂ] V) (v0 v1 : V) (a x A B : ℂ)
    (hP0 : P v0=a • v0+x • v1) (hP1 : P v1=(-a) • v1+x • v0)
    (hQ0 : Q v0=A • v0) (hQ1 : Q v1=B • v1)
    (hx : x^2=1-a^2) (hc : a*(B-A)=1) : P (Q (P v0))+P v0=B • v0 := by
  have h0 : a^2*A+x^2*B+a=B := by
    rw [hx]
    linear_combination -a*hc
  have h1 : a*x*A-a*x*B+x=0 := by linear_combination -x*hc
  calc
    _ = (a^2*A+x^2*B+a) • v0+(a*x*A-a*x*B+x) • v1 := by
      simp only [hP0,hQ0,hQ1,hP1,map_add,map_smul]
      module
    _ = _ := by rw [h0,h1,zero_smul,add_zero]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_WeightedSpectralStep
-- END Solutions.WeightedSpectralStep

-- BEGIN Solutions.YoungYjmDiagonal
section p2mFlat_Solutions_YoungYjmDiagonal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngYjmPlus_formal (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (k : Fin (n+1)) (w : YoungWord lam) :
    youngYjmPlus lam n hn k (formalYoungVector w)=
      (boxContent (w (Fin.cast hn.symm k)):ℂ) • formalYoungVector w := by
  induction k using Fin.induction generalizing w with
  | zero =>
    rw [youngYjmPlus_zero]
    by_cases hw : IsStandardWord w
    · obtain ⟨T,rfl⟩ := hw
      have hb := tableau_first_box T.val (Fin.cast hn.symm 0) rfl
      simp only [hb,boxContent,Nat.cast_zero,sub_self,Int.cast_zero,zero_smul,LinearMap.zero_apply]
    · rw [formalYoungVector_not_standard w hw,map_zero,smul_zero]
  | succ i ih =>
    by_cases hw : IsStandardWord w
    · obtain ⟨T,rfl⟩ := hw
      let a := shapeAdjacent hn i
      have haidx : a.val.val=i.val := rfl
      have hidx : Fin.cast hn.symm i.castSucc=a.val := rfl
      have hnext : Fin.cast hn.symm i.succ=nextPosition a := rfl
      rw [youngYjmPlus_succ]
      simp only [LinearMap.add_apply,Module.End.mul_apply]
      have hQ0 := ih T.val.val
      have hQ1 : youngYjmPlus lam n hn i.castSucc (formalYoungVector (swapYoungWord a T.val.val))=
          (boxContent (T.val.val (nextPosition a)):ℂ) • formalYoungVector (swapYoungWord a T.val.val) := by
        simpa only [hidx,swapYoungWord,Function.comp_apply,adjacentPerm,Equiv.swap_apply_left] using
          ih (swapYoungWord a T.val.val)
      have hP1 : sigma lam i.val (formalYoungVector (swapYoungWord a T.val.val))=
          (-(wordCosine a T.val.val:ℂ)) • formalYoungVector (swapYoungWord a T.val.val)+
          (wordSine a T.val.val:ℂ) • formalYoungVector T.val.val := by
        simpa only [haidx,wordCosine_swap,wordSine_swap,swapYoungWord_involutive a T.val.val,Complex.ofReal_neg] using
          sigma_formalYoungVector a (swapYoungWord a T.val.val)
      have hdelta : wordContentDifference a T.val.val≠0 := tableauContentDifference_ne_zero a T
      have hx : (wordSine a T.val.val:ℂ)^2=1-(wordCosine a T.val.val:ℂ)^2 := by
        exact_mod_cast wordSine_sq a T.val.val hdelta
      have hc : (wordCosine a T.val.val:ℂ)*
          ((boxContent (T.val.val (nextPosition a)):ℂ)-(boxContent (T.val.val a.val):ℂ))=1 := by
        have hr : (wordContentDifference a T.val.val:ℝ)≠0 := by exact_mod_cast hdelta
        have he : wordCosine a T.val.val*
            ((boxContent (T.val.val (nextPosition a)):ℝ)-(boxContent (T.val.val a.val):ℝ))=1 := by
          change (wordContentDifference a T.val.val:ℝ)⁻¹*
            ((boxContent (T.val.val (nextPosition a)):ℝ)-(boxContent (T.val.val a.val):ℝ))=1
          rw [← Int.cast_sub]
          exact inv_mul_cancel₀ hr
        exact_mod_cast he
      rw [hnext]
      exact weighted_spectral_step (sigma lam i.val) (youngYjmPlus lam n hn i.castSucc)
        (formalYoungVector T.val.val) (formalYoungVector (swapYoungWord a T.val.val))
        (wordCosine a T.val.val:ℂ) (wordSine a T.val.val:ℂ)
        (boxContent (T.val.val a.val):ℂ) (boxContent (T.val.val (nextPosition a)):ℂ)
        (sigma_formalYoungVector a T.val.val) hP1 (by simpa only [hidx] using hQ0) hQ1 hx hc
    · rw [formalYoungVector_not_standard w hw,map_zero,smul_zero]

lemma youngYjmPlus_single (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (k : Fin (n+1)) (T : SYT lam) :
    youngYjmPlus lam n hn k (vT T)=(boxContent (T.val.val (Fin.cast hn.symm k)):ℂ) • vT T := by
  simpa only [formalYoungVector_standard] using youngYjmPlus_formal lam n hn k T.val.val

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungYjmDiagonal
-- END Solutions.YoungYjmDiagonal

-- BEGIN Solutions.YoungContentInjective
section p2mFlat_Solutions_YoungContentInjective

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tableau_box_eq_of_prefix_content {n : ℕ} (T U : YoungTableau n) (i : Fin n)
    (hprev : ∀ j : Fin n,j.val < i.val → T.val j=U.val j)
    (hc : boxContent (T.val i)=boxContent (U.val i)) : T.val i=U.val i := by
  have hcomp : T.val i≤U.val i ∨ U.val i≤T.val i := by
    rcases le_total (T.val i).1 (U.val i).1 with hr|hr
    · left
      exact ⟨hr,by dsimp [boxContent] at hc;omega⟩
    · right
      exact ⟨hr,by dsimp [boxContent] at hc;omega⟩
  have hforward (T U : YoungTableau n) (hprev : ∀ j : Fin n,j.val < i.val → T.val j=U.val j)
      (h : T.val i≤U.val i) : T.val i=U.val i := by
    obtain ⟨j,hj,hjv⟩ := U.property.2 (i.val+1) (by omega) h ⟨i,by omega,rfl⟩
    by_cases he : j=i
    · simpa only [he] using hjv.symm
    · have hjlt : j.val < i.val := by have hv := Fin.val_ne_of_ne he;omega
      have ht : T.val j=T.val i := (hprev j hjlt).trans hjv
      exact False.elim (he (T.property.1 ht))
  rcases hcomp with h|h
  · exact hforward T U hprev h
  · exact (hforward U T (fun j hj => (hprev j hj).symm) h).symm

lemma youngTableau_content_injective {n : ℕ} : Function.Injective (tableauContent (n := n)) := by
  intro T U h
  have hc (i : Fin n) : boxContent (T.val i)=boxContent (U.val i) := by
    have he := congrFun h i
    change (boxContent (T.val i):ℂ)=(boxContent (U.val i):ℂ) at he
    exact_mod_cast he
  have hall : ∀ m : ℕ,∀ i : Fin n,i.val=m → T.val i=U.val i := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i hi
      apply tableau_box_eq_of_prefix_content T U i _ (hc i)
      intro j hj
      exact ih j.val (by omega) j rfl
  apply Subtype.ext
  funext i
  exact hall i.val i rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungContentInjective
-- END Solutions.YoungContentInjective

-- BEGIN Solutions.YoungCommutantDiagonal
section p2mFlat_Solutions_YoungCommutantDiagonal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngYjmPlus_coord (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (k : Fin (n+1)) (x : V lam) (U : SYT lam) :
    (youngYjmPlus lam n hn k x) U=(boxContent (U.val.val (Fin.cast hn.symm k)):ℂ)*x U := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy,mul_add]
  | single T z =>
    have he : Finsupp.single T z=z • vT T := by simp [vT]
    rw [he,map_smul,youngYjmPlus_single]
    simp only [vT,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
    by_cases h : T=U
    · subst U;simp;ring
    · simp [h]

lemma youngEnd_commutes_algebra (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (f : Module.End ℂ (V lam))
    (hf : ∀ g x,f (youngOrthogonalRepresentationPlus lam n hn g x)=youngOrthogonalRepresentationPlus lam n hn g (f x))
    (a : SymmetricAlgebra (n+1)) (x : V lam) :
    f (youngGroupAlgebraPlus lam n hn a x)=youngGroupAlgebraPlus lam n hn a (f x) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change f (youngGroupAlgebraPlus lam n hn (MonoidAlgebra.single g 1) x)=
      youngGroupAlgebraPlus lam n hn (MonoidAlgebra.single g 1) (f x)
    rw [youngGroupAlgebraPlus_single,one_smul]
    exact hf g x
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | smul z a ha => simp only [map_smul,LinearMap.smul_apply,ha]

lemma youngEnd_commutes_yjm (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (f : Module.End ℂ (V lam))
    (hf : ∀ g x,f (youngOrthogonalRepresentationPlus lam n hn g x)=youngOrthogonalRepresentationPlus lam n hn g (f x))
    (k : Fin (n+1)) (x : V lam) :
    f (youngYjmPlus lam n hn k x)=youngYjmPlus lam n hn k (f x) :=
  youngEnd_commutes_algebra lam n hn f hf (yjm k) x

lemma youngEnd_basis_diagonal (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (f : Module.End ℂ (V lam))
    (hf : ∀ g x,f (youngOrthogonalRepresentationPlus lam n hn g x)=youngOrthogonalRepresentationPlus lam n hn g (f x))
    (T : SYT lam) : f (vT T)=(f (vT T) T) • vT T := by
  ext U
  by_cases h : U=T
  · subst U;simp [vT]
  · have hne : tableauContent U.val≠tableauContent T.val := by
      intro he
      exact h (Subtype.ext (youngTableau_content_injective he))
    obtain ⟨k,hk⟩ : ∃ k : Fin lam.cells.card,tableauContent U.val k≠tableauContent T.val k := by
      by_contra hh
      push_neg at hh
      exact hne (funext hh)
    let j : Fin (n+1) := Fin.cast hn k
    have he := congrArg (fun x : V lam => x U) (youngEnd_commutes_yjm lam n hn f hf j (vT T))
    rw [youngYjmPlus_single,map_smul,youngYjmPlus_coord] at he
    simp only [Finsupp.smul_apply,smul_eq_mul] at he
    have hj : Fin.cast hn.symm j=k := Fin.ext rfl
    rw [hj] at he
    have hz : f (vT T) U=0 := by
      apply (mul_eq_zero.mp (show ((boxContent (T.val.val k):ℂ)-(boxContent (U.val.val k):ℂ))*f (vT T) U=0 by
        linear_combination he)).resolve_left
      exact sub_ne_zero.mpr hk.symm
    simp only [Finsupp.smul_apply]
    rw [show vT T U=0 by simp [vT,Ne.symm h],smul_zero]
    exact hz

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCommutantDiagonal
-- END Solutions.YoungCommutantDiagonal

-- BEGIN Solutions.YoungTableauConnectivity
section p2mFlat_Solutions_YoungTableauConnectivity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tableauStep_shape {n : ℕ} {T U : YoungTableau n} (h : TableauStep T U) : tableauShape T=tableauShape U := by
  obtain ⟨i,hr,hc,he⟩ := h
  apply YoungDiagram.ext
  change Finset.univ.image T.val=Finset.univ.image U.val
  rw [he,← Finset.image_image]
  have hs : Finset.univ.image (adjacentPerm i)=Finset.univ :=
    Finset.image_univ_of_surjective (adjacentPerm i).surjective
  rw [hs]

lemma standardTableau_step_partner {lam : YoungDiagram} (T U : SYT lam)
    (h : TableauStep T.val U.val) : ∃ i : Adjacent lam.cells.card,
      tableauCanSwap T i ∧ U=tableauPartner i T := by
  obtain ⟨i,hr,hc,he⟩ := h
  refine ⟨i,⟨hr,hc⟩,?_⟩
  rw [tableauPartner_of_canSwap i T ⟨hr,hc⟩]
  apply standardWord_unique
  exact he

lemma tableau_coeff_constant {lam : YoungDiagram} (f : SYT lam → ℂ)
    (hstep : ∀ (T : SYT lam) (i : Adjacent lam.cells.card),tableauCanSwap T i → f (tableauPartner i T)=f T)
    (T U : SYT lam) : f T=f U := by
  have hpath := lemma_5_4 T.val U.val (T.property.trans U.property.symm)
  have hall : ∀ (V : YoungTableau lam.cells.card),Relation.ReflTransGen TableauStep T.val V →
      ∀ hV : tableauShape V=lam,f T=f ⟨V,hV⟩ := by
    intro V hp
    induction hp with
    | refl =>
      intro hV
      rfl
    | @tail V W hp hVW ih =>
      intro hW
      have hV : tableauShape V=lam := (tableauStep_shape hVW).trans hW
      exact (ih hV).trans (by
        obtain ⟨i,hi,he⟩ := standardTableau_step_partner (⟨V,hV⟩:SYT lam) ⟨W,hW⟩ hVW
        rw [he]
        exact (hstep _ i hi).symm)
  exact hall U.val hpath U.property

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauConnectivity
-- END Solutions.YoungTableauConnectivity

-- BEGIN Solutions.YoungCommutantScalar
section p2mFlat_Solutions_YoungCommutantScalar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tableauSine_pos {lam : YoungDiagram} (T : SYT lam) (i : Adjacent lam.cells.card)
    (h : tableauCanSwap T i) : 0 < tableauSine i T := by
  have hz := tableau_adjacent_other_content T.val i h.1 h.2
  have habs : (1:ℤ) < |tableauContentDifference i T| := by
    dsimp only [tableauContentDifference]
    rcases hz with hz|hz
    · exact lt_of_lt_of_le (by norm_num) (hz.trans (le_abs_self _))
    · have hle := neg_le_abs (boxContent (T.val.val (nextPosition i))-boxContent (T.val.val i.val))
      omega
  have hr : (1:ℝ) < |(tableauContentDifference i T:ℝ)| := by exact_mod_cast habs
  have hc : |tableauCosine i T| < 1 := by
    simpa only [tableauCosine,abs_inv] using inv_lt_one_of_one_lt₀ hr
  have h0 := (abs_lt.mp hc).1
  have h1 := (abs_lt.mp hc).2
  apply Real.sqrt_pos.mpr
  nlinarith

lemma youngEnd_diagonal_partner (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (f : Module.End ℂ (V lam))
    (hf : ∀ g x,f (youngOrthogonalRepresentationPlus lam n hn g x)=youngOrthogonalRepresentationPlus lam n hn g (f x))
    (T : SYT lam) (i : Adjacent lam.cells.card) (hcan : tableauCanSwap T i) :
    f (vT (tableauPartner i T)) (tableauPartner i T)=f (vT T) T := by
  let j : Fin n := ⟨i.val.val,by have hi := i.property;omega⟩
  have hj : j.val=i.val.val := rfl
  have he := hf (Equiv.swap j.castSucc j.succ) (vT T)
  rw [youngOrthogonalRepresentationPlus_adjacent,hj] at he
  rw [sigma_single_orthogonal,map_add,map_smul,map_smul,
    youngEnd_basis_diagonal lam n hn f hf T,
    youngEnd_basis_diagonal lam n hn f hf (tableauPartner i T)] at he
  rw [map_smul,sigma_single_orthogonal] at he
  have hne : tableauPartner i T≠T := by
    rw [tableauPartner_of_canSwap i T hcan]
    exact swapStandardTableau_ne T i hcan.1 hcan.2
  have he' := congrArg (fun x : V lam => x (tableauPartner i T)) he
  simp only [Finsupp.add_apply,Finsupp.smul_apply,vT,Finsupp.single_apply,
    if_neg hne.symm,if_true,smul_eq_mul,mul_zero,zero_add,mul_one] at he'
  have hb : (tableauSine i T:ℂ)≠0 := by exact_mod_cast (tableauSine_pos T i hcan).ne'
  apply (mul_left_cancel₀ hb)
  change (tableauSine i T:ℂ)*f (vT (tableauPartner i T)) (tableauPartner i T)=
    f (vT T) T*(tableauSine i T:ℂ) at he'
  exact he'.trans (mul_comm _ _)

lemma youngEnd_scalar (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1)
    (f : Module.End ℂ (V lam))
    (hf : ∀ g x,f (youngOrthogonalRepresentationPlus lam n hn g x)=youngOrthogonalRepresentationPlus lam n hn g (f x))
    (T0 : SYT lam) : ∃ c : ℂ,f=c • (1 : Module.End ℂ (V lam)) := by
  refine ⟨f (vT T0) T0,?_⟩
  apply Finsupp.lhom_ext'
  intro T
  apply LinearMap.ext
  intro z
  have hc : f (vT T) T=f (vT T0) T0 :=
    tableau_coeff_constant (fun U => f (vT U) U) (youngEnd_diagonal_partner lam n hn f hf) T T0
  have he : Finsupp.single T z=z • vT T := by simp [vT]
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,LinearMap.smul_apply,Module.End.one_apply,he,map_smul]
  rw [youngEnd_basis_diagonal lam n hn f hf T,hc]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCommutantScalar
-- END Solutions.YoungCommutantScalar

-- BEGIN Solutions.YoungTableauExistence
section p2mFlat_Solutions_YoungTableauExistence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def tableauLexCells (lam : YoungDiagram) : Finset (ℕ ×ₗ ℕ) := lam.cells.image toLex

lemma tableauLexCells_card (lam : YoungDiagram) : (tableauLexCells lam).card=lam.cells.card :=
  Finset.card_image_of_injective _ (fun _ _ h => h)

def tableauLexEnum (lam : YoungDiagram) : Fin lam.cells.card ≃o tableauLexCells lam :=
  (tableauLexCells lam).orderIsoOfFin (tableauLexCells_card lam)

def tableauRowWord (lam : YoungDiagram) : Fin lam.cells.card → ℕ×ℕ :=
  fun i => ofLex (tableauLexEnum lam i).val

lemma tableauRowWord_injective (lam : YoungDiagram) : Function.Injective (tableauRowWord lam) := by
  intro i j h
  apply (tableauLexEnum lam).injective
  exact Subtype.ext h

lemma tableauRowWord_mem (lam : YoungDiagram) (i : Fin lam.cells.card) : tableauRowWord lam i ∈ lam.cells := by
  have h := (tableauLexEnum lam i).property
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp h
  have he' : c=tableauRowWord lam i := congrArg ofLex he
  exact he' ▸ hc

lemma tableauRowWord_surjective (lam : YoungDiagram) (c : ℕ×ℕ) (hc : c ∈ lam.cells) :
    ∃ i : Fin lam.cells.card,tableauRowWord lam i=c := by
  let x : tableauLexCells lam := ⟨toLex c,Finset.mem_image.mpr ⟨c,hc,rfl⟩⟩
  refine ⟨(tableauLexEnum lam).symm x,?_⟩
  change ofLex ((tableauLexEnum lam) ((tableauLexEnum lam).symm x)).val=c
  rw [OrderIso.apply_symm_apply]
  rfl

lemma tableauRowWord_index_le (lam : YoungDiagram) (i j : Fin lam.cells.card)
    (h : tableauRowWord lam i≤tableauRowWord lam j) : i≤j := by
  apply (tableauLexEnum lam).le_iff_le.mp
  change toLex (tableauRowWord lam i)≤toLex (tableauRowWord lam j)
  apply Prod.Lex.toLex_le_toLex.mpr
  rcases lt_or_eq_of_le h.1 with hr|hr
  · exact Or.inl hr
  · exact Or.inr ⟨hr,h.2⟩

def rowYoungTableau (lam : YoungDiagram) : YoungTableau lam.cells.card :=
  ⟨tableauRowWord lam,tableauRowWord_injective lam,by
    intro m hm b a hab hb
    obtain ⟨i,hi,hib⟩ := hb
    have ha : a ∈ lam.cells := lam.isLowerSet hab (hib ▸ tableauRowWord_mem lam i)
    obtain ⟨j,hja⟩ := tableauRowWord_surjective lam a ha
    refine ⟨j,?_,hja⟩
    have hji : j ≤ i := tableauRowWord_index_le lam j i (by rw [hja,hib];exact hab)
    have hv : j.val ≤ i.val := hji
    exact lt_of_le_of_lt hv hi⟩

lemma rowYoungTableau_shape (lam : YoungDiagram) : tableauShape (rowYoungTableau lam)=lam := by
  apply YoungDiagram.ext
  ext c
  change c ∈ Finset.univ.image (tableauRowWord lam) ↔ c ∈ lam.cells
  constructor
  · rintro hc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    exact tableauRowWord_mem lam i
  · intro hc
    obtain ⟨i,hi⟩ := tableauRowWord_surjective lam c hc
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩

def rowStandardTableau (lam : YoungDiagram) : SYT lam := ⟨rowYoungTableau lam,rowYoungTableau_shape lam⟩

instance standardTableauNonempty (lam : YoungDiagram) : Nonempty (SYT lam) := ⟨rowStandardTableau lam⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauExistence
-- END Solutions.YoungTableauExistence

-- BEGIN Solutions.RepresentationScalarCriterion
section p2mFlat_Solutions_RepresentationScalarCriterion

set_option autoImplicit false
noncomputable section
open scoped MonoidAlgebra
namespace RandomDimReduction.Channel

lemma representation_irreducible_of_scalar_end {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [Nontrivial V] (rho : Representation ℂ G V)
    (hEnd : ∀ f : Representation.IntertwiningMap rho rho,
      ∃ c : ℂ,f.toLinearMap=c • (1 : Module.End ℂ V)) : rho.IsIrreducible := by
  haveI : NeZero (Nat.card G : ℂ) := ⟨by simp [Nat.card_eq_fintype_card]⟩
  haveI : Nontrivial rho.asModule := by change Nontrivial V;infer_instance
  haveI : Nontrivial (Submodule ℂ[G] rho.asModule) := by
    obtain ⟨x,hx⟩ := exists_ne (0 : rho.asModule)
    refine ⟨⟨⊥,⊤,?_⟩⟩
    intro h
    have hm : x ∈ (⊥ : Submodule ℂ[G] rho.asModule) := by rw [h];trivial
    exact hx hm
  apply (Representation.irreducible_iff_isSimpleModule_asModule rho).mpr
  apply (isSimpleModule_iff ℂ[G] rho.asModule).mpr
  refine {toNontrivial := inferInstance,eq_bot_or_eq_top := ?_}
  intro S
  obtain ⟨T,hST⟩ := exists_isCompl S
  let P := S.projection T hST
  let f := (Representation.IntertwiningMap.equivAlgEnd (ρ:=rho)).symm P
  obtain ⟨c,hc⟩ := hEnd f
  have hcP : P=c • (1 : Module.End ℂ[G] rho.asModule) := by
    apply LinearMap.ext
    intro x
    have he := congrArg (fun L : Module.End ℂ V => L x) hc
    exact he
  by_cases hcz : c=0
  · left
    have hp : P=0 := by simpa only [hcz,zero_smul] using hcP
    have hh := S.range_projection hST
    rw [show S.projection T hST=0 from hp,LinearMap.range_zero] at hh
    exact hh.symm
  · right
    rw [← S.range_projection hST]
    apply LinearMap.range_eq_top.mpr
    intro x
    refine ⟨c⁻¹ • x,?_⟩
    change P (c⁻¹ • x)=x
    rw [hcP]
    simp [smul_smul,hcz]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RepresentationScalarCriterion
-- END Solutions.RepresentationScalarCriterion

-- BEGIN Solutions.YoungIrreducible
section p2mFlat_Solutions_YoungIrreducible

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngOrthogonalRepresentationPlus_irreducible (lam : YoungDiagram) (n : ℕ)
    (hn : lam.cells.card=n+1) :
    Representation.IsIrreducible (youngOrthogonalRepresentationPlus lam n hn) := by
  apply representation_irreducible_of_scalar_end
  intro f
  apply youngEnd_scalar lam n hn f.toLinearMap _ (rowStandardTableau lam)
  intro g x
  exact congrArg (fun L : Module.End ℂ (V lam) => L x) (f.isIntertwining' g)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungIrreducible
-- END Solutions.YoungIrreducible

-- BEGIN Solutions.YoungMatrixRepresentation
section p2mFlat_Solutions_YoungMatrixRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngEndToMatrix (lam : YoungDiagram) : Module.End ℂ (V lam) ≃ₐ[ℂ] Op (SYT lam) :=
  ((Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam)).conjAlgEquiv ℂ).trans (Matrix.toLinAlgEquiv' (R:=ℂ) (n:=SYT lam)).symm

lemma youngEndToMatrix_sigma {lam : YoungDiagram} (i : Adjacent lam.cells.card) :
    youngEndToMatrix lam (sigma lam i.val.val)=youngOrthogonalMatrix i := by
  apply (Matrix.toLinAlgEquiv' (R:=ℂ) (n:=SYT lam)).injective
  simp only [youngEndToMatrix,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  funext U
  change ((Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam))
    (sigma lam i.val.val ((Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam)).symm x))) U=
    (youngOrthogonalMatrix i *ᵥ x) U
  have he : x=∑ T : SYT lam,x T • Pi.single T 1 := by
    ext T
    simp [Pi.single_apply,Finset.sum_apply,Pi.smul_apply]
  rw [he]
  simp only [map_sum,map_smul,Matrix.mulVec_sum,Matrix.mulVec_smul]
  apply congrArg (fun f : SYT lam → ℂ => f U)
  apply Finset.sum_congr rfl
  intro T hT
  simp only [Finsupp.linearEquivFunOnFinite_symm_single]
  change x T • (Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam)) (sigma lam i.val.val (vT T))=_
  rw [sigma_single_orthogonal]
  simp only [map_add,map_smul,vT,Finsupp.linearEquivFunOnFinite_single,youngOrthogonalMatrix_single]


def youngMatrixRepresentationPlus (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) :
    Equiv.Perm (Fin (n+1)) →* Op (SYT lam) :=
  (youngEndToMatrix lam).toMonoidHom.comp (youngOrthogonalRepresentationPlus lam n hn)

lemma youngMatrixRepresentationPlus_adjacent (lam : YoungDiagram) (n : ℕ)
    (hn : lam.cells.card=n+1) (i : Fin n) :
    youngMatrixRepresentationPlus lam n hn (Equiv.swap i.castSucc i.succ)=
      youngOrthogonalMatrix (shapeAdjacent hn i) := by
  change youngEndToMatrix lam (youngOrthogonalRepresentationPlus lam n hn _)=_
  rw [youngOrthogonalRepresentationPlus_adjacent]
  exact youngEndToMatrix_sigma (shapeAdjacent hn i)

lemma youngMatrixRepresentationPlus_unitary (lam : YoungDiagram) (n : ℕ)
    (hn : lam.cells.card=n+1) (g : Equiv.Perm (Fin (n+1))) :
    (youngMatrixRepresentationPlus lam n hn g)ᴴ*youngMatrixRepresentationPlus lam n hn g=1 := by
  let H : Submonoid (Equiv.Perm (Fin (n+1))) :=
    {carrier := {g | (youngMatrixRepresentationPlus lam n hn g)ᴴ*youngMatrixRepresentationPlus lam n hn g=1}
     one_mem' := by simp
     mul_mem' := by
      intro g h hg hh
      simp only [Set.mem_setOf_eq,map_mul,Matrix.conjTranspose_mul] at *
      rw [Matrix.mul_assoc,← Matrix.mul_assoc _ (youngMatrixRepresentationPlus lam n hn g) _,hg,
        Matrix.one_mul,hh]}
  have hle : Submonoid.closure (Set.range (fun i : Fin n => Equiv.swap i.castSucc i.succ))≤H := by
    apply Submonoid.closure_le.mpr
    rintro g ⟨i,rfl⟩
    change (youngMatrixRepresentationPlus lam n hn _)ᴴ*youngMatrixRepresentationPlus lam n hn _=1
    rw [youngMatrixRepresentationPlus_adjacent]
    exact youngOrthogonalMatrix_unitary _
  rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hle
  exact hle trivial

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungMatrixRepresentation
-- END Solutions.YoungMatrixRepresentation

-- BEGIN Solutions.YoungRepresentationAll
section p2mFlat_Solutions_YoungRepresentationAll

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngRepresentationAt (lam : YoungDiagram) :
    (n : ℕ) → lam.cells.card=n → Representation ℂ (Equiv.Perm (Fin n)) (V lam)
  | 0,_ => 1
  | n+1,hn => youngOrthogonalRepresentationPlus lam n hn

lemma youngRepresentationAt_adjacent (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n)
    (i : Adjacent n) : youngRepresentationAt lam n hn (adjacentPerm i)=sigma lam i.val.val := by
  cases n with
  | zero => exact Fin.elim0 i.val
  | succ n =>
    let j : Fin n := ⟨i.val.val,by have h := i.property;omega⟩
    change youngOrthogonalRepresentationPlus lam n hn (adjacentPerm i)=sigma lam i.val.val
    have he : adjacentPerm i=Equiv.swap j.castSucc j.succ := rfl
    rw [he,youngOrthogonalRepresentationPlus_adjacent]

lemma youngRepresentationAt_irreducible (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) :
    Representation.IsIrreducible (youngRepresentationAt lam n hn) := by
  cases n with
  | zero =>
    haveI : Subsingleton (SYT lam) := ⟨by
      intro T U
      apply standardWord_unique
      funext i
      exact Fin.elim0 (Fin.cast hn i)⟩
    apply representation_irreducible_of_scalar_end
    intro f
    let T0 := rowStandardTableau lam
    refine ⟨f (vT T0) T0,?_⟩
    apply Finsupp.lhom_ext'
    intro T
    apply LinearMap.ext
    intro z
    have he : Finsupp.single T z=z • vT T0 := by rw [Subsingleton.elim T T0];simp [vT]
    have hv : f (vT T0)=(f (vT T0) T0) • vT T0 := by
      ext U
      rw [Subsingleton.elim U T0]
      simp [vT]
    simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,he,map_smul,LinearMap.smul_apply,Module.End.one_apply]
    change z • f (vT T0)=z • (f (vT T0) T0) • vT T0
    exact congrArg (fun x : V lam => z • x) hv
  | succ n => exact youngOrthogonalRepresentationPlus_irreducible lam n hn

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungRepresentationAll
-- END Solutions.YoungRepresentationAll

-- BEGIN Solutions.YoungTableauTransport
section p2mFlat_Solutions_YoungTableauTransport

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26

def castYoungTableau {n m : ℕ} (h : n=m) (T : YoungTableau n) : YoungTableau m := h ▸ T

lemma castYoungTableau_apply {n m : ℕ} (h : n=m) (T : YoungTableau n) (i : Fin m) :
    (castYoungTableau h T).val i=T.val (Fin.cast h.symm i) := by cases h;rfl

lemma castYoungTableau_shape {n m : ℕ} (h : n=m) (T : YoungTableau n) :
    tableauShape (castYoungTableau h T)=tableauShape T := by cases h;rfl

lemma castYoungTableau_content {n m : ℕ} (h : n=m) (T : YoungTableau n) (i : Fin m) :
    tableauContent (castYoungTableau h T) i=(boxContent (T.val (Fin.cast h.symm i)):ℂ) := by cases h;rfl

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauTransport
-- END Solutions.YoungTableauTransport

-- BEGIN Solutions.YoungIntertwinerZero
section p2mFlat_Solutions_YoungIntertwinerZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngIntertwiner_algebra (lam mu : YoungDiagram) (n : ℕ)
    (hl : lam.cells.card=n+1) (hm : mu.cells.card=n+1)
    (f : Representation.IntertwiningMap (youngOrthogonalRepresentationPlus lam n hl)
      (youngOrthogonalRepresentationPlus mu n hm)) (a : SymmetricAlgebra (n+1)) (x : V lam) :
    f (youngGroupAlgebraPlus lam n hl a x)=youngGroupAlgebraPlus mu n hm a (f x) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change f (youngGroupAlgebraPlus lam n hl (MonoidAlgebra.single g 1) x)=
      youngGroupAlgebraPlus mu n hm (MonoidAlgebra.single g 1) (f x)
    rw [youngGroupAlgebraPlus_single,youngGroupAlgebraPlus_single,one_smul,one_smul]
    exact congrArg (fun L : V lam →ₗ[ℂ] V mu => L x) (f.isIntertwining' g)
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | smul z a ha => simp only [map_smul,LinearMap.smul_apply,ha]

lemma youngIntertwiner_coordinate_shape (lam mu : YoungDiagram) (n : ℕ)
    (hl : lam.cells.card=n+1) (hm : mu.cells.card=n+1)
    (f : Representation.IntertwiningMap (youngOrthogonalRepresentationPlus lam n hl)
      (youngOrthogonalRepresentationPlus mu n hm)) (T : SYT lam) (U : SYT mu)
    (hne : f (vT T) U≠0) : lam=mu := by
  have hc : tableauContent (castYoungTableau hl T.val)=tableauContent (castYoungTableau hm U.val) := by
    funext k
    have he := congrArg (fun x : V mu => x U) (youngIntertwiner_algebra lam mu n hl hm f (yjm k) (vT T))
    change (f (youngYjmPlus lam n hl k (vT T))) U=(youngYjmPlus mu n hm k (f (vT T))) U at he
    rw [youngYjmPlus_single,map_smul,youngYjmPlus_coord] at he
    simp only [Finsupp.smul_apply,smul_eq_mul] at he
    simp only [castYoungTableau_content]
    exact mul_right_cancel₀ hne he
  have he := youngTableau_content_injective hc
  have hs := congrArg tableauShape he
  simpa only [castYoungTableau_shape,T.property,U.property] using hs

lemma youngIntertwiner_eq_zero (lam mu : YoungDiagram) (n : ℕ)
    (hl : lam.cells.card=n+1) (hm : mu.cells.card=n+1) (hne : lam≠mu)
    (f : Representation.IntertwiningMap (youngOrthogonalRepresentationPlus lam n hl)
      (youngOrthogonalRepresentationPlus mu n hm)) : f=0 := by
  have hb (T : SYT lam) : f (vT T)=0 := by
    ext U
    by_contra hh
    exact hne (youngIntertwiner_coordinate_shape lam mu n hl hm f T U hh)
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply Finsupp.lhom_ext'
  intro T
  apply LinearMap.ext
  intro z
  have he : Finsupp.single T z=z • vT T := by simp [vT]
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,he,map_smul]
  change z • f (vT T)=z • (0 : V mu)
  rw [hb]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungIntertwinerZero
-- END Solutions.YoungIntertwinerZero

-- BEGIN Solutions.YoungRepresentationSeparation
section p2mFlat_Solutions_YoungRepresentationSeparation

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases

lemma youngRepresentationAt_hom_zero (lam mu : YoungDiagram) (n : ℕ)
    (hl : lam.cells.card=n) (hm : mu.cells.card=n) (hne : lam≠mu)
    (f : Representation.IntertwiningMap (youngRepresentationAt lam n hl) (youngRepresentationAt mu n hm)) :
    f=0 := by
  cases n with
  | zero =>
    apply False.elim
    apply hne
    apply YoungDiagram.ext
    rw [Finset.card_eq_zero.mp hl,Finset.card_eq_zero.mp hm]
  | succ n => exact youngIntertwiner_eq_zero lam mu n hl hm hne f

lemma youngRepresentationAt_equiv_shape (lam mu : YoungDiagram) (n : ℕ)
    (hl : lam.cells.card=n) (hm : mu.cells.card=n)
    (e : (youngRepresentationAt lam n hl).Equiv (youngRepresentationAt mu n hm)) : lam=mu := by
  by_contra hne
  have he := youngRepresentationAt_hom_zero lam mu n hl hm hne e.toIntertwiningMap
  have hz : e (vT (rowStandardTableau lam))=0 := by
    have h := congrArg (fun f : Representation.IntertwiningMap (youngRepresentationAt lam n hl)
      (youngRepresentationAt mu n hm) => f (vT (rowStandardTableau lam))) he
    exact h
  have hv : vT (rowStandardTableau lam)≠0 := by simp [vT]
  apply hv
  exact e.toLinearEquiv.map_eq_zero_iff.mp hz

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungRepresentationSeparation
-- END Solutions.YoungRepresentationSeparation

-- BEGIN Solutions.YoungSpechtLabels
section p2mFlat_Solutions_YoungSpechtLabels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def partitionYoungRep {n : ℕ} (p : Nat.Partition n) :=
  youngRepresentationAt (OAI.Saxl.partitionDiagram p) n (OAI.Saxl.partitionDiagram_card p)

lemma partitionYoungRep_irreducible {n : ℕ} (p : Nat.Partition n) :
    Representation.IsIrreducible (partitionYoungRep p) :=
  youngRepresentationAt_irreducible _ _ _

lemma youngSpechtLabel_exists {n : ℕ} (p : Nat.Partition n) :
    ∃ q : Nat.Partition n,Nonempty ((partitionYoungRep p).Equiv (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau q))) := by
  haveI := partitionYoungRep_irreducible p
  exact OAI.Saxl.irreducible_equiv_specht (partitionYoungRep p)

def youngSpechtLabel {n : ℕ} (p : Nat.Partition n) : Nat.Partition n := (youngSpechtLabel_exists p).choose

def youngSpechtEquiv {n : ℕ} (p : Nat.Partition n) :
    (partitionYoungRep p).Equiv (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau (youngSpechtLabel p))) :=
  (youngSpechtLabel_exists p).choose_spec.some

lemma partitionDiagram_injective {n : ℕ} : Function.Injective (OAI.Saxl.partitionDiagram (n := n)) := by
  intro p q he
  apply Nat.Partition.ext
  have hr := congrArg YoungDiagram.rowLens he
  rw [OAI.Saxl.partitionDiagram_rowLens,OAI.Saxl.partitionDiagram_rowLens] at hr
  have hm := congrArg (fun l : List ℕ => (l : Multiset ℕ)) hr
  simpa only [Multiset.sort_eq] using hm

lemma youngSpechtLabel_injective {n : ℕ} : Function.Injective (youngSpechtLabel (n := n)) := by
  intro p q he
  have ep := youngSpechtEquiv p
  have eq' : (partitionYoungRep q).Equiv
      (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau (youngSpechtLabel p))) := by
    rw [he]
    exact youngSpechtEquiv q
  have hshape := youngRepresentationAt_equiv_shape (OAI.Saxl.partitionDiagram p) (OAI.Saxl.partitionDiagram q)
    _ (OAI.Saxl.partitionDiagram_card p) (OAI.Saxl.partitionDiagram_card q) (ep.trans eq'.symm)
  exact partitionDiagram_injective hshape

lemma youngSpechtLabel_bijective (n : ℕ) : Function.Bijective (youngSpechtLabel (n := n)) :=
  ⟨youngSpechtLabel_injective,Finite.surjective_of_injective youngSpechtLabel_injective⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungSpechtLabels
-- END Solutions.YoungSpechtLabels

-- BEGIN Solutions.YoungTableauTruncate
section p2mFlat_Solutions_YoungTableauTruncate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def truncateYoungTableau {n : ℕ} (T : YoungTableau (n+1)) : YoungTableau n :=
  ⟨T.val ∘ Fin.castSucc,T.property.1.comp (Fin.castSucc_injective n),by
    intro m hm b a hab hb
    obtain ⟨i,hi,hib⟩ := hb
    obtain ⟨j,hj,hja⟩ := T.property.2 m (by omega) hab ⟨i.castSucc,hi,hib⟩
    refine ⟨⟨j.val,by omega⟩,hj,?_⟩
    exact hja⟩

lemma truncateYoungTableau_shape_le {n : ℕ} (T : YoungTableau (n+1)) :
    tableauShape (truncateYoungTableau T)≤tableauShape T := by
  intro c hc
  obtain ⟨i,hi,hic⟩ := Finset.mem_image.mp hc
  exact Finset.mem_image.mpr ⟨i.castSucc,Finset.mem_univ _,hic⟩

lemma truncateYoungTableau_last_not_mem {n : ℕ} (T : YoungTableau (n+1)) :
    T.val (Fin.last n)∉(tableauShape (truncateYoungTableau T)).cells := by
  intro hc
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hc
  have h := T.property.1 he
  have hv := congrArg Fin.val h
  change i.val=n at hv
  exact i.isLt.ne hv

lemma truncateYoungTableau_shape_edge {n : ℕ} (T : YoungTableau (n+1)) :
    YoungEdge (tableauShape (truncateYoungTableau T)) (tableauShape T) := by
  refine ⟨truncateYoungTableau_shape_le T,?_⟩
  rw [Finset.card_sdiff_of_subset (truncateYoungTableau_shape_le T),tableauShape_card,tableauShape_card]
  omega

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauTruncate
-- END Solutions.YoungTableauTruncate

-- BEGIN Solutions.YoungTableauAppend
section p2mFlat_Solutions_YoungTableauAppend

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma snoc_tableau_range {n : ℕ} (T : YoungTableau n) (c : ℕ×ℕ) :
    Finset.univ.image (Fin.snoc T.val c)=insert c (tableauShape T).cells := by
  ext b
  change b ∈ Finset.univ.image (Fin.snoc T.val c) ↔ b ∈ insert c (Finset.univ.image T.val)
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.lastCases ?_ (fun j => ?_) i hi
    · intro he;exact Or.inl (by simpa only [Fin.snoc_last] using he.symm)
    · intro he;exact Or.inr ⟨j,by simpa only [Fin.snoc_castSucc] using he⟩
  · rintro (rfl|⟨j,hj⟩)
    · exact ⟨Fin.last n,Fin.snoc_last _ _⟩
    · exact ⟨j.castSucc,by simpa only [Fin.snoc_castSucc] using hj⟩

def appendYoungTableau {n : ℕ} (T : YoungTableau n) (lam : YoungDiagram) (c : ℕ×ℕ)
    (he : lam.cells=insert c (tableauShape T).cells) (hc : c∉(tableauShape T).cells) : YoungTableau (n+1) :=
  ⟨Fin.snoc T.val c,Fin.snoc_injective_iff.mpr ⟨T.property.1,by
    rintro ⟨i,hi⟩
    exact hc (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)⟩,by
    intro m hm b a hab hb
    by_cases hmn : m≤n
    · obtain ⟨i,hi,hib⟩ := hb
      have hil : i.val < n := by omega
      let j : Fin n := ⟨i.val,hil⟩
      have hij : i=j.castSucc := Fin.ext rfl
      rw [hij,Fin.snoc_castSucc] at hib
      obtain ⟨k,hk,hka⟩ := T.property.2 m hmn hab ⟨j,hi,hib⟩
      exact ⟨k.castSucc,hk,by simpa only [Fin.snoc_castSucc] using hka⟩
    · have hm' : m=n+1 := by omega
      have hb' : b ∈ lam.cells := by
        rw [he,← snoc_tableau_range T c]
        obtain ⟨i,hi,hib⟩ := hb
        exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hib⟩
      have ha : a ∈ lam.cells := lam.isLowerSet hab hb'
      rw [he,← snoc_tableau_range T c] at ha
      obtain ⟨i,hi,hia⟩ := Finset.mem_image.mp ha
      exact ⟨i,by rw [hm'];exact i.isLt,hia⟩⟩

lemma appendYoungTableau_shape {n : ℕ} (T : YoungTableau n) (lam : YoungDiagram) (c : ℕ×ℕ)
    (he : lam.cells=insert c (tableauShape T).cells) (hc : c∉(tableauShape T).cells) :
    tableauShape (appendYoungTableau T lam c he hc)=lam := by
  apply YoungDiagram.ext
  exact (snoc_tableau_range T c).trans he.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTableauAppend
-- END Solutions.YoungTableauAppend

-- BEGIN Solutions.YoungEdgeEmbedding
section p2mFlat_Solutions_YoungEdgeEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngEdge_card {mu lam : YoungDiagram} (h : YoungEdge mu lam) : lam.cells.card=mu.cells.card+1 := by
  have hs := Finset.card_sdiff_of_subset h.1
  have hl := Finset.card_le_card h.1
  rw [h.2] at hs
  omega

def youngEdgeCorner {mu lam : YoungDiagram} (h : YoungEdge mu lam) : ℕ×ℕ :=
  (Finset.card_eq_one.mp h.2).choose

lemma youngEdgeCorner_sdiff {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    lam.cells \ mu.cells={youngEdgeCorner h} := (Finset.card_eq_one.mp h.2).choose_spec

lemma youngEdgeCorner_mem {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    youngEdgeCorner h ∈ lam.cells ∧ youngEdgeCorner h ∉ mu.cells := by
  apply Finset.mem_sdiff.mp
  rw [youngEdgeCorner_sdiff h]
  exact Finset.mem_singleton_self _

lemma youngEdge_insert {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    lam.cells=insert (youngEdgeCorner h) mu.cells := by
  ext c
  constructor
  · intro hc
    by_cases hm : c ∈ mu.cells
    · exact Finset.mem_insert_of_mem hm
    · have hd : c ∈ lam.cells \ mu.cells := Finset.mem_sdiff.mpr ⟨hc,hm⟩
      rw [youngEdgeCorner_sdiff h] at hd
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hd))
  · intro hc
    rcases Finset.mem_insert.mp hc with he|hm
    · subst c;exact (youngEdgeCorner_mem h).1
    · exact h.1 hm

def appendStandardTableau {mu lam : YoungDiagram} (h : YoungEdge mu lam) (T : SYT mu) : SYT lam := by
  have he : lam.cells=insert (youngEdgeCorner h) (tableauShape T.val).cells := by
    rw [T.property]
    exact youngEdge_insert h
  have hc : youngEdgeCorner h∉(tableauShape T.val).cells := by
    rw [T.property]
    exact (youngEdgeCorner_mem h).2
  let U := appendYoungTableau T.val lam (youngEdgeCorner h) he hc
  exact ⟨castYoungTableau (youngEdge_card h).symm U,
    (castYoungTableau_shape _ U).trans (appendYoungTableau_shape _ _ _ he hc)⟩

lemma appendStandardTableau_apply {mu lam : YoungDiagram} (h : YoungEdge mu lam) (T : SYT mu)
    (i : Fin lam.cells.card) : (appendStandardTableau h T).val.val i=
      (Fin.snoc T.val.val (youngEdgeCorner h) : Fin (mu.cells.card+1) → ℕ×ℕ) (Fin.cast (youngEdge_card h) i) := by
  simp only [appendStandardTableau,castYoungTableau_apply]
  rfl

lemma appendStandardTableau_prefix {mu lam : YoungDiagram} (h : YoungEdge mu lam) (T : SYT mu)
    (i : Fin mu.cells.card) : (appendStandardTableau h T).val.val
      (Fin.cast (youngEdge_card h).symm i.castSucc)=T.val.val i := by
  rw [appendStandardTableau_apply]
  simp only [Fin.cast_cast,Fin.cast_refl,id_eq,Fin.snoc_castSucc]

lemma appendStandardTableau_last {mu lam : YoungDiagram} (h : YoungEdge mu lam) (T : SYT mu) :
    (appendStandardTableau h T).val.val (Fin.cast (youngEdge_card h).symm (Fin.last mu.cells.card))=
      youngEdgeCorner h := by
  rw [appendStandardTableau_apply]
  simp only [Fin.cast_cast,Fin.cast_refl,id_eq,Fin.snoc_last]

lemma appendStandardTableau_injective {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    Function.Injective (appendStandardTableau h) := by
  intro T U he
  apply standardWord_unique
  funext i
  have hx := congrArg (fun V : SYT lam => V.val.val (Fin.cast (youngEdge_card h).symm i.castSucc)) he
  simpa only [appendStandardTableau_prefix] using hx

def youngBranchEmbedding {mu lam : YoungDiagram} (h : YoungEdge mu lam) : V mu →ₗ[ℂ] V lam :=
  Finsupp.linearCombination ℂ (fun T => vT (appendStandardTableau h T))

lemma youngBranchEmbedding_single {mu lam : YoungDiagram} (h : YoungEdge mu lam) (T : SYT mu) :
    youngBranchEmbedding h (vT T)=vT (appendStandardTableau h T) := by
  simp only [youngBranchEmbedding,vT,Finsupp.linearCombination_single,one_smul]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungEdgeEmbedding
-- END Solutions.YoungEdgeEmbedding

-- BEGIN Solutions.YoungBranchExhaustion
section p2mFlat_Solutions_YoungBranchExhaustion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma standardTableau_eq_append {mu lam : YoungDiagram} (h : YoungEdge mu lam) (T : SYT mu) (U : SYT lam)
    (hprefix : ∀ i : Fin mu.cells.card,U.val.val (Fin.cast (youngEdge_card h).symm i.castSucc)=T.val.val i)
    (hlast : U.val.val (Fin.cast (youngEdge_card h).symm (Fin.last mu.cells.card))=youngEdgeCorner h) :
    U=appendStandardTableau h T := by
  apply standardWord_unique
  have hall : ∀ j : Fin (mu.cells.card+1),U.val.val (Fin.cast (youngEdge_card h).symm j)=
      (appendStandardTableau h T).val.val (Fin.cast (youngEdge_card h).symm j) := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hlast,appendStandardTableau_last]
    · rw [hprefix,appendStandardTableau_prefix]
  funext k
  simpa only [Fin.cast_cast,Fin.cast_refl,id_eq] using hall (Fin.cast (youngEdge_card h) k)

lemma standardTableau_has_predecessor (lam : YoungDiagram) (n : ℕ) (hl : lam.cells.card=n+1) (U : SYT lam) :
    ∃ (mu : YoungDiagram) (h : YoungEdge mu lam) (T : SYT mu),
      mu.cells.card=n ∧ appendStandardTableau h T=U := by
  let W := castYoungTableau hl U.val
  let mu := tableauShape (truncateYoungTableau W)
  have hmu : mu.cells.card=n := tableauShape_card (truncateYoungTableau W)
  have hW : tableauShape W=lam := (castYoungTableau_shape hl U.val).trans U.property
  have hedge : YoungEdge mu lam := by
    have he := truncateYoungTableau_shape_edge W
    rw [hW] at he
    exact he
  let T : SYT mu := ⟨castYoungTableau hmu.symm (truncateYoungTableau W),
    castYoungTableau_shape hmu.symm (truncateYoungTableau W)⟩
  refine ⟨mu,hedge,T,hmu,?_⟩
  apply (standardTableau_eq_append hedge T U _ _).symm
  · intro i
    change U.val.val (Fin.cast (youngEdge_card hedge).symm i.castSucc)=
      (castYoungTableau hmu.symm (truncateYoungTableau W)).val i
    rw [castYoungTableau_apply]
    change U.val.val (Fin.cast (youngEdge_card hedge).symm i.castSucc)=
      W.val (Fin.cast hmu i).castSucc
    rw [castYoungTableau_apply]
    exact congrArg U.val.val (Fin.ext rfl)
  · have hcW : W.val (Fin.last n) ∈ lam.cells := by
      have hh : W.val (Fin.last n) ∈ (tableauShape W).cells :=
        Finset.mem_image.mpr ⟨Fin.last n,Finset.mem_univ _,rfl⟩
      simpa only [hW] using hh
    have hc : W.val (Fin.last n) ∈ lam.cells \ mu.cells :=
      Finset.mem_sdiff.mpr ⟨hcW,truncateYoungTableau_last_not_mem W⟩
    rw [youngEdgeCorner_sdiff hedge] at hc
    have hc' := Finset.mem_singleton.mp hc
    calc
      U.val.val (Fin.cast (youngEdge_card hedge).symm (Fin.last mu.cells.card))=W.val (Fin.last n) := by
        rw [castYoungTableau_apply]
        exact congrArg U.val.val (Fin.ext hmu)
      _ = _ := hc'

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungBranchExhaustion
-- END Solutions.YoungBranchExhaustion

-- BEGIN Solutions.PermutationEmbeddingSwap
section p2mFlat_Solutions_PermutationEmbeddingSwap

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma perm_viaEmbedding_swap {a b : Type*} [DecidableEq a] [DecidableEq b] (e : a ↪ b) (i j : a) :
    (Equiv.swap i j).viaEmbedding e=Equiv.swap (e i) (e j) := by
  classical
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hx
    rw [Equiv.Perm.viaEmbedding_apply]
    exact e.injective.map_swap i j k
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ x hx]
    apply (Equiv.swap_apply_of_ne_of_ne _ _).symm
    · intro he;exact hx ⟨i,he.symm⟩
    · intro he;exact hx ⟨j,he.symm⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PermutationEmbeddingSwap
-- END Solutions.PermutationEmbeddingSwap

-- BEGIN Solutions.YoungEdgeCoefficients
section p2mFlat_Solutions_YoungEdgeCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def edgeAdjacent {mu lam : YoungDiagram} (h : YoungEdge mu lam) (i : Adjacent mu.cells.card) :
    Adjacent lam.cells.card := ⟨⟨i.val.val,by have hi:=i.val.isLt;have hh:=youngEdge_card h;omega⟩,
      by change i.val.val+1 < lam.cells.card;have hi:=i.property;have hh:=youngEdge_card h;omega⟩

lemma appendStandardTableau_adjacent_entries {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (T : SYT mu) :
    (appendStandardTableau h T).val.val (edgeAdjacent h i).val=T.val.val i.val ∧
      (appendStandardTableau h T).val.val (nextPosition (edgeAdjacent h i))=T.val.val (nextPosition i) := by
  have he0 : (edgeAdjacent h i).val=Fin.cast (youngEdge_card h).symm i.val.castSucc := Fin.ext rfl
  have he1 : nextPosition (edgeAdjacent h i)=Fin.cast (youngEdge_card h).symm (nextPosition i).castSucc := Fin.ext rfl
  rw [he0,he1,appendStandardTableau_prefix,appendStandardTableau_prefix]
  exact ⟨rfl,rfl⟩

lemma appendStandardTableau_canSwap {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (T : SYT mu) :
    tableauCanSwap (appendStandardTableau h T) (edgeAdjacent h i) ↔ tableauCanSwap T i := by
  simp only [tableauCanSwap,(appendStandardTableau_adjacent_entries h i T).1,
    (appendStandardTableau_adjacent_entries h i T).2]

lemma appendStandardTableau_cosine {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (T : SYT mu) :
    tableauCosine (edgeAdjacent h i) (appendStandardTableau h T)=tableauCosine i T := by
  simp only [tableauCosine,tableauContentDifference,(appendStandardTableau_adjacent_entries h i T).1,
    (appendStandardTableau_adjacent_entries h i T).2]

lemma appendStandardTableau_sine {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (T : SYT mu) :
    tableauSine (edgeAdjacent h i) (appendStandardTableau h T)=tableauSine i T := by
  simp only [tableauSine,appendStandardTableau_cosine]

lemma snoc_comp_swap {a : Type} {n : ℕ} (w : Fin n → a) (c : a) (i j : Fin n) (k : Fin (n+1)) :
    (Fin.snoc (w ∘ Equiv.swap i j) c : Fin (n+1) → a) k=
      (Fin.snoc w c : Fin (n+1) → a) (Equiv.swap i.castSucc j.castSucc k) := by
  refine Fin.lastCases ?_ (fun l => ?_) k
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm]
    simp only [Fin.snoc_last]
  · rw [← (Fin.castSucc_injective n).map_swap i j l]
    simp only [Fin.snoc_castSucc,Function.comp_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungEdgeCoefficients
-- END Solutions.YoungEdgeCoefficients

-- BEGIN Solutions.YoungEdgePartner
section p2mFlat_Solutions_YoungEdgePartner

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma cast_adjacentPerm_edge {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (k : Fin lam.cells.card) :
    Fin.cast (youngEdge_card h) (adjacentPerm (edgeAdjacent h i) k)=
      Equiv.swap i.val.castSucc (nextPosition i).castSucc (Fin.cast (youngEdge_card h) k) := by
  have he0 : Fin.cast (youngEdge_card h) (edgeAdjacent h i).val=i.val.castSucc := Fin.ext rfl
  have he1 : Fin.cast (youngEdge_card h) (nextPosition (edgeAdjacent h i))=(nextPosition i).castSucc := Fin.ext rfl
  rw [adjacentPerm,(Fin.cast_injective (youngEdge_card h)).map_swap,he0,he1]

lemma appendStandardTableau_partner {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (T : SYT mu) :
    appendStandardTableau h (tableauPartner i T)=
      tableauPartner (edgeAdjacent h i) (appendStandardTableau h T) := by
  by_cases hc : tableauCanSwap T i
  · have hc' := (appendStandardTableau_canSwap h i T).mpr hc
    rw [tableauPartner_of_canSwap i T hc,tableauPartner_of_canSwap _ _ hc']
    apply standardWord_unique
    funext k
    rw [appendStandardTableau_apply,swapStandardTableau_apply,appendStandardTableau_apply,
      cast_adjacentPerm_edge]
    exact snoc_comp_swap T.val.val (youngEdgeCorner h) i.val (nextPosition i) (Fin.cast (youngEdge_card h) k)
  · have hc' : ¬tableauCanSwap (appendStandardTableau h T) (edgeAdjacent h i) := by
      simpa only [appendStandardTableau_canSwap] using hc
    rw [tableauPartner_of_not_canSwap i T hc,tableauPartner_of_not_canSwap _ _ hc']

lemma youngBranchEmbedding_sigma {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (i : Adjacent mu.cells.card) (x : V mu) :
    youngBranchEmbedding h (sigma mu i.val.val x)=
      sigma lam i.val.val (youngBranchEmbedding h x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single T z =>
    have he : Finsupp.single T z=z • vT T := by simp [vT]
    rw [he]
    simp only [map_smul]
    congr 1
    rw [sigma_single_orthogonal]
    simp only [map_add,map_smul,youngBranchEmbedding_single]
    have hi : (edgeAdjacent h i).val.val=i.val.val := rfl
    conv_rhs => rw [← hi,sigma_single_orthogonal]
    rw [appendStandardTableau_cosine,appendStandardTableau_sine,appendStandardTableau_partner]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungEdgePartner
-- END Solutions.YoungEdgePartner

-- BEGIN Solutions.YoungBranchIntertwiner
section p2mFlat_Solutions_YoungBranchIntertwiner

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def castAdjacent {n m : ℕ} (h : n=m) (i : Adjacent n) : Adjacent m :=
  ⟨Fin.cast h i.val,by change i.val.val+1 < m;have hi:=i.property;omega⟩

def liftAdjacent {n : ℕ} (i : Adjacent n) : Adjacent (n+1) :=
  ⟨i.val.castSucc,by change i.val.val+1 < n+1;have hi:=i.property;omega⟩

lemma prefix_adjacentPerm {n : ℕ} (i : Adjacent n) :
    (adjacentPerm i).viaEmbedding (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))=adjacentPerm (liftAdjacent i) := by
  rw [adjacentPerm,perm_viaEmbedding_swap]
  rfl

lemma youngBranchEmbedding_adjacent (mu lam : YoungDiagram) (h : YoungEdge mu lam)
    (n : ℕ) (hm : mu.cells.card=n) (hl : lam.cells.card=n+1) (i : Adjacent n) (x : V mu) :
    youngBranchEmbedding h (youngRepresentationAt mu n hm (adjacentPerm i) x)=
      youngRepresentationAt lam (n+1) hl
        ((adjacentPerm i).viaEmbedding (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))) (youngBranchEmbedding h x) := by
  rw [prefix_adjacentPerm,youngRepresentationAt_adjacent,youngRepresentationAt_adjacent]
  exact youngBranchEmbedding_sigma h (castAdjacent hm.symm i) x

lemma youngBranchEmbedding_intertwines (mu lam : YoungDiagram) (h : YoungEdge mu lam)
    (n : ℕ) (hm : mu.cells.card=n) (hl : lam.cells.card=n+1)
    (g : Equiv.Perm (Fin n)) (x : V mu) :
    youngBranchEmbedding h (youngRepresentationAt mu n hm g x)=
      youngRepresentationAt lam (n+1) hl
        (g.viaEmbedding (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))) (youngBranchEmbedding h x) := by
  let phi := Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))
  let A := youngRepresentationAt mu n hm
  let B := (youngRepresentationAt lam (n+1) hl).comp phi
  let H : Submonoid (Equiv.Perm (Fin n)) :=
    {carrier := {g | ∀ x,youngBranchEmbedding h (A g x)=B g (youngBranchEmbedding h x)}
     one_mem' := by intro x;simp
     mul_mem' := by
      intro p q hp hq x
      simp only [Set.mem_setOf_eq,map_mul,Module.End.mul_apply] at *
      rw [hp,hq]}
  have htop : H=⊤ := by
    cases n with
    | zero =>
      apply top_unique
      intro g hg
      have he : g=1 := Subsingleton.elim _ _
      rw [he]
      exact H.one_mem
    | succ n =>
      have hle : Submonoid.closure (Set.range (fun i : Fin n => Equiv.swap i.castSucc i.succ))≤H := by
        apply Submonoid.closure_le.mpr
        rintro g ⟨i,rfl⟩
        intro x
        exact youngBranchEmbedding_adjacent mu lam h (n+1) hm hl (plusAdjacent i) x
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hle
      exact top_unique hle
  have hg : g ∈ H := by rw [htop];trivial
  exact hg x

def youngBranchIntertwiner (mu lam : YoungDiagram) (h : YoungEdge mu lam)
    (n : ℕ) (hm : mu.cells.card=n) (hl : lam.cells.card=n+1) :
    Representation.IntertwiningMap (youngRepresentationAt mu n hm)
      ((youngRepresentationAt lam (n+1) hl).comp (Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n)))) :=
  {toLinearMap := youngBranchEmbedding h
   isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact youngBranchEmbedding_intertwines mu lam h n hm hl g x}

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungBranchIntertwiner
-- END Solutions.YoungBranchIntertwiner

-- BEGIN Solutions.YoungBranchNecessity
section p2mFlat_Solutions_YoungBranchNecessity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngRestrictionMap_predecessor (lam nu : YoungDiagram) (n : ℕ)
    (hl : lam.cells.card=n+1) (hn : nu.cells.card=n)
    (f : Representation.IntertwiningMap
      ((youngRepresentationAt lam (n+1) hl).comp (Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))))
      (youngRepresentationAt nu n hn)) (hf : f≠0) : YoungEdge nu lam := by
  have hb : ∃ U : SYT lam,f (vT U)≠0 := by
    by_contra hh
    push_neg at hh
    apply hf
    apply Representation.IntertwiningMap.toLinearMap_injective
    apply Finsupp.lhom_ext'
    intro U
    apply LinearMap.ext
    intro z
    have he : Finsupp.single U z=z • vT U := by simp [vT]
    simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,he,map_smul]
    change z • f (vT U)=z • (0 : V nu)
    rw [hh]
  obtain ⟨U,hU⟩ := hb
  obtain ⟨mu,hedge,T,hmu,hT⟩ := standardTableau_has_predecessor lam n hl U
  let g := f.comp (youngBranchIntertwiner mu lam hedge n hmu hl)
  have heq : mu=nu := by
    by_contra hne
    have hg0 := youngRepresentationAt_hom_zero mu nu n hmu hn hne g
    have hz := congrArg (fun L : Representation.IntertwiningMap (youngRepresentationAt mu n hmu)
      (youngRepresentationAt nu n hn) => L (vT T)) hg0
    change f (youngBranchEmbedding hedge (vT T))=0 at hz
    rw [youngBranchEmbedding_single,hT] at hz
    exact hU hz
  simpa only [heq] using hedge

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungBranchNecessity
-- END Solutions.YoungBranchNecessity

-- BEGIN Solutions.SaxlTableauExtension
section p2mFlat_Solutions_SaxlTableauExtension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def saxl_extendWord {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam) (s : OAI.Saxl.Tableau n mu) :
    Fin (n+1) → lam.cells :=
  Fin.snoc (fun i => ⟨(s i).val,h.1 (s i).property⟩) ⟨youngEdgeCorner h,(youngEdgeCorner_mem h).1⟩

lemma saxl_extendWord_prefix {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (s : OAI.Saxl.Tableau n mu) (i : Fin n) :
    saxl_extendWord h s i.castSucc=⟨(s i).val,h.1 (s i).property⟩ := by
  exact Fin.snoc_castSucc _ _ _

lemma saxl_extendWord_last {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (s : OAI.Saxl.Tableau n mu) :
    saxl_extendWord h s (Fin.last n)=⟨youngEdgeCorner h,(youngEdgeCorner_mem h).1⟩ := by
  exact Fin.snoc_last _ _

lemma saxl_extendWord_bijective {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (s : OAI.Saxl.Tableau n mu) : Function.Bijective (saxl_extendWord h s) := by
  constructor
  · apply Fin.snoc_injective_iff.mpr
    constructor
    · intro i j he
      apply s.injective
      have hv := congrArg (fun x : lam.cells => x.val) he
      exact Subtype.ext hv
    · rintro ⟨i,he⟩
      have hv := congrArg (fun x : lam.cells => x.val) he
      change (s i).val=youngEdgeCorner h at hv
      exact (youngEdgeCorner_mem h).2 (hv ▸ (s i).property)
  · intro c
    have hc : c.val ∈ insert (youngEdgeCorner h) mu.cells :=
      Eq.mp (congrArg (fun S : Finset (ℕ×ℕ) => c.val ∈ S) (youngEdge_insert h)) c.property
    rcases Finset.mem_insert.mp hc with he|hm
    · refine ⟨Fin.last n,?_⟩
      rw [saxl_extendWord_last]
      exact Subtype.ext he.symm
    · let x : mu.cells := ⟨c.val,hm⟩
      refine ⟨(s.symm x).castSucc,?_⟩
      rw [saxl_extendWord_prefix]
      apply Subtype.ext
      have hv := congrArg (fun y : mu.cells => y.val) (s.apply_symm_apply x)
      exact hv

def saxl_extendTableau {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam) (s : OAI.Saxl.Tableau n mu) :
    OAI.Saxl.Tableau (n+1) lam := Equiv.ofBijective (saxl_extendWord h s) (saxl_extendWord_bijective h s)

lemma saxl_tableauInclusion_prefix {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (s : OAI.Saxl.Tableau n mu) (i : Fin n) :
    OAI.Saxl.tableauInclusion s (saxl_extendTableau h s) h.1 i=i.castSucc := by
  apply (saxl_extendTableau h s).injective
  change (saxl_extendTableau h s) ((saxl_extendTableau h s).symm ⟨(s i).val,h.1 (s i).property⟩)=_
  rw [Equiv.apply_symm_apply]
  exact (saxl_extendWord_prefix h s i).symm

lemma youngEdge_horizontalStrip {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    OAI.Saxl.HorizontalStrip mu lam := by
  refine ⟨h.1,?_⟩
  intro x hx hnx y hy hny hcol
  have hx' : x ∈ lam.cells \ mu.cells := Finset.mem_sdiff.mpr ⟨hx,hnx⟩
  have hy' : y ∈ lam.cells \ mu.cells := Finset.mem_sdiff.mpr ⟨hy,hny⟩
  rw [youngEdgeCorner_sdiff h] at hx' hy'
  exact (Finset.mem_singleton.mp hx').trans (Finset.mem_singleton.mp hy').symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SaxlTableauExtension
-- END Solutions.SaxlTableauExtension

-- BEGIN Solutions.SaxlTableauEquivalence
section p2mFlat_Solutions_SaxlTableauEquivalence

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma saxl_spechtSub_eq {n : ℕ} {mu : YoungDiagram} (s t : OAI.Saxl.Tableau n mu) :
    OAI.Saxl.spechtSub s=OAI.Saxl.spechtSub t := by
  apply le_antisymm
  · exact (OAI.Saxl.cyclic_le _ _ _).mpr (OAI.Saxl.polytabloid_mem_all t s)
  · exact (OAI.Saxl.cyclic_le _ _ _).mpr (OAI.Saxl.polytabloid_mem_all s t)

def saxl_spechtTableauEquiv {n : ℕ} {mu : YoungDiagram} (s t : OAI.Saxl.Tableau n mu) :
    (OAI.Saxl.spechtRep s).Equiv (OAI.Saxl.spechtRep t) :=
  {toLinearEquiv := LinearEquiv.ofEq _ _ (congrArg Subrepresentation.toSubmodule (saxl_spechtSub_eq s t))
   isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl}

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SaxlTableauEquivalence
-- END Solutions.SaxlTableauEquivalence

-- BEGIN Solutions.RepresentationRestriction
section p2mFlat_Solutions_RepresentationRestriction

set_option autoImplicit false
universe uG uH uV uW
noncomputable section
namespace RandomDimReduction.Channel

def restrictRepresentationEquiv {A G H V W : Type*} [Semiring A] [Monoid G] [Monoid H]
    [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
    {rho : Representation A G V} {sig : Representation A G W}
    (phi : H →* G) (e : rho.Equiv sig) : Representation.Equiv (rho.comp phi) (sig.comp phi) :=
  {toLinearEquiv := e.toLinearEquiv
   isIntertwining' g := e.isIntertwining' (phi g)}

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_RepresentationRestriction
-- END Solutions.RepresentationRestriction

-- BEGIN Solutions.SaxlPieriPredecessor
section p2mFlat_Solutions_SaxlPieriPredecessor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma saxl_specht_predecessor {n : ℕ} {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    (s : OAI.Saxl.Tableau n mu) (t : OAI.Saxl.Tableau (n+1) lam) :
    ∃ f : Representation.IntertwiningMap
      ((OAI.Saxl.spechtRep t).comp (Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))))
      (OAI.Saxl.spechtRep s),f≠0 := by
  let t' := saxl_extendTableau h s
  obtain ⟨F,hF,hint⟩ := OAI.Saxl.pieri_strip_restriction s t' (youngEdge_horizontalStrip h)
  let phi := Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))
  let P : Representation.IntertwiningMap ((OAI.Saxl.spechtRep t').comp phi) (OAI.Saxl.spechtRep s) :=
    {toLinearMap := F
     isIntertwining' g := by
      apply LinearMap.ext
      intro x
      apply hint (phi g) g _ x
      intro k
      rw [saxl_tableauInclusion_prefix,saxl_tableauInclusion_prefix]
      exact Equiv.Perm.viaEmbedding_apply g (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n)) k}
  let E := restrictRepresentationEquiv phi (saxl_spechtTableauEquiv t t')
  refine ⟨P.comp E.toIntertwiningMap,?_⟩
  intro he
  apply hF
  apply LinearMap.ext
  intro y
  have hx := congrArg (fun L : Representation.IntertwiningMap ((OAI.Saxl.spechtRep t).comp phi)
      (OAI.Saxl.spechtRep s) => L (E.toLinearEquiv.symm y)) he
  change F (E.toLinearEquiv (E.toLinearEquiv.symm y))=0 at hx
  change F y=0
  simpa only [LinearEquiv.apply_symm_apply] using hx

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SaxlPieriPredecessor
-- END Solutions.SaxlPieriPredecessor

-- BEGIN Solutions.IntertwinerNonzeroEquiv
section p2mFlat_Solutions_IntertwinerNonzeroEquiv

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma intertwiner_precompose_equiv_ne_zero {A G V W Z : Type*} [Semiring A] [Monoid G]
    [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W] [AddCommMonoid Z] [Module A Z]
    {rho : Representation A G V} {sig : Representation A G W} {tau : Representation A G Z}
    (f : Representation.IntertwiningMap sig tau) (hf : f≠0) (e : rho.Equiv sig) :
    f.comp e.toIntertwiningMap≠0 := by
  intro he
  apply hf
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply LinearMap.ext
  intro x
  have hz := congrArg (fun L : Representation.IntertwiningMap rho tau => L (e.symm x)) he
  change f (e (e.symm x))=0 at hz
  change f x=0
  simpa only [Representation.Equiv.apply_symm_apply] using hz

lemma intertwiner_postcompose_equiv_ne_zero {A G V W Z : Type*} [Semiring A] [Monoid G]
    [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W] [AddCommMonoid Z] [Module A Z]
    {rho : Representation A G V} {sig : Representation A G W} {tau : Representation A G Z}
    (f : Representation.IntertwiningMap rho sig) (hf : f≠0) (e : sig.Equiv tau) :
    e.toIntertwiningMap.comp f≠0 := by
  intro he
  apply hf
  apply Representation.IntertwiningMap.toLinearMap_injective
  apply LinearMap.ext
  intro x
  have hz := congrArg (fun L : Representation.IntertwiningMap rho tau => L x) he
  change e (f x)=0 at hz
  change f x=0
  exact e.toLinearEquiv.map_eq_zero_iff.mp hz

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_IntertwinerNonzeroEquiv
-- END Solutions.IntertwinerNonzeroEquiv

-- BEGIN Solutions.YoungLabelBranch
section p2mFlat_Solutions_YoungLabelBranch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngSpechtLabel_predecessor_inclusion (n : ℕ)
    (ih : ∀ q : Nat.Partition n,youngSpechtLabel q=q) (p : Nat.Partition (n+1)) (q : Nat.Partition n)
    (h : YoungEdge (OAI.Saxl.partitionDiagram q) (OAI.Saxl.partitionDiagram (youngSpechtLabel p))) :
    YoungEdge (OAI.Saxl.partitionDiagram q) (OAI.Saxl.partitionDiagram p) := by
  let phi := Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))
  obtain ⟨F,hF⟩ := saxl_specht_predecessor h (OAI.Saxl.partitionTableau q)
    (OAI.Saxl.partitionTableau (youngSpechtLabel p))
  let ep := restrictRepresentationEquiv phi (youngSpechtEquiv p)
  have eq' : (partitionYoungRep q).Equiv (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau q)) := by
    exact Eq.ndrec (motive := fun r : Nat.Partition n =>
      Representation.Equiv (partitionYoungRep q) (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau r)))
      (youngSpechtEquiv q) (ih q)
  let H := eq'.symm.toIntertwiningMap.comp (F.comp ep.toIntertwiningMap)
  have hH : H≠0 := intertwiner_postcompose_equiv_ne_zero _
    (intertwiner_precompose_equiv_ne_zero F hF ep) eq'.symm
  exact youngRestrictionMap_predecessor (OAI.Saxl.partitionDiagram p) (OAI.Saxl.partitionDiagram q) n
    (OAI.Saxl.partitionDiagram_card p) (OAI.Saxl.partitionDiagram_card q) H hH

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungLabelBranch
-- END Solutions.YoungLabelBranch

-- BEGIN Solutions.FinitePermutationSubsets
section p2mFlat_Solutions_FinitePermutationSubsets

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma finitePermutation_finset_eq {a b : Type*} [Fintype a] (f : a → a) (hf : Function.Bijective f)
    (P : a → Finset b) (hP : ∀ x,P (f x)⊆P x) (x : a) : P (f x)=P x := by
  have hsum : (∑ y : a,(P (f y)).card)=∑ y : a,(P y).card :=
    Equiv.sum_comp (Equiv.ofBijective f hf) (fun y => (P y).card)
  have hc : (P (f x)).card=(P x).card := by
    by_contra hne
    have hlt : (P (f x)).card < (P x).card := lt_of_le_of_ne (Finset.card_le_card (hP x)) hne
    have h := Finset.sum_lt_sum (fun y (_ : y ∈ (Finset.univ : Finset a)) => Finset.card_le_card (hP y))
      ⟨x,Finset.mem_univ x,hlt⟩
    exact (ne_of_lt h) hsum
  exact Finset.eq_of_subset_of_card_le (hP x) hc.ge

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FinitePermutationSubsets
-- END Solutions.FinitePermutationSubsets

-- BEGIN Solutions.YoungLabelPredecessors
section p2mFlat_Solutions_YoungLabelPredecessors

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def partitionPredecessors (n : ℕ) (p : Nat.Partition (n+1)) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun q => YoungEdge (OAI.Saxl.partitionDiagram q) (OAI.Saxl.partitionDiagram p))

lemma mem_partitionPredecessors (n : ℕ) (p : Nat.Partition (n+1)) (q : Nat.Partition n) :
    q ∈ partitionPredecessors n p ↔ YoungEdge (OAI.Saxl.partitionDiagram q) (OAI.Saxl.partitionDiagram p) := by
  simp only [partitionPredecessors,Finset.mem_filter,Finset.mem_univ,true_and]

lemma youngSpechtLabel_predecessor_finset (n : ℕ)
    (ih : ∀ q : Nat.Partition n,youngSpechtLabel q=q) (p : Nat.Partition (n+1)) :
    partitionPredecessors n (youngSpechtLabel p)=partitionPredecessors n p := by
  apply finitePermutation_finset_eq youngSpechtLabel (youngSpechtLabel_bijective (n+1)) (partitionPredecessors n) _ p
  intro r q hq
  apply (mem_partitionPredecessors n r q).mpr
  apply youngSpechtLabel_predecessor_inclusion n ih r q
  exact (mem_partitionPredecessors n (youngSpechtLabel r) q).mp hq

lemma youngSpechtLabel_predecessor_iff (n : ℕ)
    (ih : ∀ q : Nat.Partition n,youngSpechtLabel q=q) (p : Nat.Partition (n+1)) (q : Nat.Partition n) :
    YoungEdge (OAI.Saxl.partitionDiagram q) (OAI.Saxl.partitionDiagram (youngSpechtLabel p)) ↔
      YoungEdge (OAI.Saxl.partitionDiagram q) (OAI.Saxl.partitionDiagram p) := by
  rw [← mem_partitionPredecessors,youngSpechtLabel_predecessor_finset n ih,mem_partitionPredecessors]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungLabelPredecessors
-- END Solutions.YoungLabelPredecessors

-- BEGIN Solutions.YoungCorners
section p2mFlat_Solutions_YoungCorners

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

def IsYoungCorner (lam : YoungDiagram) (c : ℕ×ℕ) : Prop :=
  c ∈ lam.cells ∧ ∀ b ∈ lam.cells,c ≤ b → b=c

lemma young_corner_above (lam : YoungDiagram) (a : ℕ×ℕ) (ha : a ∈ lam.cells) :
    ∃ c,IsYoungCorner lam c ∧ a ≤ c := by
  let s := lam.cells.filter (fun b => a ≤ b)
  have hs : s.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,le_rfl⟩⟩
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image s (fun b : ℕ×ℕ => b.1+b.2) hs
  have hc' := Finset.mem_filter.mp hc
  refine ⟨c,⟨hc'.1,?_⟩,hc'.2⟩
  intro b hb hcb
  have hbs : b ∈ s := Finset.mem_filter.mpr ⟨hb,hc'.2.trans hcb⟩
  have hsum := hmax b hbs
  have hr := hcb.1
  have ht := hcb.2
  apply Prod.ext <;> omega

def eraseYoungCorner (lam : YoungDiagram) (c : ℕ×ℕ) (hc : IsYoungCorner lam c) : YoungDiagram where
  cells := lam.cells.erase c
  isLowerSet := by
    intro b a hab hb
    have hb' := Finset.mem_erase.mp hb
    apply Finset.mem_erase.mpr
    refine ⟨?_,lam.isLowerSet hab hb'.2⟩
    intro he
    subst a
    exact hb'.1 (hc.2 b hb'.2 hab)

lemma eraseYoungCorner_edge (lam : YoungDiagram) (c : ℕ×ℕ) (hc : IsYoungCorner lam c) :
    YoungEdge (eraseYoungCorner lam c hc) lam := by
  refine ⟨Finset.erase_subset c lam.cells,?_⟩
  have he : lam.cells \ (eraseYoungCorner lam c hc).cells={c} := by
    ext b
    change b ∈ lam.cells \ lam.cells.erase c ↔ b ∈ ({c} : Finset (ℕ×ℕ))
    by_cases hb : b=c
    · subst b;simp [hc.1]
    · simp [hb]
  rw [he,Finset.card_singleton]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCorners
-- END Solutions.YoungCorners

-- BEGIN Solutions.YoungPredecessorGeometry
section p2mFlat_Solutions_YoungPredecessorGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma young_corner_eq_missing (lam mu : YoungDiagram)
    (hp : ∀ nu,YoungEdge nu lam → YoungEdge nu mu) (a : ℕ×ℕ)
    (ha : a ∈ lam.cells) (hna : a ∉ mu.cells) (c : ℕ×ℕ) (hc : IsYoungCorner lam c) : c=a := by
  by_contra hne
  apply hna
  have he := hp (eraseYoungCorner lam c hc) (eraseYoungCorner_edge lam c hc)
  apply he.1
  exact Finset.mem_erase.mpr ⟨Ne.symm hne,ha⟩

lemma young_missing_is_greatest (lam mu : YoungDiagram)
    (hp : ∀ nu,YoungEdge nu lam → YoungEdge nu mu) (a : ℕ×ℕ)
    (ha : a ∈ lam.cells) (hna : a ∉ mu.cells) :
    IsYoungCorner lam a ∧ (∀ c ∈ lam.cells,c ≤ a) ∧
      (∀ c ∈ lam.cells,c≠a → c ∈ mu.cells) := by
  have hca : IsYoungCorner lam a := by
    obtain ⟨c,hc,hac⟩ := young_corner_above lam a ha
    have he := young_corner_eq_missing lam mu hp a ha hna c hc
    exact he ▸ hc
  refine ⟨hca,?_,?_⟩
  · intro c hc
    obtain ⟨d,hd,hcd⟩ := young_corner_above lam c hc
    have he := young_corner_eq_missing lam mu hp a ha hna d hd
    exact he ▸ hcd
  · intro c hc hne
    have he := hp (eraseYoungCorner lam a hca) (eraseYoungCorner_edge lam a hca)
    exact he.1 (Finset.mem_erase.mpr ⟨hne,hc⟩)

lemma young_rectangle_card (lam : YoungDiagram) (a : ℕ×ℕ) (ha : a ∈ lam.cells)
    (hbound : ∀ c ∈ lam.cells,c ≤ a) : lam.cells.card=(a.1+1)*(a.2+1) := by
  have he : lam.cells=Finset.range (a.1+1) ×ˢ Finset.range (a.2+1) := by
    ext c
    simp only [Finset.mem_product,Finset.mem_range]
    constructor
    · intro hc
      have hr := (hbound c hc).1
      have ht := (hbound c hc).2
      exact ⟨by omega,by omega⟩
    · rintro ⟨hr,ht⟩
      apply lam.isLowerSet _ ha
      exact ⟨by omega,by omega⟩
  rw [he,Finset.card_product,Finset.card_range,Finset.card_range]

lemma young_two_point_geometry (lam mu : YoungDiagram) (a b : ℕ×ℕ)
    (ha : a ∈ lam.cells) (hb : b ∈ mu.cells) (hna : a ∉ mu.cells) (hnb : b ∉ lam.cells)
    (habound : ∀ c ∈ lam.cells,c ≤ a) (hbbound : ∀ c ∈ mu.cells,c ≤ b)
    (hdiffa : ∀ c ∈ lam.cells,c≠a → c ∈ mu.cells)
    (hdiffb : ∀ c ∈ mu.cells,c≠b → c ∈ lam.cells) (hrow : a.1 < b.1) :
    a=(0,1) ∧ b=(1,0) := by
  have hcol : b.2 < a.2 := by
    by_contra hh
    exact hna (mu.isLowerSet ⟨hrow.le,by omega⟩ hb)
  have ha0 : a.1=0 := by
    by_contra hh
    have hc : (0,a.2) ∈ lam.cells := lam.isLowerSet (show (0,a.2) ≤ a from ⟨Nat.zero_le _,le_rfl⟩) ha
    have hne : (0,a.2)≠a := by intro he;have hv := congrArg (fun c : ℕ×ℕ => c.1) he;omega
    have he := (hbbound _ (hdiffa _ hc hne)).2
    change a.2 ≤ b.2 at he
    omega
  have hb0 : b.2=0 := by
    by_contra hh
    have hc : (b.1,0) ∈ mu.cells := mu.isLowerSet (show (b.1,0) ≤ b from ⟨le_rfl,Nat.zero_le _⟩) hb
    have hne : (b.1,0)≠b := by intro he;have hv := congrArg (fun c : ℕ×ℕ => c.2) he;omega
    have he := (habound _ (hdiffb _ hc hne)).1
    change b.1 ≤ a.1 at he
    omega
  have ha1 : a.2=1 := by
    have hc : (0,a.2-1) ∈ lam.cells := lam.isLowerSet (show (0,a.2-1) ≤ a from ⟨Nat.zero_le _,Nat.sub_le _ _⟩) ha
    have hne : (0,a.2-1)≠a := by intro he;have hv := congrArg (fun c : ℕ×ℕ => c.2) he;omega
    have he := (hbbound _ (hdiffa _ hc hne)).2
    change a.2-1 ≤ b.2 at he
    omega
  have hb1 : b.1=1 := by
    have hc : (b.1-1,0) ∈ mu.cells := mu.isLowerSet (show (b.1-1,0) ≤ b from ⟨Nat.sub_le _ _,Nat.zero_le _⟩) hb
    have hne : (b.1-1,0)≠b := by intro he;have hv := congrArg (fun c : ℕ×ℕ => c.1) he;omega
    have he := (habound _ (hdiffb _ hc hne)).1
    change b.1-1 ≤ a.1 at he
    omega
  exact ⟨Prod.ext ha0 ha1,Prod.ext hb1 hb0⟩

lemma youngDiagram_eq_of_predecessors (lam mu : YoungDiagram) (hcard : lam.cells.card=mu.cells.card)
    (hn2 : lam.cells.card≠2) (hp : ∀ nu,YoungEdge nu lam ↔ YoungEdge nu mu) : lam=mu := by
  by_contra hne
  have hnsub : ¬lam.cells⊆mu.cells := by
    intro hsub
    apply hne
    apply YoungDiagram.ext
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hnsub' : ¬mu.cells⊆lam.cells := by
    intro hsub
    apply hne
    apply YoungDiagram.ext
    exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  obtain ⟨a,ha,hna⟩ := Finset.not_subset.mp hnsub
  obtain ⟨b,hb,hnb⟩ := Finset.not_subset.mp hnsub'
  obtain ⟨hca,habound,hdiffa⟩ := young_missing_is_greatest lam mu (fun nu => (hp nu).mp) a ha hna
  obtain ⟨hcb,hbbound,hdiffb⟩ := young_missing_is_greatest mu lam (fun nu => (hp nu).mpr) b hb hnb
  have hrowne : a.1≠b.1 := by
    intro he
    rcases le_total a.2 b.2 with hc|hc
    · exact hna (mu.isLowerSet ⟨he.le,hc⟩ hb)
    · exact hnb (lam.isLowerSet ⟨he.symm.le,hc⟩ ha)
  rcases lt_or_gt_of_ne hrowne with hr|hr
  · have he := (young_two_point_geometry lam mu a b ha hb hna hnb habound hbbound hdiffa hdiffb hr).1
    have hc := young_rectangle_card lam a ha habound
    rw [he] at hc
    exact hn2 (by norm_num at hc;exact hc)
  · have he := (young_two_point_geometry mu lam b a hb ha hnb hna hbbound habound hdiffb hdiffa hr).2
    have hc := young_rectangle_card lam a ha habound
    rw [he] at hc
    exact hn2 (by norm_num at hc;exact hc)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungPredecessorGeometry
-- END Solutions.YoungPredecessorGeometry

-- BEGIN Solutions.DiagramPartitions
section p2mFlat_Solutions_DiagramPartitions

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

def diagramPartitionAt (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) : Nat.Partition n where
  parts := lam.rowLens
  parts_pos := by
    intro i hi
    exact lam.pos_of_mem_rowLens i hi
  parts_sum := by
    rw [Multiset.sum_coe,← OAI.Saxl.card_eq_sum_rowLens]
    exact hn

lemma partitionDiagram_diagramPartitionAt (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) :
    OAI.Saxl.partitionDiagram (diagramPartitionAt lam n hn)=lam := by
  simp only [OAI.Saxl.partitionDiagram,diagramPartitionAt,Multiset.coe_sort,
    List.mergeSort_eq_self (· ≥ ·) lam.rowLens_sorted.pairwise]
  exact YoungDiagram.ofRowLens_to_rowLens_eq_self

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_DiagramPartitions
-- END Solutions.DiagramPartitions

-- BEGIN Solutions.YoungCoordinateAction
section p2mFlat_Solutions_YoungCoordinateAction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma basisPermutation_mulVec {a : Type} [Fintype a] [DecidableEq a] (p : a ≃ a) (x : a → ℂ) (U : a) :
    ((basisPermutationUnitary p : Op a)*ᵥx) U=x (p.symm U) := by
  simp only [Matrix.mulVec,dotProduct,basisPermutationUnitary_apply,← p.symm_apply_eq,
    ite_mul,one_mul,zero_mul]
  simp

lemma involutionReflectionMatrix_mulVec {a : Type} [Fintype a] [DecidableEq a]
    (p : a ≃ a) (c b : a → ℝ) (x : a → ℂ) (U : a) :
    (involutionReflectionMatrix p c b *ᵥ x) U=(c U:ℂ)*x U+(b U:ℂ)*x (p.symm U) := by
  simp only [involutionReflectionMatrix,Matrix.add_mulVec,← Matrix.mulVec_mulVec,Pi.add_apply,
    Matrix.mulVec_diagonal,basisPermutation_mulVec]

lemma youngEndToMatrix_mulVec (lam : YoungDiagram) (f : Module.End ℂ (V lam)) (x : V lam) :
    youngEndToMatrix lam f *ᵥ (fun U => x U)=(fun U => f x U) := by
  let e := Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam)
  have he : Matrix.toLinAlgEquiv' (youngEndToMatrix lam f)=e.conjAlgEquiv ℂ f := by
    simp only [youngEndToMatrix,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply]
    rfl
  have hx := congrArg (fun L : Module.End ℂ (SYT lam → ℂ) => L (e x)) he
  change youngEndToMatrix lam f *ᵥ (e x)=e (f (e.symm (e x))) at hx
  rw [e.symm_apply_apply] at hx
  exact hx

lemma sigma_coord {lam : YoungDiagram} (i : Adjacent lam.cells.card) (x : V lam) (T : SYT lam) :
    sigma lam i.val.val x T=(tableauCosine i T:ℂ)*x T+(tableauSine i T:ℂ)*x (tableauPartner i T) := by
  have he := congrFun (youngEndToMatrix_mulVec lam (sigma lam i.val.val) x) T
  rw [youngEndToMatrix_sigma] at he
  change (involutionReflectionMatrix (tableauPartnerEquiv i) (tableauCosine i) (tableauSine i) *ᵥ
    (fun U => x U)) T=_ at he
  rw [involutionReflectionMatrix_mulVec] at he
  exact he.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCoordinateAction
-- END Solutions.YoungCoordinateAction

-- BEGIN Solutions.SymmetricIntertwinerGeneration
section p2mFlat_Solutions_SymmetricIntertwinerGeneration

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26

lemma symmetricGroup_intertwines_of_adjacent {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (n : ℕ)
    (A : Representation ℂ (Equiv.Perm (Fin n)) V) (B : Representation ℂ (Equiv.Perm (Fin n)) W)
    (F : V →ₗ[ℂ] W)
    (hf : ∀ (i : Adjacent n) (x : V),F (A (adjacentPerm i) x)=B (adjacentPerm i) (F x))
    (g : Equiv.Perm (Fin n)) (x : V) : F (A g x)=B g (F x) := by
  let H : Submonoid (Equiv.Perm (Fin n)) :=
    {carrier := {g | ∀ x,F (A g x)=B g (F x)}
     one_mem' := by intro x;simp
     mul_mem' := by
      intro p q hp hq x
      simp only [Set.mem_setOf_eq,map_mul,Module.End.mul_apply] at *
      rw [hp,hq]}
  have htop : H=⊤ := by
    cases n with
    | zero =>
      apply top_unique
      intro g hg
      rw [show g=1 from Subsingleton.elim _ _]
      exact H.one_mem
    | succ n =>
      have hle : Submonoid.closure (Set.range (fun i : Fin n => Equiv.swap i.castSucc i.succ))≤H := by
        apply Submonoid.closure_le.mpr
        rintro g ⟨i,rfl⟩
        exact hf (plusAdjacent i)
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hle
      exact top_unique hle
  have hg : g ∈ H := by rw [htop];trivial
  exact hg x

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricIntertwinerGeneration
-- END Solutions.SymmetricIntertwinerGeneration

-- BEGIN Solutions.YoungRowDiagrams
section p2mFlat_Solutions_YoungRowDiagrams

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngDiagram_row_zero (lam : YoungDiagram) (hh : lam.colLen 0≤1) (c : ℕ×ℕ) (hc : c ∈ lam.cells) :
    c.1=0 := by
  have hm : (c.1,0) ∈ lam.cells := lam.isLowerSet (show (c.1,0) ≤ c from ⟨le_rfl,Nat.zero_le _⟩) hc
  have hl := YoungDiagram.mem_iff_lt_colLen.mp hm
  omega

lemma youngDiagram_eq_of_one_row (lam mu : YoungDiagram) (hl : lam.colLen 0≤1) (hm : mu.colLen 0≤1)
    (hcard : lam.cells.card=mu.cells.card) : lam=mu := by
  apply YoungDiagram.ext
  by_cases hsub : lam.cells⊆mu.cells
  · exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  · obtain ⟨a,ha,hna⟩ := Finset.not_subset.mp hsub
    have har := youngDiagram_row_zero lam hl a ha
    have hback : mu.cells⊆lam.cells := by
      intro b hb
      have hbr := youngDiagram_row_zero mu hm b hb
      rcases le_total b.2 a.2 with hcol|hcol
      · exact lam.isLowerSet ⟨by rw [hbr,har],hcol⟩ ha
      · exact False.elim (hna (mu.isLowerSet ⟨by rw [har,hbr],hcol⟩ hb))
    exact (Finset.eq_of_subset_of_card_le hback hcard.le).symm

lemma young_one_row_sigma (lam : YoungDiagram) (hh : lam.colLen 0≤1)
    (i : Adjacent lam.cells.card) (x : V lam) : sigma lam i.val.val x=x := by
  ext T
  have h0 := youngDiagram_row_zero lam hh (T.val.val i.val) ((tableauCellsFunction T i.val).property)
  have h1 := youngDiagram_row_zero lam hh (T.val.val (nextPosition i)) ((tableauCellsFunction T (nextPosition i)).property)
  have hr : (T.val.val i.val).1=(T.val.val (nextPosition i)).1 := h0.trans h1.symm
  have hc : tableauCosine i T=1 := by
    simp only [tableauCosine,tableauContentDifference,tableau_adjacent_row_content T.val i hr,Int.cast_one,inv_one]
  have hb : tableauSine i T=0 := tableauSine_of_not_canSwap i T (by intro h;exact h.1 hr)
  rw [sigma_coord,hc,hb,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero]

def youngRowFunctional (lam : YoungDiagram) (n : ℕ) : V lam →ₗ[ℂ] OAI.Saxl.WordSpace n 1 where
  toFun x := fun _ => x (rowStandardTableau lam)
  map_add' x y := rfl
  map_smul' z x := rfl

lemma young_one_row_word_intertwines (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n)
    (hh : lam.colLen 0≤1) (g : Equiv.Perm (Fin n)) (x : V lam) :
    youngRowFunctional lam n (youngRepresentationAt lam n hn g x)=
      OAI.Saxl.wordRep n 1 g (youngRowFunctional lam n x) := by
  apply symmetricGroup_intertwines_of_adjacent n (youngRepresentationAt lam n hn) (OAI.Saxl.wordRep n 1)
    (youngRowFunctional lam n) _ g x
  intro i y
  rw [youngRepresentationAt_adjacent]
  have he := young_one_row_sigma lam hh (castAdjacent hn.symm i) y
  change sigma lam i.val.val y=y at he
  rw [he]
  rfl

def youngRowWordIntertwiner (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) (hh : lam.colLen 0≤1) :
    Representation.IntertwiningMap (youngRepresentationAt lam n hn) (OAI.Saxl.wordRep n 1) :=
  {toLinearMap := youngRowFunctional lam n
   isIntertwining' g := by
    apply LinearMap.ext
    intro x
    exact young_one_row_word_intertwines lam n hn hh g x}

lemma youngRowWordIntertwiner_ne_zero (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) (hh : lam.colLen 0≤1) :
    youngRowWordIntertwiner lam n hn hh≠0 := by
  intro he
  have hz := congrArg (fun f : Representation.IntertwiningMap (youngRepresentationAt lam n hn)
      (OAI.Saxl.wordRep n 1) => f (vT (rowStandardTableau lam)) (fun _ => 0)) he
  change vT (rowStandardTableau lam) (rowStandardTableau lam)=0 at hz
  have h10 : (1:ℂ)=0 := by simpa only [vT,Finsupp.single_eq_same] using hz
  exact one_ne_zero h10

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungRowDiagrams
-- END Solutions.YoungRowDiagrams

-- BEGIN Solutions.YoungRowLabel
section p2mFlat_Solutions_YoungRowLabel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngSpechtLabel_one_row {n : ℕ} (p : Nat.Partition n)
    (hp : (OAI.Saxl.partitionDiagram p).colLen 0≤1) : youngSpechtLabel p=p := by
  let lam := OAI.Saxl.partitionDiagram p
  let hn := OAI.Saxl.partitionDiagram_card p
  let F := youngRowWordIntertwiner lam n hn hp
  have hF := youngRowWordIntertwiner_ne_zero lam n hn hp
  let G := F.comp (youngSpechtEquiv p).symm.toIntertwiningMap
  have hG : G≠0 := intertwiner_precompose_equiv_ne_zero F hF (youngSpechtEquiv p).symm
  have hh := OAI.Saxl.specht_rows_of_hom (OAI.Saxl.partitionTableau (youngSpechtLabel p)) G hG
  apply partitionDiagram_injective
  exact youngDiagram_eq_of_one_row _ _ hh hp
    ((OAI.Saxl.partitionDiagram_card _).trans (OAI.Saxl.partitionDiagram_card p).symm)

lemma indiscrete_diagram_one_row (n : ℕ) (hn : n≠0) :
    (OAI.Saxl.partitionDiagram (Nat.Partition.indiscrete n)).colLen 0≤1 := by
  have he : (OAI.Saxl.partitionDiagram (Nat.Partition.indiscrete n)).rowLens=[n] := by
    rw [OAI.Saxl.partitionDiagram_rowLens,Nat.Partition.indiscrete_parts hn]
    exact Multiset.sort_singleton _ _
  have hl := congrArg List.length he
  simpa only [YoungDiagram.length_rowLens,List.length_singleton] using hl.le

lemma youngSpechtLabel_indiscrete (n : ℕ) :
    youngSpechtLabel (Nat.Partition.indiscrete n)=Nat.Partition.indiscrete n := by
  by_cases hn : n=0
  · subst n;exact Subsingleton.elim _ _
  · exact youngSpechtLabel_one_row _ (indiscrete_diagram_one_row n hn)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungRowLabel
-- END Solutions.YoungRowLabel

-- BEGIN Solutions.FinitePermutationTwo
section p2mFlat_Solutions_FinitePermutationTwo

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

lemma finitePermutation_eq_id_of_card_le_two {a : Type*} [Fintype a]
    (hc : Fintype.card a≤2) (f : a → a) (hf : Function.Injective f) (z : a) (hz : f z=z) :
    ∀ x,f x=x := by
  classical
  intro x
  by_cases hx : x=z
  · subst x;exact hz
  by_contra hne
  have hfz : f x≠z := by
    intro he
    exact hx (hf (he.trans hz.symm))
  have hs : ({z,x,f x} : Finset a).card=3 := by
    simp [Ne.symm hx,Ne.symm hfz,Ne.symm hne]
  have hh : ({z,x,f x} : Finset a).card≤Fintype.card a := Finset.card_le_univ _
  omega

lemma partition_two_card_le : Fintype.card (Nat.Partition 2)≤2 := by
  have he := Fintype.card_le_of_surjective (Nat.Partition.ofComposition 2) Nat.Partition.ofComposition_surj
  rw [composition_card] at he
  exact he

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FinitePermutationTwo
-- END Solutions.FinitePermutationTwo

-- BEGIN Solutions.YoungLabelAlignment
section p2mFlat_Solutions_YoungLabelAlignment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngSpechtLabel_all_predecessors (n : ℕ)
    (ih : ∀ q : Nat.Partition n,youngSpechtLabel q=q) (p : Nat.Partition (n+1)) (nu : YoungDiagram) :
    YoungEdge nu (OAI.Saxl.partitionDiagram (youngSpechtLabel p)) ↔ YoungEdge nu (OAI.Saxl.partitionDiagram p) := by
  constructor
  · intro h
    have hn : nu.cells.card=n := by
      have he := youngEdge_card h
      have hc : (OAI.Saxl.partitionDiagram (youngSpechtLabel p)).cells.card=n+1 :=
        OAI.Saxl.partitionDiagram_card (youngSpechtLabel p)
      omega
    let q := diagramPartitionAt nu n hn
    have hq : OAI.Saxl.partitionDiagram q=nu := partitionDiagram_diagramPartitionAt nu n hn
    have he := youngSpechtLabel_predecessor_iff n ih p q
    rw [hq] at he
    exact he.mp h
  · intro h
    have hn : nu.cells.card=n := by
      have he := youngEdge_card h
      have hc : (OAI.Saxl.partitionDiagram p).cells.card=n+1 := OAI.Saxl.partitionDiagram_card p
      omega
    let q := diagramPartitionAt nu n hn
    have hq : OAI.Saxl.partitionDiagram q=nu := partitionDiagram_diagramPartitionAt nu n hn
    have he := youngSpechtLabel_predecessor_iff n ih p q
    rw [hq] at he
    exact he.mpr h

lemma youngSpechtLabel_eq_of_previous (n : ℕ)
    (ih : ∀ q : Nat.Partition n,youngSpechtLabel q=q) (hn2 : n+1≠2) (p : Nat.Partition (n+1)) :
    youngSpechtLabel p=p := by
  apply partitionDiagram_injective
  apply youngDiagram_eq_of_predecessors
  · exact (OAI.Saxl.partitionDiagram_card _).trans (OAI.Saxl.partitionDiagram_card p).symm
  · simpa only [OAI.Saxl.partitionDiagram_card] using hn2
  · exact youngSpechtLabel_all_predecessors n ih p

lemma youngSpechtLabel_two (p : Nat.Partition 2) : youngSpechtLabel p=p :=
  finitePermutation_eq_id_of_card_le_two partition_two_card_le youngSpechtLabel youngSpechtLabel_injective
    (Nat.Partition.indiscrete 2) (youngSpechtLabel_indiscrete 2) p

lemma youngSpechtLabel_eq (n : ℕ) : ∀ p : Nat.Partition n,youngSpechtLabel p=p := by
  induction n with
  | zero => intro p;exact Subsingleton.elim _ _
  | succ n ih =>
    intro p
    by_cases hn : n+1=2
    · have hn' : n=1 := by omega
      subst n
      exact youngSpechtLabel_two p
    · exact youngSpechtLabel_eq_of_previous n ih hn p

def youngSpechtEquivSameShape {n : ℕ} (p : Nat.Partition n) :
    (partitionYoungRep p).Equiv (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau p)) :=
  Eq.ndrec (motive := fun q : Nat.Partition n =>
    Representation.Equiv (partitionYoungRep p) (OAI.Saxl.spechtRep (OAI.Saxl.partitionTableau q)))
    (youngSpechtEquiv p) (youngSpechtLabel_eq n p)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungLabelAlignment
-- END Solutions.YoungLabelAlignment

-- BEGIN Solutions.YoungSpechtAllShapes
section p2mFlat_Solutions_YoungSpechtAllShapes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel

open GTAlternating.Bases

def youngSpechtAnyEquiv (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) (t : OAI.Saxl.Tableau n lam) :
    Representation.Equiv (youngRepresentationAt lam n hn) (OAI.Saxl.spechtRep t) := by
  let p := diagramPartitionAt lam n hn
  have E : ∀ (h : (OAI.Saxl.partitionDiagram p).cells.card=n)
      (s : OAI.Saxl.Tableau n (OAI.Saxl.partitionDiagram p)),
      Representation.Equiv (youngRepresentationAt (OAI.Saxl.partitionDiagram p) n h) (OAI.Saxl.spechtRep s) := by
    intro h s
    exact (youngSpechtEquivSameShape p).trans (saxl_spechtTableauEquiv (OAI.Saxl.partitionTableau p) s)
  have E' := Eq.ndrec (motive := fun D : YoungDiagram =>
    ∀ (h : D.cells.card=n) (s : OAI.Saxl.Tableau n D),
      Representation.Equiv (youngRepresentationAt D n h) (OAI.Saxl.spechtRep s)) E
        (partitionDiagram_diagramPartitionAt lam n hn)
  exact E' hn t

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungSpechtAllShapes
-- END Solutions.YoungSpechtAllShapes

-- BEGIN Solutions.QuantumSpechtYoung
section p2mFlat_Solutions_QuantumSpechtYoung

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open GTAlternating.Bases

def quantumSpechtYoungEquiv {n : ℕ} (lam : Shape n) :
    Representation.Equiv (quantumSpechtRep lam) (youngRepresentationAt lam.val n lam.property.1) :=
  (quantumSpechtSaxlEquiv lam).trans
    (youngSpechtAnyEquiv lam.val n lam.property.1 (quantumSpechtTableau lam)).symm

lemma spechtDim_eq_card_standardTableaux {n : ℕ} (lam : Shape n) :
    spechtDim lam=Fintype.card (SYT lam.val) := by
  change Module.finrank ℂ (QAlgorithms.Schur.spechtSpace lam)=_
  rw [(quantumSpechtYoungEquiv lam).toLinearEquiv.finrank_eq]
  exact Module.finrank_finsupp_self ℂ

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_QuantumSpechtYoung
-- END Solutions.QuantumSpechtYoung

-- BEGIN Solutions.YoungHookDimension
section p2mFlat_Solutions_YoungHookDimension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev HookTableaux (lam : YoungDiagram) :=
  {t : Fin lam.card → {c : ℕ×ℕ // c∈lam.cells} //
    QAlgorithms.Papers.Independent.Dependency50.P31.IsTableau lam (fun i => (t i).val)}

lemma hookTableau_index_le (lam : YoungDiagram) (T : HookTableaux lam) (i j : Fin lam.card)
    (h : (T.val i).val ≤ (T.val j).val) : i ≤ j := by
  let c : ℕ×ℕ := ((T.val i).val.1,(T.val j).val.2)
  have hc : c∈lam.cells := lam.isLowerSet (show c ≤ (T.val j).val from ⟨h.1,le_rfl⟩) (T.val j).property
  have himage := T.property.2.1
  obtain ⟨k,hk,he⟩ := Finset.mem_image.mp (himage.symm ▸ hc)
  have hik : i ≤ k := by
    rcases lt_or_eq_of_le h.2 with hil|hie
    · apply le_of_lt
      apply T.property.2.2.1 i k
      · exact (congrArg (fun p : ℕ×ℕ => p.1) he).symm
      · simpa only [he] using hil
    · have hit : (T.val i).val=(T.val k).val := by
        rw [he]
        exact Prod.ext rfl hie
      exact le_of_eq (T.property.1 hit)
  have hkj : k ≤ j := by
    rcases lt_or_eq_of_le h.1 with hkj|hke
    · apply le_of_lt
      apply T.property.2.2.2 k j
      · have hcoord : (T.val k).val.2=c.2 := congrArg (fun p : ℕ×ℕ => p.2) he
        exact hcoord
      · simpa only [he] using hkj
    · have hkt : (T.val k).val=(T.val j).val := by
        rw [he]
        exact Prod.ext hke rfl
      exact le_of_eq (T.property.1 hkt)
  exact hik.trans hkj

def hookToYoungTableau (lam : YoungDiagram) (T : HookTableaux lam) : YoungTableau lam.cells.card :=
  ⟨fun i => (T.val i).val,T.property.1,by
    intro m hm b a hab hb
    obtain ⟨i,hi,he⟩ := hb
    change (T.val i).val=b at he
    have ha : a∈lam.cells := lam.isLowerSet hab (he ▸ (T.val i).property)
    obtain ⟨j,hj,hja⟩ := Finset.mem_image.mp (T.property.2.1.symm ▸ ha)
    refine ⟨j,?_,hja⟩
    have hji := hookTableau_index_le lam T j i (by rw [hja,he];exact hab)
    exact lt_of_le_of_lt hji hi⟩

def hookToSYT (lam : YoungDiagram) (T : HookTableaux lam) : SYT lam :=
  ⟨hookToYoungTableau lam T,by apply YoungDiagram.ext;exact T.property.2.1⟩

def sytToHook (lam : YoungDiagram) (T : SYT lam) : HookTableaux lam :=
  ⟨tableauCellsFunction T,by
    refine ⟨T.val.property.1,?_,?_,?_⟩
    · exact congrArg YoungDiagram.cells T.property
    · intro i j hr hc
      apply tableau_box_lt_index T.val i j
      have hgrid : T.val.val i ≤ T.val.val j := ⟨hr.le,hc.le⟩
      apply lt_of_le_of_ne hgrid
      intro he
      exact (ne_of_lt hc) (congrArg Prod.snd he)
    · intro i j hc hr
      apply tableau_box_lt_index T.val i j
      have hgrid : T.val.val i ≤ T.val.val j := ⟨hr.le,hc.le⟩
      apply lt_of_le_of_ne hgrid
      intro he
      exact (ne_of_lt hr) (congrArg Prod.fst he)⟩

def hookTableauxEquiv (lam : YoungDiagram) : HookTableaux lam ≃ SYT lam where
  toFun := hookToSYT lam
  invFun := sytToHook lam
  left_inv T := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl
  right_inv T := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

lemma standardTableaux_card_hook (lam : YoungDiagram) :
    Fintype.card (SYT lam)=QAlgorithms.Papers.Independent.Next46.P26.tableauCount lam :=
  (Fintype.card_congr (hookTableauxEquiv lam)).symm

lemma standardTableaux_hookLengthFormula (lam : YoungDiagram) :
    (Fintype.card (SYT lam):ℚ)=(lam.cells.card.factorial:ℚ)/
      QAlgorithms.Papers.Independent.Next46.P26.hookProduct lam := by
  rw [standardTableaux_card_hook]
  exact QAlgorithms.Papers.Independent.Next46.P26.hookLengthFormula lam

lemma spechtDim_hookLengthFormula {n : ℕ} (lam : Shape n) :
    (spechtDim lam:ℚ)=(n.factorial:ℚ)/
      QAlgorithms.Papers.Independent.Next46.P26.hookProduct lam.val := by
  rw [spechtDim_eq_card_standardTableaux,standardTableaux_hookLengthFormula]
  have hn : lam.val.cells.card=n := lam.property.1
  rw [hn]

def naturalHookProduct (lam : YoungDiagram) : ℕ :=
  ∏ z ∈ lam.cells,QAlgorithms.Papers.Independent.Next46.P26.hook lam z

lemma hookProduct_eq_natural (lam : YoungDiagram) :
    QAlgorithms.Papers.Independent.Next46.P26.hookProduct lam=(naturalHookProduct lam:ℚ) := by
  simp only [QAlgorithms.Papers.Independent.Next46.P26.hookProduct,naturalHookProduct,Nat.cast_prod]

lemma naturalHookProduct_pos (lam : YoungDiagram) : 0 < naturalHookProduct lam := by
  apply Finset.prod_pos
  intro z hz
  change 0 < 1+_+_
  omega

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungHookDimension
-- END Solutions.YoungHookDimension















-- BEGIN Solutions.GateColumns
section p2mFlat_Solutions_GateColumns

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def basisColumn {a : Type} [DecidableEq a] (i : a) : a → ℂ :=
  fun j => if j=i then 1 else 0

lemma matrix_mulVec_basisColumn {a b : Type} [Fintype a] [DecidableEq a]
    (A : Matrix b a ℂ) (j : a) : A*ᵥbasisColumn j=(fun i => A i j) := by
  funext i
  simp [Matrix.mulVec,dotProduct,basisColumn]

lemma inclusionMatrix_mulVec_basisColumn {a b : Type} [Fintype a] [DecidableEq a]
    [DecidableEq b] (e : a ↪ b) (j : a) :
    inclusionMatrix e*ᵥbasisColumn j=basisColumn (e j) := by
  rw [matrix_mulVec_basisColumn]
  funext i
  simp [inclusionMatrix,basisColumn,eq_comm]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_GateColumns
-- END Solutions.GateColumns



-- BEGIN Solutions.CleanCircuitSemantics
section p2mFlat_Solutions_CleanCircuitSemantics

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def prefixEmbedding (n s : ℕ) : Fin n ↪ Fin (n+s) where
  toFun i := i.castAdd s
  inj' i j h := Fin.ext (congrArg (fun z : Fin (n+s) => z.val) h)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CleanCircuitSemantics
-- END Solutions.CleanCircuitSemantics




-- BEGIN Solutions.TwoLevelElimination
section p2mFlat_Solutions_TwoLevelElimination

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable (a : Type) [Fintype a] [DecidableEq a]

structure TwoLevelFactor where
  first : a
  second : a
  distinct : first≠second
  block : Matrix.unitaryGroup Bool ℂ

variable {a}

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TwoLevelElimination
-- END Solutions.TwoLevelElimination




-- BEGIN Solutions.LiftWireIsometries
section p2mFlat_Solutions_LiftWireIsometries

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma matrix_mul_inclusion {a b c : Type} [Fintype b] [DecidableEq b]
    (A : Matrix a b ℂ) (e : c ↪ b) : A*inclusionMatrix e=A.submatrix id e := by
  ext i j
  simp [Matrix.mul_apply,inclusionMatrix,Matrix.submatrix_apply]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_LiftWireIsometries
-- END Solutions.LiftWireIsometries






-- BEGIN Solutions.TwoLevelReindex
section p2mFlat_Solutions_TwoLevelReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def TwoLevelFactor.reindex {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (e : a ≃ b) (f : TwoLevelFactor a) : TwoLevelFactor b :=
  ⟨e f.first,e f.second,fun h => f.distinct (e.injective h),f.block⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TwoLevelReindex
-- END Solutions.TwoLevelReindex








-- BEGIN Solutions.HookGridColumnOrder
section p2mFlat_Solutions_HookGridColumnOrder

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma cellCode_bound {B : ℕ} (c : HookGrid B) : cellCode c < B*B := by
  exact (finProdFinEquiv (c.2,c.1)).isLt

lemma cellCode_codeCell {B : ℕ} (i : Fin (B*B)) : cellCode (codeCell i)=i.val := by
  change (finProdFinEquiv (finProdFinEquiv.symm i)).val=i.val
  rw [Equiv.apply_symm_apply]

lemma codeCell_cellCode {B : ℕ} (c : HookGrid B) : codeCell ⟨cellCode c,cellCode_bound c⟩=c := by
  change ((finProdFinEquiv.symm (finProdFinEquiv (c.2,c.1))).2,
    (finProdFinEquiv.symm (finProdFinEquiv (c.2,c.1))).1)=c
  rw [Equiv.symm_apply_apply]

lemma cellCode_injective (B : ℕ) : Function.Injective (@cellCode B) := by
  intro c d he
  have hh : (⟨cellCode c,cellCode_bound c⟩ : Fin (B*B))=⟨cellCode d,cellCode_bound d⟩:=Fin.ext he
  have hv:=congrArg codeCell hh
  simpa only [codeCell_cellCode] using hv

lemma cellCode_mono {B : ℕ} {a b : HookGrid B} (h : a ≤ b) : cellCode a ≤ cellCode b := by
  change a.1.val+B*a.2.val ≤ b.1.val+B*b.2.val
  exact Nat.add_le_add h.1 (Nat.mul_le_mul_left B h.2)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookGridColumnOrder
-- END Solutions.HookGridColumnOrder


-- BEGIN Solutions.BoundedIncreasingIteration
section p2mFlat_Solutions_BoundedIncreasingIteration

set_option autoImplicit false
namespace RandomDimReduction.Channel

/-  An iteration that stays fixed or increases a bounded integer potential
must reach a fixed point within the common potential bound. -/
lemma iterate_fixed_of_bounded_increase {X : Type} (f : X → X) (potential : X → ℕ) (M : ℕ)
    (hbound : ∀ x,potential x < M)
    (hstep : ∀ x,f x=x ∨ potential (f x)=potential x+1) (x : X) :
    f ((f^[M]) x)=(f^[M]) x := by
  have hg : ∀ n : ℕ,f ((f^[n]) x)≠(f^[n]) x → n ≤ potential ((f^[n]) x) := by
    intro n
    induction n with
    | zero=>intro _;exact Nat.zero_le _
    | succ n ih=>
      intro hn
      have hp : f ((f^[n]) x)≠(f^[n]) x := by
        intro he
        have hi : (f^[n+1]) x=(f^[n]) x:=by rw [Function.iterate_succ_apply',he]
        exact hn (by rw [hi,he])
      have hprev:=ih hp
      have hinc : potential (f ((f^[n]) x))=potential ((f^[n]) x)+1:=
        (hstep ((f^[n]) x)).resolve_left hp
      rw [Function.iterate_succ_apply',hinc]
      omega
  by_contra hh
  have hlo:=hg M hh
  have hhi:=hbound ((f^[M]) x)
  omega

end RandomDimReduction.Channel
end p2mFlat_Solutions_BoundedIncreasingIteration
-- END Solutions.BoundedIncreasingIteration

-- BEGIN Solutions.HookContentJTMoves
section p2mFlat_Solutions_HookContentJTMoves

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma rightCell_spec {B : ℕ} {c d : HookGrid B} (he : rightCell c=some d) :
    d.1=c.1 ∧ d.2.val=c.2.val+1 := by
  unfold rightCell at he
  split_ifs at he with h
  · have hd:=Option.some.inj he
    cases hd
    exact ⟨rfl,rfl⟩

lemma downCell_spec {B : ℕ} {c d : HookGrid B} (he : downCell c=some d) :
    d.1.val=c.1.val+1 ∧ d.2=c.2 := by
  unfold downCell at he
  split_ifs at he with h
  · have hd:=Option.some.inj he
    cases hd
    exact ⟨rfl,rfl⟩

/-  The completed step either stops or performs one of the source's two
local moves. This elementary relation omits the branching inequalities. -/
def cellRank {B : ℕ} (state : JTState B) : ℕ:=state.2.1.val+state.2.2.val

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentJTMoves
-- END Solutions.HookContentJTMoves

-- BEGIN Solutions.HookContentShiftedEntries
section p2mFlat_Solutions_HookContentShiftedEntries

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma rightCell_ne {B : ℕ} {c d : HookGrid B} (hd : rightCell c=some d) : c≠d := by
  intro he
  have hh:=rightCell_spec hd
  have hv:=congrArg (fun z : HookGrid B=>z.2.val) he
  omega
lemma downCell_ne {B : ℕ} {c d : HookGrid B} (hd : downCell c=some d) : c≠d := by
  intro he
  have hh:=downCell_spec hd
  have hv:=congrArg (fun z : HookGrid B=>z.1.val) he
  omega

/-  After adding cell contents, ordinary entries undergo an unmodified
jeu-de-taquin slide. Only the moving special entry changes its shifted value. -/
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentShiftedEntries
-- END Solutions.HookContentShiftedEntries

-- BEGIN Solutions.HoleTableauGeometry
section p2mFlat_Solutions_HoleTableauGeometry

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Order-convex cell regions include all skew Young diagrams. -/
def RegionConvex {B : ℕ} (P : Set (HookGrid B)) : Prop :=
  ∀ a b z : HookGrid B,a∈P → b∈P → a ≤ z → z ≤ b → z∈P

/-  Shifted tableaux are strict along rows and weak along columns. A hole
is excluded from both ends of every comparison. -/
def HoleOrdered {B : ℕ} (P : Set (HookGrid B)) (A : Filling B) (hole : HookGrid B) : Prop :=
  (∀ a b : HookGrid B,a∈P → b∈P → a≠hole → b≠hole → a.1=b.1 → a.2.val < b.2.val → A a < A b) ∧
  (∀ a b : HookGrid B,a∈P → b∈P → a≠hole → b≠hole → a.2=b.2 → a.1.val < b.1.val → A a ≤ A b)

lemma holeOrdered_row_le {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {hole : HookGrid B}
    (h : HoleOrdered P A hole) {a b : HookGrid B} (ha : a∈P) (hb : b∈P) (han : a≠hole) (hbn : b≠hole)
    (hr : a.1=b.1) (hc : a.2.val ≤ b.2.val) : A a ≤ A b := by
  by_cases he : a.2=b.2
  · have hh : a=b:=Prod.ext hr he
    rw [hh]
  · have hlt : a.2.val < b.2.val:=lt_of_le_of_ne hc (fun hh=>he (Fin.ext hh))
    exact (h.1 a b ha hb han hbn hr hlt).le

lemma holeOrdered_col_le {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {hole : HookGrid B}
    (h : HoleOrdered P A hole) {a b : HookGrid B} (ha : a∈P) (hb : b∈P) (han : a≠hole) (hbn : b≠hole)
    (hc : a.2=b.2) (hr : a.1.val ≤ b.1.val) : A a ≤ A b := by
  by_cases he : a.1=b.1
  · have hh : a=b:=Prod.ext he hc
    rw [hh]
  · have hlt : a.1.val < b.1.val:=lt_of_le_of_ne hr (fun hh=>he (Fin.ext hh))
    exact h.2 a b ha hb han hbn hc hlt

/-  The right neighbor's value is below every cell beneath the hole when
it was the selected smaller neighbor. -/
lemma rightSlide_below {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : rightCell c=some d)
    (hchoice : ∀ e : HookGrid B,downCell c=some e → e∈P → A d ≤ A e)
    (b : HookGrid B) (hb : b∈P) (hcol : c.2=b.2) (hrow : c.1.val < b.1.val) : A d ≤ A b := by
  let e : HookGrid B:=(⟨c.1.val+1,by have hbb:=b.1.isLt;omega⟩,c.2)
  have hce : c ≤ e:=⟨by change c.1.val ≤ c.1.val+1;omega,le_rfl⟩
  have heb : e ≤ b:=⟨by change c.1.val+1 ≤ b.1.val;omega,hcol.le⟩
  have heP : e∈P:=hP c b e hc hb hce heb
  have hed : downCell c=some e := by
    unfold downCell
    rw [dif_pos (by have hbb:=b.1.isLt;omega)]
  have hen : e≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.1.val) hh;dsimp only [e] at hv;omega
  have hbn : b≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.1.val) hh;omega
  exact (hchoice e hed heP).trans (holeOrdered_col_le ho heP hb hen hbn hcol heb.1)

/-  Every cell above the hole is below the right neighbor's value. -/
lemma rightSlide_above {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : rightCell c=some d)
    (a : HookGrid B) (ha : a∈P) (hcol : a.2=c.2) (hrow : a.1.val < c.1.val) : A a ≤ A d := by
  obtain ⟨hdr,hdc⟩:=rightCell_spec hd
  let e : HookGrid B:=(a.1,d.2)
  have hae : a ≤ e:=⟨le_rfl,by change a.2.val ≤ d.2.val;have hh:=congrArg Fin.val hcol;omega⟩
  have hed : e ≤ d:=⟨by change a.1.val ≤ d.1.val;have hh:=congrArg Fin.val hdr;omega,le_rfl⟩
  have heP : e∈P:=hP a d e ha hdp hae hed
  have han : a≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.1.val) hh;omega
  have hen : e≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.2.val) hh;dsimp only [e] at hv;omega
  have hdn : d≠c:=Ne.symm (rightCell_ne hd)
  have hrowae : a.2.val < e.2.val:=by dsimp only [e];have hh:=congrArg Fin.val hcol;omega
  exact (ho.1 a e ha heP han hen rfl hrowae).le.trans
    (holeOrdered_col_le ho heP hdp hen hdn rfl hed.1)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HoleTableauGeometry
-- END Solutions.HoleTableauGeometry

-- BEGIN Solutions.HookContentCellOrder
section p2mFlat_Solutions_HookContentCellOrder

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  The part of a diagram at or after a fixed position in column order. -/
lemma processedRegion_convex (B : ℕ) (nu : YoungDiagram) (k : ℕ) :
    RegionConvex (processedRegion B nu k) := by
  intro a b c ha hb hac hcb
  exact ⟨nu.up_left_mem hcb.1 hcb.2 hb.1,ha.2.trans (cellCode_mono hac)⟩

lemma processedRegion_present (B : ℕ) (nu : YoungDiagram) (k : ℕ) (c : HookGrid B)
    (hc : c∈processedRegion B nu k) : diagramHookGrid B nu c=true :=decide_eq_true hc.1

lemma processedRegion_upward (B : ℕ) (nu : YoungDiagram) (k : ℕ) (c : HookGrid B)
    (hc : c∈processedRegion B nu k) (d : HookGrid B) (hcd : c ≤ d) (hd : diagramHookGrid B nu d=true) :
    d∈processedRegion B nu k :=⟨of_decide_eq_true hd,hc.2.trans (cellCode_mono hcd)⟩

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentCellOrder
-- END Solutions.HookContentCellOrder

-- BEGIN Solutions.HoleTableauRightSlide
section p2mFlat_Solutions_HoleTableauRightSlide

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def holeSlide {B : ℕ} (A : Filling B) (c d : HookGrid B) (special : ℤ) : Filling B :=
  Function.update (Function.update A c (A d)) d special

lemma holeSlide_old {B : ℕ} (A : Filling B) (c d : HookGrid B) (special : ℤ) (hcd : c≠d) :
    holeSlide A c d special c=A d := by
  rw [holeSlide,Function.update_of_ne hcd,Function.update_self]
lemma holeSlide_other {B : ℕ} (A : Filling B) (c d : HookGrid B) (special : ℤ) (a : HookGrid B)
    (had : a≠d) (hac : a≠c) : holeSlide A c d special a=A a := by
  rw [holeSlide,Function.update_of_ne had,Function.update_of_ne hac]

/-  Sliding the right neighbor into a hole preserves all ordinary shifted
tableau comparisons; the new special value is excluded from these comparisons. -/
lemma rightSlide_holeOrdered {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : rightCell c=some d)
    (hchoice : ∀ e : HookGrid B,downCell c=some e → e∈P → A d ≤ A e) (special : ℤ) :
    HoleOrdered P (holeSlide A c d special) d := by
  have hcd:=rightCell_ne hd
  have hdn:=Ne.symm hcd
  obtain ⟨hdr,hdc⟩:=rightCell_spec hd
  constructor
  · intro a b ha hb han hbn hrow hcol
    by_cases hac : a=c
    · subst a
      by_cases hbc : b=c
      · subst b;exact (Nat.lt_irrefl _ hcol).elim
      rw [holeSlide_old A c d special hcd,holeSlide_other A c d special b hbn hbc]
      have hdb : d.2.val < b.2.val := by
        by_contra hh
        have hval : b.2.val=d.2.val:=by omega
        have heq : b=d:=Prod.ext (hrow.symm.trans hdr.symm) (Fin.ext hval)
        exact hbn heq
      exact ho.1 d b hdp hb hdn hbc (hdr.trans hrow) hdb
    · by_cases hbc : b=c
      · subst b
        rw [holeSlide_other A c d special a han hac,holeSlide_old A c d special hcd]
        exact ho.1 a d ha hdp hac hdn (hrow.trans hdr.symm) (by omega)
      · rw [holeSlide_other A c d special a han hac,holeSlide_other A c d special b hbn hbc]
        exact ho.1 a b ha hb hac hbc hrow hcol
  · intro a b ha hb han hbn hcol hrow
    by_cases hac : a=c
    · subst a
      by_cases hbc : b=c
      · subst b;exact (Nat.lt_irrefl _ hrow).elim
      rw [holeSlide_old A c d special hcd,holeSlide_other A c d special b hbn hbc]
      exact rightSlide_below hP ho hc hdp hd hchoice b hb hcol hrow
    · by_cases hbc : b=c
      · subst b
        rw [holeSlide_other A c d special a han hac,holeSlide_old A c d special hcd]
        exact rightSlide_above hP ho hc hdp hd a ha hcol hrow
      · rw [holeSlide_other A c d special a han hac,holeSlide_other A c d special b hbn hbc]
        exact ho.2 a b ha hb hac hbc hcol hrow

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HoleTableauRightSlide
-- END Solutions.HoleTableauRightSlide






-- BEGIN Solutions.IntertwinerHilbertSpace
section p2mFlat_Solutions_IntertwinerHilbertSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def vectorMatrixEquiv (a b : ℕ) : EuclideanSpace ℂ (Fin b × Fin a) ≃ₗ[ℂ] Matrix (Fin b) (Fin a) ℂ where
  toFun x i j := x (i,j)
  invFun T := WithLp.toLp 2 (fun ij => T ij.1 ij.2)
  left_inv x := by ext ⟨i,j⟩; rfl
  right_inv T := by ext i j; rfl
  map_add' x y := rfl
  map_smul' c x := rfl

def intertwinerVectors {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin b × Fin a)) where
  carrier x := ∀ g, vectorMatrixEquiv a b x * (rA g : Op (Fin a)) =
    (rB g : Op (Fin b)) * vectorMatrixEquiv a b x
  zero_mem' := by intro g; simp
  add_mem' hx hy := by intro g; simp only [map_add,Matrix.add_mul,Matrix.mul_add,hx g,hy g]
  smul_mem' c x hx := by intro g; simp only [map_smul,Matrix.smul_mul,Matrix.mul_smul,hx g]

def intertwinerVectorsToMap {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ) :
    intertwinerVectors rA rB →ₗ[ℂ] Representation.IntertwiningMap (matrixRepresentation rA) (matrixRepresentation rB) where
  toFun x := matrixIntertwiner rA rB (vectorMatrixEquiv a b x.val) x.property
  map_add' x y := by
    apply Representation.IntertwiningMap.toLinearMap_injective
    change Matrix.toEuclideanLin (vectorMatrixEquiv a b (x.val+y.val)) =
      Matrix.toEuclideanLin (vectorMatrixEquiv a b x.val) + Matrix.toEuclideanLin (vectorMatrixEquiv a b y.val)
    rw [map_add,map_add]
  map_smul' c x := by
    apply Representation.IntertwiningMap.toLinearMap_injective
    change Matrix.toEuclideanLin (vectorMatrixEquiv a b (c • x.val)) =
      c • Matrix.toEuclideanLin (vectorMatrixEquiv a b x.val)
    rw [map_smul,map_smul]

def intertwinerVectorsEquiv {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ) :
    intertwinerVectors rA rB ≃ₗ[ℂ] Representation.IntertwiningMap (matrixRepresentation rA) (matrixRepresentation rB) :=
  LinearEquiv.ofBijective (intertwinerVectorsToMap rA rB) (by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply (vectorMatrixEquiv a b).injective
      apply Matrix.toEuclideanLin.injective
      exact congrArg Representation.IntertwiningMap.toLinearMap hxy
    · intro T
      let M : Matrix (Fin b) (Fin a) ℂ := Matrix.toEuclideanLin.symm T.toLinearMap
      have hM (g : G) : M * (rA g : Op (Fin a)) = (rB g : Op (Fin b)) * M := by
        apply Matrix.toEuclideanLin.injective
        have hT := T.isIntertwining' g
        change T.toLinearMap ∘ₗ Matrix.toEuclideanLin (rA g : Op (Fin a)) =
          Matrix.toEuclideanLin (rB g : Op (Fin b)) ∘ₗ T.toLinearMap at hT
        simp only [Matrix.toEuclideanLin,Matrix.toLpLin_mul_same]
        change Matrix.toEuclideanLin M ∘ₗ Matrix.toEuclideanLin (rA g : Op (Fin a)) =
          Matrix.toEuclideanLin (rB g : Op (Fin b)) ∘ₗ Matrix.toEuclideanLin M
        simpa only [M,LinearEquiv.apply_symm_apply] using hT
      let x : intertwinerVectors rA rB := ⟨(vectorMatrixEquiv a b).symm M,by
        intro g
        rw [LinearEquiv.apply_symm_apply]
        exact hM g⟩
      refine ⟨x,?_⟩
      apply Representation.IntertwiningMap.toLinearMap_injective
      change Matrix.toEuclideanLin (vectorMatrixEquiv a b ((vectorMatrixEquiv a b).symm M)) = T.toLinearMap
      rw [LinearEquiv.apply_symm_apply]
      exact Matrix.toEuclideanLin.apply_symm_apply T.toLinearMap)

lemma frobenius_inner_trace {a b : ℕ} (x y : EuclideanSpace ℂ (Fin b × Fin a)) :
    ((vectorMatrixEquiv a b x)ᴴ * vectorMatrixEquiv a b y).trace = inner ℂ x y := by
  change (∑ i : Fin a, ∑ j : Fin b, star (x (j,i)) * y (j,i)) = inner ℂ x y
  rw [Finset.sum_comm]
  simp only [PiLp.inner_apply,RCLike.inner_apply',Fintype.sum_prod_type]
  rfl

lemma intertwiner_gram_scalar {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (hA : Irreducible rA) (x y : intertwinerVectors rA rB) :
    (vectorMatrixEquiv a b x.val)ᴴ * vectorMatrixEquiv a b y.val =
      (inner ℂ x y / (a : ℂ)) • (1 : Op (Fin a)) := by
  let X := vectorMatrixEquiv a b x.val
  let Y := vectorMatrixEquiv a b y.val
  have hc (g : G) : Xᴴ * Y * (rA g : Op (Fin a)) = (rA g : Op (Fin a)) * (Xᴴ * Y) := by
    rw [Matrix.mul_assoc,y.property g,← Matrix.mul_assoc,
      adjoint_intertwiner rA rB X x.property g,Matrix.mul_assoc]
  obtain ⟨c,hc⟩ := matrix_schur_scalar rA hA (Xᴴ*Y) hc
  have ht := congrArg Matrix.trace hc
  rw [Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin] at ht
  rw [show (Xᴴ * Y).trace = inner ℂ x y from frobenius_inner_trace x.val y.val] at ht
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hA.1)
  have hceq : c = inner ℂ x y / (a : ℂ) := by
    rw [ht]
    exact (mul_div_cancel_right₀ c ha).symm
  rw [hc,hceq]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_IntertwinerHilbertSpace
-- END Solutions.IntertwinerHilbertSpace

-- BEGIN Solutions.IntertwinerBasis
section p2mFlat_Solutions_IntertwinerBasis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev intertwinerMultiplicity {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ) :=
  Module.finrank ℂ (intertwinerVectors rA rB)

def intertwinerBasisMatrix {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (j : Fin (intertwinerMultiplicity rA rB)) : Matrix (Fin b) (Fin a) ℂ :=
  (Real.sqrt (a : ℝ) : ℂ) • vectorMatrixEquiv a b
    (stdOrthonormalBasis ℂ (intertwinerVectors rA rB) j).val

lemma intertwinerBasisMatrix_intertwines {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (j : Fin (intertwinerMultiplicity rA rB)) (g : G) :
    intertwinerBasisMatrix rA rB j * (rA g : Op (Fin a)) =
      (rB g : Op (Fin b)) * intertwinerBasisMatrix rA rB j := by
  unfold intertwinerBasisMatrix
  rw [Matrix.smul_mul,Matrix.mul_smul]
  congr 1
  exact (stdOrthonormalBasis ℂ (intertwinerVectors rA rB) j).property g

lemma sqrt_cast_gram (a : ℕ) :
    star (Real.sqrt (a : ℝ) : ℂ) * (Real.sqrt (a : ℝ) : ℂ) = (a : ℂ) := by
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg a),Complex.ofReal_natCast]

lemma intertwinerBasisMatrix_gram {G : Type} [Group G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ)
    (hA : Irreducible rA) (i j : Fin (intertwinerMultiplicity rA rB)) :
    (intertwinerBasisMatrix rA rB i)ᴴ * intertwinerBasisMatrix rA rB j =
      if i = j then 1 else 0 := by
  let b := stdOrthonormalBasis ℂ (intertwinerVectors rA rB)
  have h := intertwiner_gram_scalar rA rB hA (b i) (b j)
  unfold intertwinerBasisMatrix
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sqrt_cast_gram,h,smul_smul]
  have hi := (orthonormal_iff_ite.mp b.orthonormal) i j
  rw [hi]
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hA.1)
  by_cases hij : i = j
  · simp [hij,ha]
  · simp [hij]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_IntertwinerBasis
-- END Solutions.IntertwinerBasis

-- BEGIN Solutions.TensorAlgebra
section p2mFlat_Solutions_TensorAlgebra

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma tensor_one {a : Type} [DecidableEq a] (n : ℕ) :
    tensor n (1 : Op a) = 1 := by
  ext i j
  simp only [tensor, Matrix.one_apply, Finset.prod_boole]
  simp [funext_iff]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TensorAlgebra
-- END Solutions.TensorAlgebra

-- BEGIN Solutions.SchurPermutations
section p2mFlat_Solutions_SchurPermutations

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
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

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurPermutations
-- END Solutions.SchurPermutations

-- BEGIN Solutions.CharacterProjectors
section p2mFlat_Solutions_CharacterProjectors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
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
end
end p2mFlat_Solutions_CharacterProjectors
-- END Solutions.CharacterProjectors

-- BEGIN Solutions.SchurMultiplicityDimensions
section p2mFlat_Solutions_SchurMultiplicityDimensions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def oneRowDiagram (n : ℕ) : YoungDiagram where
  cells := (Finset.range n).image (fun j => (0,j))
  isLowerSet := by
    rintro a b hab hb
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    refine Finset.mem_image.mpr ⟨b.2,Finset.mem_range.mpr (hab.2.trans_lt (Finset.mem_range.mp hj)),?_⟩
    exact Prod.ext (Nat.eq_zero_of_le_zero hab.1).symm rfl

lemma oneRow_colLen_le_one (n : ℕ) : (oneRowDiagram n).colLen 0 ≤ 1 := by
  rw [YoungDiagram.colLen_eq_card]
  have hs : (oneRowDiagram n).col 0 ⊆ {(0,0)} := by
    intro p hp
    have hh := YoungDiagram.mem_col_iff.mp hp
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hh.1
    subst p
    have hj0 : j = 0 := hh.2
    simp [hj0]
  simpa using Finset.card_le_card hs

lemma diagram_colLen_le_card (D : YoungDiagram) (j : ℕ) : D.colLen j ≤ D.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

def oneRowShape (n : ℕ) : Shape n :=
  ⟨oneRowDiagram n,by
    have hc : (oneRowDiagram n).card = n := by
      simp only [YoungDiagram.card,oneRowDiagram]
      rw [Finset.card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).2),Finset.card_range]
    exact ⟨hc,(diagram_colLen_le_card _ _).trans_eq hc⟩⟩

lemma intertwinerMultiplicity_character {G : Type} [Group G] [Fintype G] {a b : ℕ}
    (rA : G →* Matrix.unitaryGroup (Fin a) ℂ) (rB : G →* Matrix.unitaryGroup (Fin b) ℂ) :
    (intertwinerMultiplicity rA rB : ℂ) = (Fintype.card G : ℂ)⁻¹ *
      ∑ g : G, (rB g : Op (Fin b)).trace * (rA g⁻¹ : Op (Fin a)).trace := by
  haveI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp [Nat.card_eq_fintype_card])
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (matrixRepresentation rA) (matrixRepresentation rB)
  rw [← (intertwinerVectorsEquiv rA rB).finrank_eq] at h
  simpa only [Nat.card_eq_fintype_card,matrix_character_trace] using h.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurMultiplicityDimensions
-- END Solutions.SchurMultiplicityDimensions

-- BEGIN Solutions.YoungBranchTableaux
section p2mFlat_Solutions_YoungBranchTableaux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev YoungPredecessor (n : ℕ) (lam : YoungDiagram) := {mu : Shape n // YoungEdge mu.val lam}
abbrev PredecessorTableau (n : ℕ) (lam : YoungDiagram) := Σ mu : YoungPredecessor n lam,SYT mu.val.val

def appendPredecessorTableau {n : ℕ} {lam : YoungDiagram} (p : PredecessorTableau n lam) : SYT lam :=
  appendStandardTableau p.1.property p.2

lemma appendStandardTableau_prefix_at {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    {n : ℕ} (hm : mu.cells.card=n) (hl : lam.cells.card=n+1) (T : SYT mu) (j : Fin n) :
    (appendStandardTableau h T).val.val (Fin.cast hl.symm j.castSucc)=T.val.val (Fin.cast hm.symm j) := by
  have hh := appendStandardTableau_prefix h T (Fin.cast hm.symm j)
  convert hh using 1
  congr 1

lemma appendStandardTableau_prefix_image {mu lam : YoungDiagram} (h : YoungEdge mu lam)
    {n : ℕ} (hm : mu.cells.card=n) (hl : lam.cells.card=n+1) (T : SYT mu) :
    Finset.univ.image (fun j : Fin n =>
      (appendStandardTableau h T).val.val (Fin.cast hl.symm j.castSucc))=mu.cells := by
  have he : (fun j : Fin n => (appendStandardTableau h T).val.val (Fin.cast hl.symm j.castSucc))=
      (fun j => T.val.val (Fin.cast hm.symm j)) := by
    funext j;exact appendStandardTableau_prefix_at h hm hl T j
  rw [he]
  apply Eq.trans (b := (tableauShape T.val).cells) _ (congrArg YoungDiagram.cells T.property)
  ext c
  simp only [tableauShape,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨Fin.cast hm.symm j,hj⟩
  · rintro ⟨j,hj⟩
    refine ⟨Fin.cast hm j,?_⟩
    simpa only [Fin.cast_cast,Fin.cast_refl,id_eq] using hj

lemma appendPredecessorTableau_injective (n : ℕ) (lam : YoungDiagram) (hl : lam.cells.card=n+1) :
    Function.Injective (@appendPredecessorTableau n lam) := by
  rintro ⟨mu,T⟩ ⟨nu,U⟩ he
  have hmu := appendStandardTableau_prefix_image mu.property mu.val.property.1 hl T
  have hnu := appendStandardTableau_prefix_image nu.property nu.val.property.1 hl U
  have hshape : mu=nu := by
    apply Subtype.ext
    apply Subtype.ext
    apply YoungDiagram.ext
    rw [← hmu,← hnu]
    exact congrArg (fun V : SYT lam => Finset.univ.image (fun j : Fin n =>
      V.val.val (Fin.cast hl.symm j.castSucc))) he
  cases hshape
  congr 1
  exact appendStandardTableau_injective mu.property he

lemma appendPredecessorTableau_surjective (n : ℕ) (lam : YoungDiagram) (hl : lam.cells.card=n+1) :
    Function.Surjective (@appendPredecessorTableau n lam) := by
  intro U
  obtain ⟨mu,h,T,hm,he⟩ := standardTableau_has_predecessor lam n hl U
  let shape : Shape n := ⟨mu,hm,(diagram_colLen_le_card mu 0).trans_eq hm⟩
  exact ⟨⟨⟨shape,h⟩,T⟩,he⟩

def predecessorTableauxEquiv (n : ℕ) (lam : YoungDiagram) (hl : lam.cells.card=n+1) :
    PredecessorTableau n lam ≃ SYT lam := Equiv.ofBijective appendPredecessorTableau
      ⟨appendPredecessorTableau_injective n lam hl,appendPredecessorTableau_surjective n lam hl⟩

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungBranchTableaux
-- END Solutions.YoungBranchTableaux

























-- BEGIN Solutions.YoungCharacters
section p2mFlat_Solutions_YoungCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngCharacter {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) : ℂ :=
  ∑ T : SYT lam.val,(youngRepresentationAt lam.val n lam.property.1 g (vT T)) T

lemma youngCharacter_eq_trace {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) :
    youngCharacter lam g=(youngRepresentationAt lam.val n lam.property.1).character g := by
  unfold Representation.character
  rw [LinearMap.trace_eq_matrix_trace ℂ Finsupp.basisSingleOne]
  unfold youngCharacter Matrix.trace
  apply Finset.sum_congr rfl
  intro T hT
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,Finsupp.basisSingleOne_repr]
  rfl

lemma youngCharacter_eq_spechtCharacter {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) :
    youngCharacter lam g=QAlgorithms.Schur.spechtCharacter lam g := by
  rw [youngCharacter_eq_trace]
  have hc := congrFun (Representation.char_iso (quantumSpechtYoungEquiv lam)) g
  have hm := congrFun (Representation.char_iso (quantumSpechtCoordinates lam)) g
  rw [← hc,hm]
  rw [matrix_character_trace]
  exact standardSpecht_trace lam g


end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungCharacters
-- END Solutions.YoungCharacters



















































-- BEGIN Solutions.NaturalPolynomialBounds
section p2mFlat_Solutions_NaturalPolynomialBounds

set_option autoImplicit false
namespace RandomDimReduction.Channel

/-  A global polynomial bound relative to a specified positive resource base. -/
def NaturalPolynomialBound {ι : Type} (B f : ι → ℕ) : Prop :=
  ∃ c K : ℕ,∀ x,f x ≤ c*(B x)^K

namespace NaturalPolynomialBound
variable {ι : Type} {B f g : ι → ℕ}

lemma add (hB : ∀ x,1 ≤ B x) (hf : NaturalPolynomialBound B f) (hg : NaturalPolynomialBound B g) :
    NaturalPolynomialBound B (fun x => f x+g x) := by
  obtain ⟨c,K,hf⟩ := hf
  obtain ⟨d,L,hg⟩ := hg
  refine ⟨c+d,K+L,?_⟩
  intro x
  have hK : (B x)^K ≤ (B x)^(K+L) := Nat.pow_le_pow_right (hB x) (by omega)
  have hL : (B x)^L ≤ (B x)^(K+L) := Nat.pow_le_pow_right (hB x) (by omega)
  calc
    _ ≤ c*(B x)^K+d*(B x)^L := Nat.add_le_add (hf x) (hg x)
    _ ≤ c*(B x)^(K+L)+d*(B x)^(K+L) := by gcongr
    _ = _ := by ring

end NaturalPolynomialBound
end RandomDimReduction.Channel
end p2mFlat_Solutions_NaturalPolynomialBounds
-- END Solutions.NaturalPolynomialBounds










































-- BEGIN Solutions.HoleTableauDownGeometry
section p2mFlat_Solutions_HoleTableauDownGeometry

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  A selected bottom neighbor is strictly below every value right of
the hole; strictness reflects that ties are resolved toward the right. -/
lemma downSlide_right {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : downCell c=some d)
    (hchoice : ∀ e : HookGrid B,rightCell c=some e → e∈P → A d < A e)
    (b : HookGrid B) (hb : b∈P) (hrow : c.1=b.1) (hcol : c.2.val < b.2.val) : A d < A b := by
  let e : HookGrid B:=(c.1,⟨c.2.val+1,by have hbb:=b.2.isLt;omega⟩)
  have hce : c ≤ e:=⟨le_rfl,by change c.2.val ≤ c.2.val+1;omega⟩
  have heb : e ≤ b:=⟨hrow.le,by change c.2.val+1 ≤ b.2.val;omega⟩
  have heP : e∈P:=hP c b e hc hb hce heb
  have hed : rightCell c=some e := by
    unfold rightCell
    rw [dif_pos (by have hbb:=b.2.isLt;omega)]
  have hen : e≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.2.val) hh;dsimp only [e] at hv;omega
  have hbn : b≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.2.val) hh;omega
  exact (hchoice e hed heP).trans_le (holeOrdered_row_le ho heP hb hen hbn hrow heb.2)

lemma downSlide_left {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : downCell c=some d)
    (a : HookGrid B) (ha : a∈P) (hrow : a.1=c.1) (hcol : a.2.val < c.2.val) : A a < A d := by
  obtain ⟨hdr,hdc⟩:=downCell_spec hd
  let e : HookGrid B:=(d.1,a.2)
  have hae : a ≤ e:=⟨by change a.1.val ≤ d.1.val;have hh:=congrArg Fin.val hrow;omega,le_rfl⟩
  have hed : e ≤ d:=⟨le_rfl,by change a.2.val ≤ d.2.val;have hh:=congrArg Fin.val hdc;omega⟩
  have heP : e∈P:=hP a d e ha hdp hae hed
  have han : a≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.2.val) hh;omega
  have hen : e≠c:=by intro hh;have hv:=congrArg (fun z : HookGrid B=>z.1.val) hh;dsimp only [e] at hv;omega
  have hdn : d≠c:=Ne.symm (downCell_ne hd)
  have hcoled : e.2.val < d.2.val:=by dsimp only [e];have hh:=congrArg Fin.val hdc;omega
  exact (holeOrdered_col_le ho ha heP han hen rfl hae.1).trans_lt
    (ho.1 e d heP hdp hen hdn rfl hcoled)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HoleTableauDownGeometry
-- END Solutions.HoleTableauDownGeometry

-- BEGIN Solutions.HoleTableauDownSlide
section p2mFlat_Solutions_HoleTableauDownSlide

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma downSlide_holeOrdered {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : downCell c=some d)
    (hchoice : ∀ e : HookGrid B,rightCell c=some e → e∈P → A d < A e) (special : ℤ) :
    HoleOrdered P (holeSlide A c d special) d := by
  have hcd:=downCell_ne hd
  have hdn:=Ne.symm hcd
  obtain ⟨hdr,hdc⟩:=downCell_spec hd
  constructor
  · intro a b ha hb han hbn hrow hcol
    by_cases hac : a=c
    · subst a
      by_cases hbc : b=c
      · subst b;exact (Nat.lt_irrefl _ hcol).elim
      rw [holeSlide_old A c d special hcd,holeSlide_other A c d special b hbn hbc]
      exact downSlide_right hP ho hc hdp hd hchoice b hb hrow hcol
    · by_cases hbc : b=c
      · subst b
        rw [holeSlide_other A c d special a han hac,holeSlide_old A c d special hcd]
        exact downSlide_left hP ho hc hdp hd a ha hrow hcol
      · rw [holeSlide_other A c d special a han hac,holeSlide_other A c d special b hbn hbc]
        exact ho.1 a b ha hb hac hbc hrow hcol
  · intro a b ha hb han hbn hcol hrow
    by_cases hac : a=c
    · subst a
      by_cases hbc : b=c
      · subst b;exact (Nat.lt_irrefl _ hrow).elim
      rw [holeSlide_old A c d special hcd,holeSlide_other A c d special b hbn hbc]
      exact holeOrdered_col_le ho hdp hb hdn hbc (hdc.trans hcol) (by omega)
    · by_cases hbc : b=c
      · subst b
        rw [holeSlide_other A c d special a han hac,holeSlide_old A c d special hcd]
        exact holeOrdered_col_le ho ha hdp hac hdn (hcol.trans hdc.symm) (by omega)
      · rw [holeSlide_other A c d special a han hac,holeSlide_other A c d special b hbn hbc]
        exact ho.2 a b ha hb hac hbc hcol hrow

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HoleTableauDownSlide
-- END Solutions.HoleTableauDownSlide


-- BEGIN Solutions.HookContentShiftedUpdates
section p2mFlat_Solutions_HookContentShiftedUpdates

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma shiftedFilling_update {B : ℕ} (T : Filling B) (c : HookGrid B) (v : ℤ) :
    shiftedFilling (Function.update T c v)=Function.update (shiftedFilling T) c (v+cellContent c) := by
  funext d
  by_cases hd : d=c
  · subst d
    simp only [shiftedFilling,Function.update_self]
  · simp only [shiftedFilling,Function.update_of_ne hd]

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentShiftedUpdates
-- END Solutions.HookContentShiftedUpdates


-- BEGIN Solutions.HookContentJTStop
section p2mFlat_Solutions_HookContentJTStop

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-simp] BooleanPrograms.bool_false BooleanPrograms.bool_true

lemma neighbor_ne_top_iff {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (o : Option (HookGrid B)) :
    neighbor grid T o≠⊤ ↔ ∃ c,o=some c ∧ grid c=true := by
  cases o with
  | none=>simp [neighbor]
  | some c=>cases hc : grid c <;> simp [neighbor,hc]

def CanStop {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (c : HookGrid B) : Prop :=
  (T c : WithTop ℤ) ≤ neighbor grid T (rightCell c) ∧ (T c : WithTop ℤ) < neighbor grid T (downCell c)

lemma rightChoice_present {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (c : HookGrid B)
    (hd : neighbor grid T (rightCell c)+1 < neighbor grid T (downCell c)) :
    ∃ d,rightCell c=some d ∧ grid d=true := by
  apply (neighbor_ne_top_iff grid T _).mp
  intro hh
  rw [hh,top_add] at hd
  exact not_top_lt hd

lemma downChoice_present {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (c : HookGrid B)
    (hs : ¬CanStop grid T c)
    (hd : ¬neighbor grid T (rightCell c)+1 < neighbor grid T (downCell c)) :
    ∃ d,downCell c=some d ∧ grid d=true := by
  apply (neighbor_ne_top_iff grid T _).mp
  intro hy
  by_cases hx : neighbor grid T (rightCell c)=⊤
  · apply hs
    simp only [CanStop,hx,hy,le_top,WithTop.coe_lt_top,and_self]
  · have hadd : neighbor grid T (rightCell c)+1≠⊤:=WithTop.add_ne_top.mpr ⟨hx,by simp⟩
    apply hd
    rw [hy]
    exact WithTop.lt_top_iff_ne_top.mpr hadd

lemma jtStep_fixed_iff_stop {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) :
    jtStep grid state=state ↔ CanStop grid state.1 state.2 := by
  constructor
  · intro hfix
    by_contra hs
    unfold CanStop at hs
    unfold jtStep at hfix
    dsimp only at hfix
    rw [if_neg hs] at hfix
    by_cases hd : neighbor grid state.1 (rightCell state.2)+1 < neighbor grid state.1 (downCell state.2)
    · rw [if_pos hd] at hfix
      obtain ⟨d,hr,hg⟩:=rightChoice_present grid state.1 state.2 hd
      simp only [hr,hg,cond_true] at hfix
      have hpos:=congrArg Prod.snd hfix
      exact rightCell_ne hr hpos.symm
    · rw [if_neg hd] at hfix
      obtain ⟨d,hr,hg⟩:=downChoice_present grid state.1 state.2 hs hd
      simp only [hr,hg,cond_true] at hfix
      have hpos:=congrArg Prod.snd hfix
      exact downCell_ne hr hpos.symm
  · intro hs
    exact if_pos hs

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentJTStop
-- END Solutions.HookContentJTStop


-- BEGIN Solutions.HookContentProcessOrder
section p2mFlat_Solutions_HookContentProcessOrder

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma regionOrdered_mono {B : ℕ} {P Q : Set (HookGrid B)} {A : Filling B}
    (h : RegionOrdered Q A) (hPQ : P ⊆ Q) : RegionOrdered P A :=
  ⟨fun a b ha hb=>h.1 a b (hPQ ha) (hPQ hb),fun a b ha hb=>h.2 a b (hPQ ha) (hPQ hb)⟩

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentProcessOrder
-- END Solutions.HookContentProcessOrder


-- BEGIN Solutions.HookContentEntryBounds
section p2mFlat_Solutions_HookContentEntryBounds

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def EntryBounds {B : ℕ} (grid : HookGrid B → Bool) (b : ℤ) (T : Filling B) : Prop :=
  (∀ c,grid c=true → T c ≤ b) ∧ (∀ c,grid c=true → 1 ≤ shiftedFilling T c)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentEntryBounds
-- END Solutions.HookContentEntryBounds

-- BEGIN Solutions.HookContentAlgorithmBounds
section p2mFlat_Solutions_HookContentAlgorithmBounds

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma isContentTabloid_iff_entryBounds {B : ℕ} (grid : HookGrid B → Bool) (b : ℕ) (C : Filling B) :
    IsContentTabloid grid b C ↔ EntryBounds grid (b : ℤ) C := by
  constructor
  · intro h
    refine ⟨fun c hc=>(h c hc).2,?_⟩
    intro c hc
    have hh:=(h c hc).1
    dsimp only [shiftedFilling,cellContent]
    omega
  · intro h c hc
    refine ⟨?_,h.1 c hc⟩
    have hh:=h.2 c hc
    dsimp only [shiftedFilling,cellContent] at hh
    omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentAlgorithmBounds
-- END Solutions.HookContentAlgorithmBounds





-- BEGIN Solutions.YoungHookIntervalCard
section p2mFlat_Solutions_YoungHookIntervalCard

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma young_row_prefix_card (nu : YoungDiagram) (r c : ℕ) (hc : (r,c)∈nu) :
    (nu.cells.filter (fun a=>a.1=r ∧ a.2 ≤ c)).card=c+1 := by
  symm
  rw [← Finset.card_range (c+1)]
  apply Finset.card_bij (fun j hj=>(r,j))
  · intro j hj
    have hj' : j ≤ c:=by have hh:=Finset.mem_range.mp hj;omega
    exact Finset.mem_filter.mpr ⟨nu.up_left_mem le_rfl hj' hc,rfl,hj'⟩
  · intro i hi j hj he
    exact congrArg Prod.snd he
  · intro a ha
    have hh:=(Finset.mem_filter.mp ha).2
    exact ⟨a.2,Finset.mem_range.mpr (by omega),Prod.ext hh.1.symm rfl⟩

lemma young_col_prefix_card (nu : YoungDiagram) (r c : ℕ) (hc : (r,c)∈nu) :
    (nu.cells.filter (fun a=>a.2=c ∧ a.1 ≤ r)).card=r+1 := by
  symm
  rw [← Finset.card_range (r+1)]
  apply Finset.card_bij (fun j hj=>(j,c))
  · intro j hj
    have hj' : j ≤ r:=by have hh:=Finset.mem_range.mp hj;omega
    exact Finset.mem_filter.mpr ⟨nu.up_left_mem hj' le_rfl hc,rfl,hj'⟩
  · intro i hi j hj he
    exact congrArg Prod.fst he
  · intro a ha
    have hh:=(Finset.mem_filter.mp ha).2
    exact ⟨a.1,Finset.mem_range.mpr (by omega),Prod.ext rfl hh.1.symm⟩

lemma young_rowLen_split (nu : YoungDiagram) (r c : ℕ) (hc : (r,c)∈nu) :
    nu.rowLen r=(c+1)+(nu.cells.filter (fun a=>a.1=r ∧ c < a.2)).card := by
  have hh:=Finset.card_filter_add_card_filter_not (s:=nu.cells.filter (fun a=>a.1=r)) (p:=fun a=>a.2 ≤ c)
  simp only [Finset.filter_filter,not_le] at hh
  rw [young_row_prefix_card nu r c hc] at hh
  rw [YoungDiagram.rowLen_eq_card]
  exact hh.symm

lemma young_colLen_split (nu : YoungDiagram) (r c : ℕ) (hc : (r,c)∈nu) :
    nu.colLen c=(r+1)+(nu.cells.filter (fun a=>a.2=c ∧ r < a.1)).card := by
  have hh:=Finset.card_filter_add_card_filter_not (s:=nu.cells.filter (fun a=>a.2=c)) (p:=fun a=>a.1 ≤ r)
  simp only [Finset.filter_filter,not_le] at hh
  rw [young_col_prefix_card nu r c hc] at hh
  rw [YoungDiagram.colLen_eq_card]
  exact hh.symm

lemma young_hook_as_interval_length (nu : YoungDiagram) (c : ℕ×ℕ) (hc : c∈nu) :
    (QAlgorithms.Papers.Independent.Next46.P26.hook nu c : ℤ)=
      (nu.rowLen c.1 : ℤ)+(nu.colLen c.2 : ℤ)-(c.1 : ℤ)-(c.2 : ℤ)-1 := by
  have hr:=young_rowLen_split nu c.1 c.2 hc
  have hv:=young_colLen_split nu c.1 c.2 hc
  unfold QAlgorithms.Papers.Independent.Next46.P26.hook QAlgorithms.Papers.Independent.Dependency50.P31.cellHook
  push_cast
  omega

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungHookIntervalCard
-- END Solutions.YoungHookIntervalCard

-- BEGIN Solutions.YoungContentProduct
section p2mFlat_Solutions_YoungContentProduct

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

/-  The numerator in Stanley's hook-content formula. -/
def youngContentProduct (d : ℂ) (lam : YoungDiagram) : ℂ:=
  ∏ c ∈ lam.cells, (d+(boxContent c : ℂ))

lemma youngContentProduct_edge (d : ℂ) {mu lam : YoungDiagram} (h : YoungEdge mu lam) :
    youngContentProduct d lam=(d+(boxContent (youngEdgeCorner h):ℂ))*youngContentProduct d mu := by
  unfold youngContentProduct
  rw [youngEdge_insert h,Finset.prod_insert (youngEdgeCorner_mem h).2]

lemma youngContentProduct_empty (d : ℂ) (lam : YoungDiagram) (he : lam.cells.card=0) :
    youngContentProduct d lam=1 := by
  unfold youngContentProduct
  rw [Finset.card_eq_zero.mp he,Finset.prod_empty]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungContentProduct
-- END Solutions.YoungContentProduct

-- BEGIN Solutions.HookContentFiniteCards
section p2mFlat_Solutions_HookContentFiniteCards

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma hookTabloid_card (nu : YoungDiagram) : Fintype.card (HookTabloid nu)=naturalHookProduct nu := by
  rw [Fintype.card_pi]
  have he (c : nu.cells) :
      Fintype.card (Set.Icc ((c.val.2 : ℤ)+1-(nu.rowLen c.val.1 : ℤ))
        ((nu.colLen c.val.2 : ℤ)-(c.val.1 : ℤ)-1))=QAlgorithms.Papers.Independent.Next46.P26.hook nu c.val := by
    rw [Fintype.card_Icc,Int.card_Icc]
    have hh:=young_hook_as_interval_length nu c.val c.property
    have hv : (nu.colLen c.val.2 : ℤ)-(c.val.1 : ℤ)-1+1-
        ((c.val.2 : ℤ)+1-(nu.rowLen c.val.1 : ℤ))=(QAlgorithms.Papers.Independent.Next46.P26.hook nu c.val : ℤ):=by omega
    rw [hv,Int.toNat_natCast]
  simp only [he]
  exact Finset.prod_coe_sort nu.cells _

lemma content_interval_card_cast (nu : YoungDiagram) (b : ℕ) (hb : nu.colLen 0 ≤ b) (c : nu.cells) :
    (Fintype.card (Set.Icc (1+(c.val.1 : ℤ)-(c.val.2 : ℤ)) (b : ℤ)) : ℂ)=
      (b : ℂ)+(boxContent c.val : ℂ) := by
  have hc0 : (c.val.1,0)∈nu:=nu.up_left_mem le_rfl (Nat.zero_le _) c.property
  have hrow:=YoungDiagram.mem_iff_lt_colLen.mp hc0
  have hnon : 0 ≤ (b : ℤ)+(c.val.2 : ℤ)-(c.val.1 : ℤ):=by omega
  rw [Fintype.card_Icc,Int.card_Icc]
  have he : (b : ℤ)+1-(1+(c.val.1 : ℤ)-(c.val.2 : ℤ))=(b : ℤ)+(c.val.2 : ℤ)-(c.val.1 : ℤ):=by ring
  rw [he]
  have hcast : (((b : ℤ)+(c.val.2 : ℤ)-(c.val.1 : ℤ)).toNat : ℤ)=(b : ℤ)+(c.val.2 : ℤ)-(c.val.1 : ℤ):=Int.toNat_of_nonneg hnon
  have hh:=congrArg (fun z : ℤ=>(z : ℂ)) hcast
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_sub] at hh
  unfold boxContent
  push_cast
  simpa only [add_sub_assoc] using hh

lemma contentTabloid_card_cast (nu : YoungDiagram) (b : ℕ) (hb : nu.colLen 0 ≤ b) :
    (Fintype.card (ContentTabloid nu b) : ℂ)=youngContentProduct (b : ℂ) nu := by
  rw [Fintype.card_pi,Nat.cast_prod]
  simp only [content_interval_card_cast nu b hb]
  exact Finset.prod_coe_sort nu.cells (fun c : ℕ×ℕ=>(b : ℂ)+(boxContent c : ℂ))

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentFiniteCards
-- END Solutions.HookContentFiniteCards

-- BEGIN Solutions.HookContentForwardChoices
section p2mFlat_Solutions_HookContentForwardChoices

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma jtStep_right {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (c d : HookGrid B)
    (hd : rightCell c=some d) (hg : grid d=true) (hsmall : T d < T c)
    (hchoice : ∀ e,downCell c=some e → grid e=true → T d+1 < T e) :
    jtStep grid (T,c)=(Function.update (Function.update T c (T d+1)) d (T c),d) := by
  have hstop : ¬ ((T c : WithTop ℤ) ≤ neighbor grid T (rightCell c) ∧ (T c : WithTop ℤ) < neighbor grid T (downCell c)):=by
    simp only [hd,neighbor,hg,cond_true,WithTop.coe_le_coe]
    omega
  have hdir : neighbor grid T (rightCell c)+1 < neighbor grid T (downCell c):=by
    rw [hd]
    simp only [neighbor,hg,cond_true]
    cases he : downCell c with
    | none=>simp only [neighbor,← WithTop.coe_one,← WithTop.coe_add,WithTop.coe_lt_top]
    | some e=>
      cases hge : grid e with
      | false=>simp only [neighbor,hge,cond_false,← WithTop.coe_one,← WithTop.coe_add,WithTop.coe_lt_top]
      | true=>
        have hh:=hchoice e he hge
        simpa only [neighbor,hge,cond_true,← WithTop.coe_one,← WithTop.coe_add,WithTop.coe_lt_coe] using hh
  unfold jtStep
  dsimp only
  rw [if_neg hstop,if_pos hdir,hd]
  simp only [hg,cond_true]

lemma jtStep_down {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (c d : HookGrid B)
    (hd : downCell c=some d) (hg : grid d=true) (hsmall : T d ≤ T c)
    (hchoice : ∀ e,rightCell c=some e → grid e=true → T d ≤ T e+1) :
    jtStep grid (T,c)=(Function.update (Function.update T c (T d-1)) d (T c),d) := by
  have hstop : ¬ ((T c : WithTop ℤ) ≤ neighbor grid T (rightCell c) ∧ (T c : WithTop ℤ) < neighbor grid T (downCell c)):=by
    simp only [hd,neighbor,hg,cond_true,WithTop.coe_lt_coe]
    omega
  have hdir : ¬ neighbor grid T (rightCell c)+1 < neighbor grid T (downCell c):=by
    rw [hd]
    simp only [neighbor,hg,cond_true]
    cases he : rightCell c with
    | none=>simp only [neighbor,WithTop.top_add,not_top_lt,not_false_eq_true]
    | some e=>
      cases hge : grid e with
      | false=>simp only [neighbor,hge,cond_false,WithTop.top_add,not_top_lt,not_false_eq_true]
      | true=>
        have hh:=hchoice e he hge
        simp only [neighbor,hge,cond_true,← WithTop.coe_one,← WithTop.coe_add,WithTop.coe_lt_coe]
        omega
  unfold jtStep
  dsimp only
  rw [if_neg hstop,if_neg hdir,hd]
  simp only [hg,cond_true]

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentForwardChoices
-- END Solutions.HookContentForwardChoices

-- BEGIN Solutions.HookContentBackward
section p2mFlat_Solutions_HookContentBackward

/- Krattenthaler arXiv:math/9807068, Definition JT*, pp.7--8.
The interior rules are x-1>y: left, otherwise up. Explicit boundary
checks below use negative infinity for missing predecessors. The printed
positive-infinity convention on p.8 would choose an absent predecessor
already on a two-cell row or column. -/
set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def leftCell {B : ℕ} (c : HookGrid B) : Option (HookGrid B) :=
  if h : 0<c.2.val then some (c.1,⟨c.2.val-1,by have hb:=c.2.isLt;omega⟩) else none

def upCell {B : ℕ} (c : HookGrid B) : Option (HookGrid B) :=
  if h : 0<c.1.val then some (⟨c.1.val-1,by have hb:=c.1.isLt;omega⟩,c.2) else none

def predecessor {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) : Option (HookGrid B) → WithBot ℤ
  | none=>⊥
  | some c=>bif grid c then (T c : WithBot ℤ) else ⊥

/-  Leftward moves stop at the distinguished column. Upward moves may miss
its row; the reachability invariant of Algorithm HC* excludes that event. -/
def backwardStep {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B) : JTState B :=
  let T:=state.1
  let c:=state.2
  let l:=if start.2.val<c.2.val then leftCell c else none
  let x:=predecessor grid T l
  let y:=predecessor grid T (upCell c)
  if c=start then state else
  if y < x+((-1 : ℤ) : WithBot ℤ) then
    match l with
    | none=>state
    | some d=>bif grid d then (Function.update (Function.update T c (T d-1)) d (T c),d) else state
  else
    match upCell c with
    | none=>state
    | some d=>bif grid d then (Function.update (Function.update T c (T d+1)) d (T c),d) else state

def backwardRun {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B) (finish : HookGrid B) : JTState B :=
  (backwardStep start grid)^[2*B] (T,finish)

lemma leftCell_spec {B : ℕ} {c d : HookGrid B} (h : leftCell c=some d) :
    d.1=c.1 ∧ d.2.val+1=c.2.val := by
  unfold leftCell at h
  split_ifs at h with hp
  · cases Option.some.inj h
    dsimp only
    exact ⟨rfl,by omega⟩

lemma upCell_spec {B : ℕ} {c d : HookGrid B} (h : upCell c=some d) :
    d.1.val+1=c.1.val ∧ d.2=c.2 := by
  unfold upCell at h
  split_ifs at h with hp
  · cases Option.some.inj h
    dsimp only
    exact ⟨by omega,rfl⟩

lemma leftCell_of_right {B : ℕ} {c d : HookGrid B} (h : rightCell c=some d) :
    leftCell d=some c := by
  obtain ⟨hr,hc⟩:=rightCell_spec h
  unfold leftCell
  rw [dif_pos (by omega)]
  congr 1
  refine Prod.ext ?_ ?_
  · exact hr
  · apply Fin.ext
    dsimp only
    omega

lemma upCell_of_down {B : ℕ} {c d : HookGrid B} (h : downCell c=some d) :
    upCell d=some c := by
  obtain ⟨hr,hc⟩:=downCell_spec h
  unfold upCell
  rw [dif_pos (by omega)]
  congr 1
  refine Prod.ext ?_ hc
  apply Fin.ext
  dsimp only
  omega

lemma backwardStep_at_start {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B) :
    backwardStep start grid (T,start)=(T,start) := by
  unfold backwardStep
  simp only [if_true]

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBackward
-- END Solutions.HookContentBackward

-- BEGIN Solutions.HookContentBackwardMoves
section p2mFlat_Solutions_HookContentBackwardMoves

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma leftCell_ne {B : ℕ} {c d : HookGrid B} (hd : leftCell c=some d) : c≠d := by
  intro he
  have hh:=leftCell_spec hd
  have hv:=congrArg (fun z : HookGrid B=>z.2.val) he
  omega

lemma upCell_ne {B : ℕ} {c d : HookGrid B} (hd : upCell c=some d) : c≠d := by
  intro he
  have hh:=upCell_spec hd
  have hv:=congrArg (fun z : HookGrid B=>z.1.val) he
  omega

/-  Two oppositely modified swaps cancel on all entries. -/
lemma undo_modified_swap {B : ℕ} (T : Filling B) {c d : HookGrid B} (hn : c≠d) (v : ℤ) :
    let U:=Function.update (Function.update T c (T d+v)) d (T c)
    Function.update (Function.update U d (U c-v)) c (U d)=T := by
  dsimp only
  funext z
  by_cases hzc : z=c
  · subst z
    simp only [Function.update_self]
  · by_cases hzd : z=d
    · subst z
      simp only [Function.update_of_ne (Ne.symm hn),Function.update_self,
        Function.update_of_ne hn,add_sub_cancel_right]
    · simp only [Function.update_of_ne hzc,Function.update_of_ne hzd]

lemma backwardStep_left {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (start c d : HookGrid B)
    (hn : c≠start) (hfloor : start.2.val<c.2.val) (hl : leftCell c=some d) (hg : grid d=true)
    (hmax : ∀ u : HookGrid B,upCell c=some u → grid u=true → T u<T d-1) :
    backwardStep start grid (T,c)=
      (Function.update (Function.update T c (T d-1)) d (T c),d) := by
  have hdir : predecessor grid T (upCell c)<(T d : WithBot ℤ)+((-1 : ℤ) : WithBot ℤ) := by
    cases hu : upCell c with
    | none=>simp only [predecessor,hu,← WithBot.coe_add,WithBot.bot_lt_coe]
    | some u=>
      cases hgu : grid u with
      | false=>simp only [hu,predecessor,hgu,cond_false,← WithBot.coe_add,WithBot.bot_lt_coe]
      | true=>
        have hh:=hmax u hu hgu
        simpa only [hu,predecessor,hgu,cond_true,← WithBot.coe_add,WithBot.coe_lt_coe] using
          (show T u<T d+(-1) by omega)
  unfold backwardStep
  dsimp only
  rw [if_neg hn,if_pos hfloor,hl]
  simp only [predecessor,hg,cond_true]
  dsimp only [predecessor] at hdir
  rw [if_pos hdir]

lemma backwardStep_up {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (start c d : HookGrid B)
    (hn : c≠start) (hu : upCell c=some d) (hg : grid d=true)
    (hmax : ∀ l : HookGrid B,start.2.val<c.2.val → leftCell c=some l → grid l=true → T l-1≤T d) :
    backwardStep start grid (T,c)=
      (Function.update (Function.update T c (T d+1)) d (T c),d) := by
  have hdir : ¬ (T d : WithBot ℤ)<
      predecessor grid T (if start.2.val<c.2.val then leftCell c else none)+((-1 : ℤ) : WithBot ℤ) := by
    by_cases hf : start.2.val<c.2.val
    · rw [if_pos hf]
      cases hl : leftCell c with
      | none=>simp only [predecessor,WithBot.bot_add,not_lt_bot,not_false_eq_true]
      | some l=>
        cases hgl : grid l with
        | false=>simp only [predecessor,hgl,cond_false,WithBot.bot_add,not_lt_bot,not_false_eq_true]
        | true=>
          have hh:=hmax l hf hl hgl
          simp only [predecessor,hgl,cond_true,← WithBot.coe_add,WithBot.coe_lt_coe]
          omega
    · simp only [if_neg hf,predecessor,WithBot.bot_add,not_lt_bot,not_false_eq_true]
  unfold backwardStep
  dsimp only
  rw [if_neg hn,hu]
  simp only [predecessor,hg,cond_true]
  dsimp only [predecessor] at hdir
  rw [if_neg hdir]

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBackwardMoves
-- END Solutions.HookContentBackwardMoves

-- BEGIN Solutions.HookContentBackwardInvariants
section p2mFlat_Solutions_HookContentBackwardInvariants

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

inductive BackwardStepResult {B : ℕ} (grid : HookGrid B → Bool) (state : JTState B) : JTState B → Prop
  | fixed : BackwardStepResult grid state state
  | left (d : HookGrid B) (hd : leftCell state.2=some d) (hg : grid d=true) :
      BackwardStepResult grid state (Function.update (Function.update state.1 state.2 (state.1 d-1)) d (state.1 state.2),d)
  | up (d : HookGrid B) (hd : upCell state.2=some d) (hg : grid d=true) :
      BackwardStepResult grid state (Function.update (Function.update state.1 state.2 (state.1 d+1)) d (state.1 state.2),d)

lemma backwardStep_result {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B) :
    BackwardStepResult grid state (backwardStep start grid state) := by
  unfold backwardStep
  dsimp only
  split_ifs
  · exact .fixed
  · cases hl : leftCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg : grid d with
      | false=>simp only [cond_false];exact .fixed
      | true=>simp only [cond_true];exact .left d hl hg
  · cases hu : upCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg : grid d with
      | false=>simp only [cond_false];exact .fixed
      | true=>simp only [cond_true];exact .up d hu hg
  · exact .fixed
  · cases hu : upCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg : grid d with
      | false=>simp only [cond_false];exact .fixed
      | true=>simp only [cond_true];exact .up d hu hg

lemma backwardStep_position_le {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B) :
    (backwardStep start grid state).2 ≤ state.2 := by
  have hout:=backwardStep_result start grid state
  generalize he : backwardStep start grid state=out at hout ⊢
  cases hout with
  | fixed=>exact le_rfl
  | left d hd hg=>
    obtain ⟨hr,hc⟩:=leftCell_spec hd
    exact ⟨hr.le,by change d.2.val ≤ state.2.2.val;omega⟩
  | up d hd hg=>
    obtain ⟨hr,hc⟩:=upCell_spec hd
    exact ⟨by change d.1.val ≤ state.2.1.val;omega,hc.le⟩

lemma backwardStep_rank {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B) :
    backwardStep start grid state=state ∨ cellRank (backwardStep start grid state)+1=cellRank state := by
  have hout:=backwardStep_result start grid state
  generalize he : backwardStep start grid state=out at hout ⊢
  cases hout with
  | fixed=>exact Or.inl rfl
  | left d hd hg=>
    right
    have hh:=leftCell_spec hd
    dsimp only [cellRank]
    have hr:=congrArg Fin.val hh.1
    omega
  | up d hd hg=>
    right
    have hh:=upCell_spec hd
    dsimp only [cellRank]
    have hc:=congrArg Fin.val hh.2
    omega

lemma backwardStep_present {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B)
    (hs : grid state.2=true) : grid (backwardStep start grid state).2=true := by
  have hout:=backwardStep_result start grid state
  generalize he : backwardStep start grid state=out at hout ⊢
  cases hout with
  | fixed=>exact hs
  | left d hd hg=>exact hg
  | up d hd hg=>exact hg

lemma backwardStep_special {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B) :
    (backwardStep start grid state).1 (backwardStep start grid state).2=state.1 state.2 := by
  have hout:=backwardStep_result start grid state
  generalize he : backwardStep start grid state=out at hout ⊢
  cases hout with
  | fixed=>rfl
  | left d hd hg=>exact Function.update_self _ _ _
  | up d hd hg=>exact Function.update_self _ _ _

lemma backwardRun_fixed {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B) (finish : HookGrid B) :
    backwardStep start grid (backwardRun start grid T finish)=backwardRun start grid T finish := by
  let potential : JTState B → ℕ:=fun s=>2*B-1-cellRank s
  apply iterate_fixed_of_bounded_increase (backwardStep start grid) potential (2*B)
  · intro state
    have hr:=state.2.1.isLt
    have hc:=state.2.2.isLt
    dsimp only [potential,cellRank]
    omega
  · intro state
    rcases backwardStep_rank start grid state with h|h
    · exact Or.inl h
    · right
      have hr:=state.2.1.isLt
      have hc:=state.2.2.isLt
      dsimp only [potential]
      dsimp only [cellRank] at *
      omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBackwardInvariants
-- END Solutions.HookContentBackwardInvariants

-- BEGIN Solutions.HookContentStaticBackward
section p2mFlat_Solutions_HookContentStaticBackward

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  All still-unvisited strictly northwest entries agree with the initial
filling during a backward slide. -/
def NorthwestAgreement {B : ℕ} (T U : Filling B) (c : HookGrid B) : Prop :=
  ∀ a : HookGrid B,a ≤ c → a≠c → T a=U a

lemma predecessor_left_congr {B : ℕ} (grid : HookGrid B → Bool) {T U : Filling B} {c : HookGrid B}
    (h : NorthwestAgreement T U c) : predecessor grid T (leftCell c)=predecessor grid U (leftCell c) := by
  cases hl : leftCell c with
  | none=>rfl
  | some a=>
    obtain ⟨hr,hc⟩:=leftCell_spec hl
    have hac : a ≤ c:=⟨hr.le,by change a.2.val≤c.2.val;omega⟩
    have he:=h a hac (Ne.symm (leftCell_ne hl))
    simp only [predecessor,he]

lemma predecessor_up_congr {B : ℕ} (grid : HookGrid B → Bool) {T U : Filling B} {c : HookGrid B}
    (h : NorthwestAgreement T U c) : predecessor grid T (upCell c)=predecessor grid U (upCell c) := by
  cases hu : upCell c with
  | none=>rfl
  | some a=>
    obtain ⟨hr,hc⟩:=upCell_spec hu
    have hac : a ≤ c:=⟨by change a.1.val≤c.1.val;omega,hc.le⟩
    have he:=h a hac (Ne.symm (upCell_ne hu))
    simp only [predecessor,he]

lemma backwardStep_position {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B) (c : HookGrid B) :
    (backwardStep start grid (T,c)).2=
      if c=start then c else
      if predecessor grid T (upCell c)<
          predecessor grid T (if start.2.val<c.2.val then leftCell c else none)+((-1 : ℤ) : WithBot ℤ) then
        match if start.2.val<c.2.val then leftCell c else none with
        | none=>c
        | some d=>bif grid d then d else c
      else
        match upCell c with
        | none=>c
        | some d=>bif grid d then d else c := by
  unfold backwardStep
  dsimp only
  by_cases hs : c=start
  · simp only [if_pos hs]
  · simp only [if_neg hs]
    by_cases hd : predecessor grid T (upCell c)<
        predecessor grid T (if start.2.val<c.2.val then leftCell c else none)+((-1 : ℤ) : WithBot ℤ)
    · simp only [if_pos hd]
      cases (if start.2.val<c.2.val then leftCell c else none) with
      | none=>rfl
      | some d=>
        dsimp only
        cases grid d <;> rfl
    · simp only [if_neg hd]
      cases upCell c with
      | none=>rfl
      | some d=>
        dsimp only
        cases grid d <;> rfl

lemma backwardStep_position_congr {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool)
    {T U : Filling B} {c : HookGrid B} (h : NorthwestAgreement T U c) :
    (backwardStep start grid (T,c)).2=(backwardStep start grid (U,c)).2 := by
  have hl : predecessor grid T (if start.2.val<c.2.val then leftCell c else none)=
      predecessor grid U (if start.2.val<c.2.val then leftCell c else none) := by
    split_ifs
    · exact predecessor_left_congr grid h
    · rfl
  rw [backwardStep_position,backwardStep_position,hl,predecessor_up_congr grid h]

lemma backwardStep_read {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B)
    (a : HookGrid B) (ha : a≠state.2) (hb : a≠(backwardStep start grid state).2) :
    (backwardStep start grid state).1 a=state.1 a := by
  have hout:=backwardStep_result start grid state
  generalize he : backwardStep start grid state=out at hout hb ⊢
  cases hout with
  | fixed=>rfl
  | left d hd hg=>simp only [Function.update_of_ne hb,Function.update_of_ne ha]
  | up d hd hg=>simp only [Function.update_of_ne hb,Function.update_of_ne ha]

lemma backwardStep_northwestAgreement {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool)
    (state : JTState B) (U : Filling B) (h : NorthwestAgreement state.1 U state.2) :
    NorthwestAgreement (backwardStep start grid state).1 U (backwardStep start grid state).2 := by
  intro a ha han
  have hpos:=backwardStep_position_le start grid state
  have hao : a≠state.2:=by
    intro he
    apply han
    exact le_antisymm ha (by rw [he];exact hpos)
  exact (backwardStep_read start grid state a hao han).trans (h a (ha.trans hpos) hao)

/-  A backward path can be read from the original filling without performing
its entry updates. Paths in this fixed parent graph coalesce on meeting. -/
def backwardParent {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B) (c : HookGrid B) : HookGrid B :=
  (backwardStep start grid (T,c)).2

lemma backward_iterate_parent {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B) (finish : HookGrid B) :
    ∀ n : ℕ,((backwardStep start grid)^[n] (T,finish)).2=(backwardParent start grid T)^[n] finish := by
  have hi : ∀ n : ℕ,
      NorthwestAgreement ((backwardStep start grid)^[n] (T,finish)).1 T ((backwardStep start grid)^[n] (T,finish)).2 ∧
      ((backwardStep start grid)^[n] (T,finish)).2=(backwardParent start grid T)^[n] finish := by
    intro n
    induction n with
    | zero=>exact ⟨fun _ _ _=>rfl,rfl⟩
    | succ n ih=>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (backwardParent start grid T)]
      refine ⟨backwardStep_northwestAgreement start grid _ T ih.1,?_⟩
      have hp:=backwardStep_position_congr start grid ih.1
      change (backwardStep start grid ((backwardStep start grid)^[n] (T,finish))).2=_
      change (backwardStep start grid
        (((backwardStep start grid)^[n] (T,finish)).1,((backwardStep start grid)^[n] (T,finish)).2)).2=_
      rw [hp]
      exact congrArg (backwardParent start grid T) ih.2
  exact fun n=>(hi n).2

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentStaticBackward
-- END Solutions.HookContentStaticBackward

-- BEGIN Solutions.HookContentBackwardRuntime
section p2mFlat_Solutions_HookContentBackwardRuntime

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma backward_iterate_position_le {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B) (n : ℕ) :
    ((backwardStep start grid)^[n] state).2 ≤ state.2 := by
  induction n with
  | zero=>exact le_rfl
  | succ n ih=>rw [Function.iterate_succ_apply'];exact (backwardStep_position_le start grid _).trans ih

lemma backward_iterates_antitone {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B) :
    Antitone (fun n : ℕ=>((backwardStep start grid)^[n] state).2) := by
  intro i j hij
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hij
  dsimp only
  rw [Nat.add_comm i k,Function.iterate_add_apply]
  exact backward_iterate_position_le start grid _ k

lemma backward_iterate_between {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B) (finish : HookGrid B)
    (hf : (backwardRun start grid T finish).2=start) (t : ℕ) (ht : t≤2*B) :
    start ≤ ((backwardStep start grid)^[t] (T,finish)).2 ∧
      ((backwardStep start grid)^[t] (T,finish)).2 ≤ finish := by
  have hle:=backward_iterates_antitone start grid (T,finish) ht
  change (backwardRun start grid T finish).2 ≤ _ at hle
  rw [hf] at hle
  exact ⟨hle,backward_iterate_position_le start grid (T,finish) t⟩

lemma backward_iterate_special {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B) (n : ℕ) :
    ((backwardStep start grid)^[n] state).1 ((backwardStep start grid)^[n] state).2=state.1 state.2 := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply',backwardStep_special];exact ih

lemma backward_iterate_present {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B)
    (hs : grid state.2=true) (n : ℕ) : grid ((backwardStep start grid)^[n] state).2=true := by
  induction n with
  | zero=>exact hs
  | succ n ih=>rw [Function.iterate_succ_apply'];exact backwardStep_present start grid _ ih

lemma backward_iterate_NWAgreement {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B) (n : ℕ) :
    NorthwestAgreement ((backwardStep start grid)^[n] state).1 state.1 ((backwardStep start grid)^[n] state).2 := by
  induction n with
  | zero=>exact fun _ _ _=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply'];exact backwardStep_northwestAgreement start grid _ state.1 ih

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBackwardRuntime
-- END Solutions.HookContentBackwardRuntime

-- BEGIN Solutions.HookContentBackwardProgress
section p2mFlat_Solutions_HookContentBackwardProgress

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma leftCell_of_coordinates {B : ℕ} {c d : HookGrid B} (hr : d.1=c.1) (hc : d.2.val+1=c.2.val) :
    leftCell c=some d := by
  unfold leftCell
  rw [dif_pos (by omega)]
  congr 1
  apply Prod.ext
  · exact hr.symm
  · apply Fin.ext
    dsimp only
    omega

lemma upCell_of_coordinates {B : ℕ} {c d : HookGrid B} (hr : d.1.val+1=c.1.val) (hc : d.2=c.2) :
    upCell c=some d := by
  unfold upCell
  rw [dif_pos (by omega)]
  congr 1
  apply Prod.ext
  · apply Fin.ext
    dsimp only
    omega
  · exact hc.symm

lemma backwardParent_ne_of_southeast {B : ℕ} (nu : YoungDiagram) (start c : HookGrid B) (T : Filling B)
    (hc : diagramHookGrid B nu c=true) (hsc : start≤c) (hne : c≠start) :
    backwardParent start (diagramHookGrid B nu) T c≠c := by
  let grid:=diagramHookGrid B nu
  by_cases hf : start.2.val<c.2.val
  · let d : HookGrid B:=(c.1,⟨c.2.val-1,by have hh:=c.2.isLt;omega⟩)
    have hd : leftCell c=some d:=leftCell_of_coordinates rfl (by dsimp only [d];omega)
    have hdp : grid d=true:=by
      apply decide_eq_true
      apply nu.up_left_mem le_rfl (show d.2.val≤c.2.val by dsimp only [d];omega) (of_decide_eq_true hc)
    by_cases hmax : ∀ u,upCell c=some u → grid u=true → T u<T d-1
    · unfold backwardParent
      rw [backwardStep_left grid T start c d hne hf hd hdp hmax]
      exact Ne.symm (leftCell_ne hd)
    · push_neg at hmax
      obtain ⟨u,hu,hgu,hTu⟩:=hmax
      have hmax' : ∀ l,start.2.val<c.2.val → leftCell c=some l → grid l=true → T l-1≤T u:=by
        intro l hfl hl hgl
        have he : l=d:=Option.some.inj (hl.symm.trans hd)
        subst l
        exact hTu
      unfold backwardParent
      rw [backwardStep_up grid T start c u hne hu hgu hmax']
      exact Ne.symm (upCell_ne hu)
  · have hcol : c.2=start.2:=Fin.ext (by have hh:=hsc.2;change start.2.val≤c.2.val at hh;omega)
    have hrow : start.1.val<c.1.val:=by
      have hh:=hsc.1
      have hn : start.1.val≠c.1.val:=by intro he;exact hne (Prod.ext (Fin.ext he.symm) hcol)
      change start.1.val≤c.1.val at hh
      omega
    let u : HookGrid B:=(⟨c.1.val-1,by have hh:=c.1.isLt;omega⟩,c.2)
    have hu : upCell c=some u:=upCell_of_coordinates (by dsimp only [u];omega) rfl
    have hup : grid u=true:=by
      apply decide_eq_true
      exact nu.up_left_mem (show u.1.val≤c.1.val by dsimp only [u];omega) le_rfl (of_decide_eq_true hc)
    unfold backwardParent
    rw [backwardStep_up grid T start c u hne hu hup (fun l hfl _ _=>(hf hfl).elim)]
    exact Ne.symm (upCell_ne hu)

/-  A backward run staying southeast of its distinguished cell must reach
that cell: every other present cell has an available predecessor. -/
lemma backwardRun_reaches_of_southeast {B : ℕ} (nu : YoungDiagram) (start finish : HookGrid B) (T : Filling B)
    (hf : diagramHookGrid B nu finish=true)
    (hse : start≤(backwardRun start (diagramHookGrid B nu) T finish).2) :
    (backwardRun start (diagramHookGrid B nu) T finish).2=start := by
  by_contra hn
  have hp:=backward_iterate_present start (diagramHookGrid B nu) (T,finish) hf (2*B)
  have hnon:=backwardParent_ne_of_southeast nu start (backwardRun start (diagramHookGrid B nu) T finish).2
    (backwardRun start (diagramHookGrid B nu) T finish).1 hp hse hn
  apply hnon
  exact congrArg Prod.snd (backwardRun_fixed start (diagramHookGrid B nu) T finish)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBackwardProgress
-- END Solutions.HookContentBackwardProgress

-- BEGIN Solutions.HookContentReverseLocalInverse
section p2mFlat_Solutions_HookContentReverseLocalInverse

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma rightCell_of_left {B : ℕ} {c d : HookGrid B} (hd : leftCell c=some d) : rightCell d=some c := by
  obtain ⟨hr,hc⟩:=leftCell_spec hd
  unfold rightCell
  rw [dif_pos (by have hh:=c.2.isLt;omega)]
  congr 1
  apply Prod.ext
  · exact hr
  · apply Fin.ext
    dsimp only
    omega

lemma downCell_of_up {B : ℕ} {c d : HookGrid B} (hd : upCell c=some d) : downCell d=some c := by
  obtain ⟨hr,hc⟩:=upCell_spec hd
  unfold downCell
  rw [dif_pos (by have hh:=c.1.isLt;omega)]
  congr 1
  apply Prod.ext
  · apply Fin.ext
    dsimp only
    omega
  · exact hc

lemma leftMove_forward {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (c d : HookGrid B)
    (hd : leftCell c=some d) (hg : grid c=true) (hsmall : T d ≤ T c)
    (ho : ∀ e,downCell d=some e → grid e=true → T d < T e) :
    jtStep grid (Function.update (Function.update T c (T d-1)) d (T c),d)=(T,c) := by
  let U:=Function.update (Function.update T c (T d-1)) d (T c)
  have hcd : c≠d:=leftCell_ne hd
  have hdcoords:=leftCell_spec hd
  have hcval : U c=T d-1:=by simp only [U,Function.update_of_ne hcd,Function.update_self]
  have hdval : U d=T c:=Function.update_self _ _ _
  have hs : U c < U d:=by rw [hcval,hdval];omega
  have hchoice : ∀ e,downCell d=some e → grid e=true → U c+1 < U e:=by
    intro e he hge
    have hh:=ho e he hge
    have hecoords:=downCell_spec he
    have hed : e≠d:=Ne.symm (downCell_ne he)
    have hec : e≠c:=by
      intro hx
      have hv:=congrArg (fun z : HookGrid B=>z.1.val) hx
      have hv':=congrArg Fin.val hdcoords.1
      omega
    have hev : U e=T e:=by simp only [U,Function.update_of_ne hed,Function.update_of_ne hec]
    rw [hcval,hev]
    omega
  change jtStep grid (U,d)=(T,c)
  rw [jtStep_right grid U d c (rightCell_of_left hd) hg hs hchoice]
  have hu:=undo_modified_swap T hcd (-1)
  have heU : Function.update (Function.update T c (T d+(-1))) d (T c)=U:=by rfl
  rw [heU] at hu
  dsimp only at hu
  have hv : U c-(-1)=U c+1:=by omega
  rw [hv] at hu
  rw [hu]

lemma upMove_forward {B : ℕ} (grid : HookGrid B → Bool) (T : Filling B) (c d : HookGrid B)
    (hd : upCell c=some d) (hg : grid c=true) (hsmall : T d < T c)
    (ho : ∀ e,rightCell d=some e → grid e=true → T d ≤ T e) :
    jtStep grid (Function.update (Function.update T c (T d+1)) d (T c),d)=(T,c) := by
  let U:=Function.update (Function.update T c (T d+1)) d (T c)
  have hcd : c≠d:=upCell_ne hd
  have hdcoords:=upCell_spec hd
  have hcval : U c=T d+1:=by simp only [U,Function.update_of_ne hcd,Function.update_self]
  have hdval : U d=T c:=Function.update_self _ _ _
  have hs : U c ≤ U d:=by rw [hcval,hdval];omega
  have hchoice : ∀ e,rightCell d=some e → grid e=true → U c ≤ U e+1:=by
    intro e he hge
    have hh:=ho e he hge
    have hecoords:=rightCell_spec he
    have hed : e≠d:=Ne.symm (rightCell_ne he)
    have hec : e≠c:=by
      intro hx
      have hv:=congrArg (fun z : HookGrid B=>z.2.val) hx
      have hv':=congrArg Fin.val hdcoords.2
      omega
    have hev : U e=T e:=by simp only [U,Function.update_of_ne hed,Function.update_of_ne hec]
    rw [hcval,hev]
    omega
  change jtStep grid (U,d)=(T,c)
  rw [jtStep_down grid U d c (downCell_of_up hd) hg hs hchoice]
  have hu:=undo_modified_swap T hcd 1
  dsimp only at hu
  rw [hu]

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReverseLocalInverse
-- END Solutions.HookContentReverseLocalInverse

-- BEGIN Solutions.HookContentBackwardChoices
section p2mFlat_Solutions_HookContentBackwardChoices

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

inductive BackwardDetailedResult {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B) : JTState B → Prop
  | fixed : BackwardDetailedResult start grid state state
  | left (d : HookGrid B) (hd : leftCell state.2=some d) (hg : grid d=true)
      (hfloor : start.2.val<state.2.2.val)
      (hchoice : ∀ u,upCell state.2=some u → grid u=true → state.1 u<state.1 d-1) :
      BackwardDetailedResult start grid state (Function.update (Function.update state.1 state.2 (state.1 d-1)) d (state.1 state.2),d)
  | up (d : HookGrid B) (hd : upCell state.2=some d) (hg : grid d=true)
      (hchoice : ∀ l,start.2.val<state.2.2.val → leftCell state.2=some l → grid l=true → state.1 l-1 ≤ state.1 d) :
      BackwardDetailedResult start grid state (Function.update (Function.update state.1 state.2 (state.1 d+1)) d (state.1 state.2),d)

lemma backwardStep_detailedResult {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (state : JTState B) :
    BackwardDetailedResult start grid state (backwardStep start grid state) := by
  unfold backwardStep
  dsimp only
  split_ifs with hs hfloor hdir hdir
  · exact .fixed
  · cases hl : leftCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg : grid d with
      | false=>simp only [cond_false];exact .fixed
      | true=>
        simp only [cond_true]
        apply BackwardDetailedResult.left d hl hg hfloor
        intro u hu hgu
        simp only [hl,hu,predecessor,hg,hgu,cond_true,← WithBot.coe_add,WithBot.coe_lt_coe] at hdir
        omega
  · cases hu : upCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg : grid d with
      | false=>simp only [cond_false];exact .fixed
      | true=>
        simp only [cond_true]
        apply BackwardDetailedResult.up d hu hg
        intro l hf hl hgl
        simp only [hl,hu,predecessor,hg,hgl,cond_true,← WithBot.coe_add,WithBot.coe_lt_coe] at hdir
        omega
  · exact .fixed
  · cases hu : upCell state.2 with
    | none=>exact .fixed
    | some d=>
      dsimp only
      cases hg : grid d with
      | false=>simp only [cond_false];exact .fixed
      | true=>
        simp only [cond_true]
        apply BackwardDetailedResult.up d hu hg
        intro l hf
        exact (hfloor hf).elim

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBackwardChoices
-- END Solutions.HookContentBackwardChoices

-- BEGIN Solutions.HookContentBackwardShifted
section p2mFlat_Solutions_HookContentBackwardShifted

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma leftCell_content {B : ℕ} {c d : HookGrid B} (hd : leftCell c=some d) : cellContent d=cellContent c-1 := by
  obtain ⟨hr,hc⟩:=leftCell_spec hd
  have hcv : (d.2.val : ℤ)+1=(c.2.val : ℤ):=by exact_mod_cast hc
  simp only [cellContent,hr]
  omega

lemma upCell_content {B : ℕ} {c d : HookGrid B} (hd : upCell c=some d) : cellContent d=cellContent c+1 := by
  obtain ⟨hr,hc⟩:=upCell_spec hd
  have hrv : (d.1.val : ℤ)+1=(c.1.val : ℤ):=by exact_mod_cast hr
  simp only [cellContent,hc]
  omega

lemma leftMove_shifted_function {B : ℕ} (T : Filling B) {c d : HookGrid B} (hd : leftCell c=some d) :
    shiftedFilling (Function.update (Function.update T c (T d-1)) d (T c))=
      holeSlide (shiftedFilling T) c d (shiftedFilling T c-1) := by
  unfold holeSlide
  rw [shiftedFilling_update,shiftedFilling_update]
  have hh:=leftCell_content hd
  have h1 : T d-1+cellContent c=shiftedFilling T d:=by dsimp only [shiftedFilling];omega
  have h2 : T c+cellContent d=shiftedFilling T c-1:=by dsimp only [shiftedFilling];omega
  rw [h1,h2]

lemma upMove_shifted_function {B : ℕ} (T : Filling B) {c d : HookGrid B} (hd : upCell c=some d) :
    shiftedFilling (Function.update (Function.update T c (T d+1)) d (T c))=
      holeSlide (shiftedFilling T) c d (shiftedFilling T c+1) := by
  unfold holeSlide
  rw [shiftedFilling_update,shiftedFilling_update]
  have hh:=upCell_content hd
  have h1 : T d+1+cellContent c=shiftedFilling T d:=by dsimp only [shiftedFilling];omega
  have h2 : T c+cellContent d=shiftedFilling T c+1:=by dsimp only [shiftedFilling];omega
  rw [h1,h2]

lemma backwardChoice_shifted {B : ℕ} (T : Filling B) {c l u : HookGrid B}
    (hl : leftCell c=some l) (hu : upCell c=some u) :
    T u<T l-1 ↔ shiftedFilling T u ≤ shiftedFilling T l := by
  have hlc:=leftCell_content hl
  have huc:=upCell_content hu
  dsimp only [shiftedFilling]
  omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBackwardShifted
-- END Solutions.HookContentBackwardShifted

-- BEGIN Solutions.ShiftedRegionSemistandard
section p2mFlat_Solutions_ShiftedRegionSemistandard

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Shifted strict-row order implies ordinary weak-row order on any
order-convex row interval, including every processed skew region. -/
lemma shiftedRegion_row_weak {B : ℕ} (P : Set (HookGrid B)) (hP : RegionConvex P) (T : Filling B)
    (h : RegionOrdered P (shiftedFilling T)) (row : Fin B) (a b : Fin B)
    (hab : a.val≤b.val) (ha : (row,a)∈P) (hb : (row,b)∈P) : T (row,a)≤T (row,b) := by
  cases B with
  | zero=>exact Fin.elim0 row
  | succ B=>
    have hi : ∀ b a : Fin (B+1),a.val≤b.val → (row,a)∈P → (row,b)∈P → T (row,a)≤T (row,b) := by
      intro b
      induction b using Fin.induction with
      | zero=>
        intro a hle ha hb
        have he : a=0:=Fin.ext (by change a.val=0;change a.val≤0 at hle;omega)
        rw [he]
      | succ j ih=>
        intro a hle ha hb
        change a.val≤j.val+1 at hle
        by_cases haj : a.val≤j.val
        · have hprev : (row,j.castSucc)∈P:=hP (row,a) (row,j.succ) (row,j.castSucc) ha hb
            ⟨le_rfl,haj⟩ ⟨le_rfl,by change j.val≤j.val+1;omega⟩
          have hh:=ih a haj ha hprev
          have hadj:=h.1 (row,j.castSucc) (row,j.succ) hprev hb rfl (by change j.val<j.val+1;omega)
          have hstep : T (row,j.castSucc)≤T (row,j.succ) := by
            dsimp only [shiftedFilling,cellContent] at hadj
            simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] at hadj
            omega
          exact hh.trans hstep
        · have he : a=j.succ:=Fin.ext (by change a.val=j.val+1;omega)
          rw [he]
    exact hi b a hab ha hb

lemma shiftedRegion_col_strict {B : ℕ} (P : Set (HookGrid B)) (T : Filling B)
    (h : RegionOrdered P (shiftedFilling T)) (a b : HookGrid B) (ha : a∈P) (hb : b∈P)
    (hc : a.2=b.2) (hr : a.1.val<b.1.val) : T a<T b := by
  have hh:=h.2 a b ha hb hc hr
  have hcv:=congrArg Fin.val hc
  dsimp only [shiftedFilling,cellContent] at hh
  omega

lemma shiftedRegion_product_strict {B : ℕ} (P : Set (HookGrid B)) (hP : RegionConvex P) (T : Filling B)
    (h : RegionOrdered P (shiftedFilling T)) (a b : HookGrid B) (ha : a∈P) (hb : b∈P)
    (hab : a≤b) (hr : a.1.val<b.1.val) : T a<T b := by
  let e : HookGrid B:=(a.1,b.2)
  have hae : a≤e:=⟨le_rfl,hab.2⟩
  have heb : e≤b:=⟨hab.1,le_rfl⟩
  have he : e∈P:=hP a b e ha hb hae heb
  exact (shiftedRegion_row_weak P hP T h a.1 a.2 b.2 hab.2 ha he).trans_lt
    (shiftedRegion_col_strict P T h e b he hb rfl hr)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_ShiftedRegionSemistandard
-- END Solutions.ShiftedRegionSemistandard

-- BEGIN Solutions.HookContentBackwardBounds
section p2mFlat_Solutions_HookContentBackwardBounds

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma backwardStep_entryBounds {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool)
    (state : JTState B) (b : ℤ) (hp : grid state.2=true) (hb : EntryBounds grid b state.1)
    (hnew : 1 ≤ state.1 state.2+cellContent (backwardStep start grid state).2)
    (hup : ∀ d,upCell state.2=some d → grid d=true → state.1 d<state.1 state.2) :
    EntryBounds grid b (backwardStep start grid state).1 := by
  have hout:=backwardStep_result start grid state
  generalize he : backwardStep start grid state=out at hout hnew ⊢
  cases hout with
  | fixed=>exact hb
  | left d hd hg=>
    dsimp only
    constructor
    · intro c hc
      by_cases hcd : c=d
      · subst c;simp only [Function.update_self];exact hb.1 state.2 hp
      · rw [Function.update_of_ne hcd]
        by_cases hcs : c=state.2
        · subst c;rw [Function.update_self];have hh:=hb.1 d hg;omega
        · rw [Function.update_of_ne hcs];exact hb.1 c hc
    · rw [leftMove_shifted_function state.1 hd]
      intro c hc
      unfold holeSlide
      by_cases hcd : c=d
      · subst c;rw [Function.update_self]
        have hcont:=leftCell_content hd
        dsimp only at hnew
        dsimp only [shiftedFilling]
        omega
      · rw [Function.update_of_ne hcd]
        by_cases hcs : c=state.2
        · subst c;rw [Function.update_self];exact hb.2 d hg
        · rw [Function.update_of_ne hcs];exact hb.2 c hc
  | up d hd hg=>
    dsimp only
    constructor
    · intro c hc
      by_cases hcd : c=d
      · subst c;simp only [Function.update_self];exact hb.1 state.2 hp
      · rw [Function.update_of_ne hcd]
        by_cases hcs : c=state.2
        · subst c;rw [Function.update_self]
          have hh:=hup d hd hg
          have hh':=hb.1 state.2 hp
          omega
        · rw [Function.update_of_ne hcs];exact hb.1 c hc
    · rw [upMove_shifted_function state.1 hd]
      intro c hc
      unfold holeSlide
      by_cases hcd : c=d
      · subst c;rw [Function.update_self]
        have hcont:=upCell_content hd
        dsimp only at hnew
        dsimp only [shiftedFilling]
        omega
      · rw [Function.update_of_ne hcd]
        by_cases hcs : c=state.2
        · subst c;rw [Function.update_self];exact hb.2 d hg
        · rw [Function.update_of_ne hcs];exact hb.2 c hc

/-  The value carried from the endpoint has a content-adjusted lower bound
at every position in the rectangle between the start and endpoint. -/
lemma backward_special_lower {B : ℕ} (nu : YoungDiagram) (start finish c : HookGrid B) (T : Filling B)
    (hf : diagramHookGrid B nu finish=true) (hsf : start ≤ finish)
    (horder : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling T))
    (hlower : ∀ a,diagramHookGrid B nu a=true → 1 ≤ shiftedFilling T a)
    (hsc : start ≤ c) (hcf : c ≤ finish) : 1 ≤ T finish+cellContent c := by
  let e : HookGrid B:=(finish.1,start.2)
  have hepres : (e.1.val,e.2.val)∈nu:=nu.up_left_mem le_rfl hsf.2 (of_decide_eq_true hf)
  have he : e∈processedRegion B nu (cellCode start):=
    ⟨hepres,cellCode_mono ⟨hsf.1,le_rfl⟩⟩
  have hfin : finish∈processedRegion B nu (cellCode start):=
    ⟨of_decide_eq_true hf,cellCode_mono hsf⟩
  have hrow:=shiftedRegion_row_weak _ (processedRegion_convex B nu _) T horder
    finish.1 start.2 finish.2 hsf.2 he hfin
  change T e ≤ T finish at hrow
  have hlo:=hlower e (decide_eq_true hepres)
  dsimp only [e] at hrow
  dsimp only [shiftedFilling,cellContent,e] at hlo ⊢
  have hc1:=hsc.2
  have hc2:=hcf.1
  change start.2.val ≤ c.2.val at hc1
  change c.1.val ≤ finish.1.val at hc2
  omega

lemma cellCode_le_of_col_lt {B : ℕ} {a b : HookGrid B} (hc : a.2.val<b.2.val) :
    cellCode a ≤ cellCode b := by
  change a.1.val+B*a.2.val ≤ b.1.val+B*b.2.val
  have hmul:=Nat.mul_le_mul_left B (show a.2.val+1≤b.2.val by omega)
  have hr:=a.1.isLt
  rw [Nat.mul_add] at hmul
  omega

lemma upCell_processed {B : ℕ} (nu : YoungDiagram) (start c d : HookGrid B)
    (hsc : start ≤ c) (hcs : c≠start) (hd : upCell c=some d) (hg : diagramHookGrid B nu d=true) :
    d∈processedRegion B nu (cellCode start) := by
  refine ⟨of_decide_eq_true hg,?_⟩
  obtain ⟨hr,hcol⟩:=upCell_spec hd
  by_cases he : c.2=start.2
  · have hrow : start.1.val<c.1.val:=by
      have hn : start.1≠c.1:=by intro hh;apply hcs;exact Prod.ext hh.symm he
      have hh:=hsc.1
      have hn' : start.1.val≠c.1.val:=by intro hh;exact hn (Fin.ext hh)
      omega
    apply cellCode_mono
    constructor
    · change start.1.val≤d.1.val;omega
    · exact (hcol.trans he).symm.le
  · apply cellCode_le_of_col_lt
    have hh:=hsc.2
    have hn : start.2.val≠c.2.val:=by intro hv;exact he (Fin.ext hv.symm)
    have hv:=congrArg Fin.val hcol
    change start.2.val≤c.2.val at hh
    omega

/-  Once reachability is known, reverse jeu de taquin preserves all
content intervals. No history of the origins of ordinary entries is needed. -/
lemma backwardRun_entryBounds_of_reaches {B : ℕ} (nu : YoungDiagram) (start finish : HookGrid B)
    (T : Filling B) (b : ℤ) (hf : diagramHookGrid B nu finish=true)
    (hreach : (backwardRun start (diagramHookGrid B nu) T finish).2=start)
    (horder : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling T))
    (hb : EntryBounds (diagramHookGrid B nu) b T) :
    EntryBounds (diagramHookGrid B nu) b (backwardRun start (diagramHookGrid B nu) T finish).1 := by
  let grid:=diagramHookGrid B nu
  let f:=backwardStep start grid
  let S : ℕ → JTState B:=fun t=>f^[t] (T,finish)
  have hsf : start ≤ finish:=(backward_iterate_between start grid T finish hreach 0 (by omega)).1
  have hfin : finish∈processedRegion B nu (cellCode start):=⟨of_decide_eq_true hf,cellCode_mono hsf⟩
  have hi : ∀ t : ℕ,t≤2*B → EntryBounds grid b (S t).1 := by
    intro t
    induction t with
    | zero=>intro ht;exact hb
    | succ t ih=>
      intro ht
      have ht' : t≤2*B:=by omega
      have hbt:=ih ht'
      have hpos:=backward_iterate_between start grid T finish hreach t ht'
      have hnext:=backward_iterate_between start grid T finish hreach (t+1) ht
      have hspec : (S t).1 (S t).2=T finish:=backward_iterate_special start grid (T,finish) t
      have hpres : grid (S t).2=true:=backward_iterate_present start grid (T,finish) hf t
      have hag : NorthwestAgreement (S t).1 T (S t).2:=backward_iterate_NWAgreement start grid (T,finish) t
      have hstepS : S (t+1)=f (S t):=Function.iterate_succ_apply' f t (T,finish)
      rw [hstepS]
      by_cases he : (S t).2=start
      · have hpair : S t=((S t).1,start):=Prod.ext rfl he
        change EntryBounds grid b (backwardStep start grid (S t)).1
        rw [hpair,backwardStep_at_start]
        exact hbt
      · apply backwardStep_entryBounds start grid (S t) b hpres hbt
        · rw [hspec]
          change 1 ≤ T finish+cellContent (f (S t)).2
          rw [← hstepS]
          exact backward_special_lower nu start finish (S (t+1)).2 T hf hsf horder hb.2 hnext.1 hnext.2
        · intro d hd hg
          obtain ⟨hr,hcol⟩:=upCell_spec hd
          have hdc : d ≤ (S t).2:=⟨by change d.1.val≤(S t).2.1.val;omega,hcol.le⟩
          have hdf:=hdc.trans hpos.2
          have hrow : d.1.val<finish.1.val:=by
            have hh:=hpos.2.1
            change (S t).2.1.val≤finish.1.val at hh
            omega
          have hdp:=upCell_processed nu start (S t).2 d hpos.1 he hd hg
          have hn : d≠(S t).2:=Ne.symm (upCell_ne hd)
          rw [hag d hdc hn,hspec]
          exact shiftedRegion_product_strict _ (processedRegion_convex B nu _) T horder d finish hdp hfin hdf hrow
  exact hi (2*B) le_rfl

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBackwardBounds
-- END Solutions.HookContentBackwardBounds


-- BEGIN Solutions.HookContentBackwardGeometry
section p2mFlat_Solutions_HookContentBackwardGeometry

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma cellCode_lt_of_col_lt {B : ℕ} {a b : HookGrid B} (hc : a.2.val<b.2.val) :
    cellCode a<cellCode b := by
  have hm:=Nat.mul_le_mul_left B (show a.2.val+1≤b.2.val by omega)
  have ha:=a.1.isLt
  change a.1.val+B*a.2.val<b.1.val+B*b.2.val
  rw [Nat.mul_add,Nat.mul_one] at hm
  omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBackwardGeometry
-- END Solutions.HookContentBackwardGeometry

-- BEGIN Solutions.HoleTableauReflection
section p2mFlat_Solutions_HoleTableauReflection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def reflectCell {B : ℕ} (c : HookGrid B) : HookGrid B:=(c.1.rev,c.2.rev)
def reflectRegion {B : ℕ} (P : Set (HookGrid B)) : Set (HookGrid B):={c|reflectCell c∈P}
def dualFilling {B : ℕ} (A : Filling B) (c : HookGrid B) : ℤ:= -A (reflectCell c)

@[simp] lemma reflectCell_twice {B : ℕ} (c : HookGrid B) : reflectCell (reflectCell c)=c := by
  simp only [reflectCell,Fin.rev_rev]

lemma reflectCell_le {B : ℕ} {a b : HookGrid B} : reflectCell a≤reflectCell b ↔ b≤a := by
  change a.1.rev≤b.1.rev ∧ a.2.rev≤b.2.rev ↔ b.1≤a.1 ∧ b.2≤a.2
  exact and_congr Fin.rev_le_rev Fin.rev_le_rev

@[simp] lemma reflectRegion_twice {B : ℕ} (P : Set (HookGrid B)) : reflectRegion (reflectRegion P)=P := by
  ext c
  simp only [reflectRegion,Set.mem_setOf_eq,reflectCell_twice]

@[simp] lemma dualFilling_twice {B : ℕ} (A : Filling B) : dualFilling (dualFilling A)=A := by
  funext c
  simp only [dualFilling,reflectCell_twice,neg_neg]

lemma reflectRegion_convex {B : ℕ} {P : Set (HookGrid B)} (h : RegionConvex P) : RegionConvex (reflectRegion P) := by
  intro a b z ha hb haz hzb
  exact h (reflectCell b) (reflectCell a) (reflectCell z) hb ha
    (reflectCell_le.mpr hzb) (reflectCell_le.mpr haz)

lemma holeOrdered_dual {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c : HookGrid B}
    (h : HoleOrdered P A c) : HoleOrdered (reflectRegion P) (dualFilling A) (reflectCell c) := by
  have hne : ∀ a : HookGrid B,a≠reflectCell c → reflectCell a≠c := by
    intro a ha he
    apply ha
    have hh:=congrArg reflectCell he
    simpa only [reflectCell_twice] using hh
  constructor
  · intro a b ha hb han hbn hr hc
    have hrow : (reflectCell b).1=(reflectCell a).1:=congrArg Fin.rev hr.symm
    have hcol : (reflectCell b).2.val<(reflectCell a).2.val:=
      Fin.rev_lt_rev.mpr hc
    have hh:=h.1 (reflectCell b) (reflectCell a) hb ha (hne b hbn) (hne a han) hrow hcol
    change -A (reflectCell a)< -A (reflectCell b)
    omega
  · intro a b ha hb han hbn hc hr
    have hcol : (reflectCell b).2=(reflectCell a).2:=congrArg Fin.rev hc.symm
    have hrow : (reflectCell b).1.val<(reflectCell a).1.val:=
      Fin.rev_lt_rev.mpr hr
    have hh:=h.2 (reflectCell b) (reflectCell a) hb ha (hne b hbn) (hne a han) hcol hrow
    change -A (reflectCell a)≤ -A (reflectCell b)
    omega

lemma holeOrdered_dual_iff {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c : HookGrid B} :
    HoleOrdered (reflectRegion P) (dualFilling A) (reflectCell c) ↔ HoleOrdered P A c := by
  constructor
  · intro h
    simpa only [reflectRegion_twice,dualFilling_twice,reflectCell_twice] using holeOrdered_dual h
  · exact holeOrdered_dual

lemma dualFilling_update {B : ℕ} (A : Filling B) (c : HookGrid B) (v : ℤ) :
    dualFilling (Function.update A c v)=Function.update (dualFilling A) (reflectCell c) (-v) := by
  funext a
  by_cases ha : a=reflectCell c
  · subst a
    simp only [dualFilling,reflectCell_twice,Function.update_self]
  · have hn : reflectCell a≠c:=by
      intro he
      apply ha
      have hh:=congrArg reflectCell he
      simpa only [reflectCell_twice] using hh
    simp only [dualFilling,Function.update_of_ne hn,Function.update_of_ne ha]

lemma dualFilling_holeSlide {B : ℕ} (A : Filling B) (c d : HookGrid B) (s : ℤ) :
    dualFilling (holeSlide A c d s)=holeSlide (dualFilling A) (reflectCell c) (reflectCell d) (-s) := by
  unfold holeSlide
  rw [dualFilling_update,dualFilling_update]
  simp only [dualFilling,reflectCell_twice]

lemma reflect_left_to_right {B : ℕ} {c d : HookGrid B} (h : leftCell c=some d) :
    rightCell (reflectCell c)=some (reflectCell d) := by
  obtain ⟨hr,hcol⟩:=leftCell_spec h
  unfold rightCell
  have hc:=c.2.isLt
  have hd:=d.2.isLt
  have hp : (reflectCell c).2.val+1<B:=by
    simp only [reflectCell,Fin.val_rev]
    omega
  rw [dif_pos hp]
  congr 1
  apply Prod.ext
  · exact congrArg Fin.rev hr.symm
  · apply Fin.ext
    simp only [reflectCell,Fin.val_rev]
    omega

lemma reflect_up_to_down {B : ℕ} {c d : HookGrid B} (h : upCell c=some d) :
    downCell (reflectCell c)=some (reflectCell d) := by
  obtain ⟨hrow,hc⟩:=upCell_spec h
  unfold downCell
  have hcr:=c.1.isLt
  have hdr:=d.1.isLt
  have hp : (reflectCell c).1.val+1<B:=by
    simp only [reflectCell,Fin.val_rev]
    omega
  rw [dif_pos hp]
  congr 1
  apply Prod.ext
  · apply Fin.ext
    simp only [reflectCell,Fin.val_rev]
    omega
  · exact congrArg Fin.rev hc.symm

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HoleTableauReflection
-- END Solutions.HoleTableauReflection

-- BEGIN Solutions.HoleTableauBackwardSlides
section p2mFlat_Solutions_HoleTableauBackwardSlides

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma reflected_down_predecessor {B : ℕ} {c e : HookGrid B} (h : downCell (reflectCell c)=some e) :
    upCell c=some (reflectCell e) := by
  have hh:=reflect_up_to_down (upCell_of_down h)
  rw [reflectCell_twice] at hh
  exact upCell_of_down hh

lemma reflected_right_predecessor {B : ℕ} {c e : HookGrid B} (h : rightCell (reflectCell c)=some e) :
    leftCell c=some (reflectCell e) := by
  have hh:=reflect_left_to_right (leftCell_of_right h)
  rw [reflectCell_twice] at hh
  exact leftCell_of_right hh

/-  Backward maximum slides are the rotated, negated versions of the
forward minimum slides. Ordinary tableau comparisons are preserved. -/
lemma leftSlide_holeOrdered {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : leftCell c=some d)
    (hchoice : ∀ e : HookGrid B,upCell c=some e → e∈P → A e≤A d) (special : ℤ) :
    HoleOrdered P (holeSlide A c d special) d := by
  apply holeOrdered_dual_iff.mp
  rw [dualFilling_holeSlide]
  have hcp : reflectCell c∈reflectRegion P:=by simpa only [reflectRegion,Set.mem_setOf_eq,reflectCell_twice] using hc
  have hdp' : reflectCell d∈reflectRegion P:=by simpa only [reflectRegion,Set.mem_setOf_eq,reflectCell_twice] using hdp
  apply rightSlide_holeOrdered (reflectRegion_convex hP) (holeOrdered_dual ho) hcp hdp' (reflect_left_to_right hd)
  intro e he heP
  have hh:=hchoice (reflectCell e) (reflected_down_predecessor he) heP
  change -A (reflectCell (reflectCell d))≤ -A (reflectCell e)
  rw [reflectCell_twice]
  omega

lemma upSlide_holeOrdered {B : ℕ} {P : Set (HookGrid B)} {A : Filling B} {c d : HookGrid B}
    (hP : RegionConvex P) (ho : HoleOrdered P A c) (hc : c∈P) (hdp : d∈P)
    (hd : upCell c=some d)
    (hchoice : ∀ e : HookGrid B,leftCell c=some e → e∈P → A e<A d) (special : ℤ) :
    HoleOrdered P (holeSlide A c d special) d := by
  apply holeOrdered_dual_iff.mp
  rw [dualFilling_holeSlide]
  have hcp : reflectCell c∈reflectRegion P:=by simpa only [reflectRegion,Set.mem_setOf_eq,reflectCell_twice] using hc
  have hdp' : reflectCell d∈reflectRegion P:=by simpa only [reflectRegion,Set.mem_setOf_eq,reflectCell_twice] using hdp
  apply downSlide_holeOrdered (reflectRegion_convex hP) (holeOrdered_dual ho) hcp hdp' (reflect_up_to_down hd)
  intro e he heP
  have hh:=hchoice (reflectCell e) (reflected_right_predecessor he) heP
  change -A (reflectCell (reflectCell d))< -A (reflectCell e)
  rw [reflectCell_twice]
  omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HoleTableauBackwardSlides
-- END Solutions.HoleTableauBackwardSlides

-- BEGIN Solutions.HookContentBackwardOrder
section p2mFlat_Solutions_HookContentBackwardOrder

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma leftCell_processed_floor {B : ℕ} (nu : YoungDiagram) (start c d : HookGrid B)
    (hd : leftCell c=some d) (hp : d∈processedRegion B nu (cellCode start)) :
    start.2.val<c.2.val := by
  have hh:=(leftCell_spec hd).2
  by_contra hn
  have hcol : d.2.val<start.2.val:=by omega
  have hc:=cellCode_lt_of_col_lt hcol
  have hp':=hp.2
  omega

lemma backwardStep_holeOrdered {B : ℕ} (nu : YoungDiagram) (start : HookGrid B) (state : JTState B)
    (hp : state.2∈processedRegion B nu (cellCode start))
    (hn : (backwardStep start (diagramHookGrid B nu) state).2∈processedRegion B nu (cellCode start))
    (ho : HoleOrdered (processedRegion B nu (cellCode start)) (shiftedFilling state.1) state.2) :
    HoleOrdered (processedRegion B nu (cellCode start))
      (shiftedFilling (backwardStep start (diagramHookGrid B nu) state).1)
      (backwardStep start (diagramHookGrid B nu) state).2 := by
  have hout:=backwardStep_detailedResult start (diagramHookGrid B nu) state
  generalize he : backwardStep start (diagramHookGrid B nu) state=out at hout hn ⊢
  cases hout with
  | fixed=>exact ho
  | left d hd hg hfloor hchoice=>
    dsimp only at hn ⊢
    rw [leftMove_shifted_function state.1 hd]
    apply leftSlide_holeOrdered (processedRegion_convex B nu _) ho hp hn hd
    intro e he hep
    exact (backwardChoice_shifted state.1 hd he).mp (hchoice e he (processedRegion_present B nu _ e hep))
  | up d hd hg hchoice=>
    dsimp only at hn ⊢
    rw [upMove_shifted_function state.1 hd]
    apply upSlide_holeOrdered (processedRegion_convex B nu _) ho hp hn hd
    intro e he hep
    have hh:=hchoice e (leftCell_processed_floor nu start state.2 e he hep) he
      (processedRegion_present B nu _ e hep)
    have hlc:=leftCell_content he
    have huc:=upCell_content hd
    dsimp only [shiftedFilling]
    omega

/-  On a reverse path reaching the distinguished cell, the unprocessed
suffix remains a semistandard tableau after that cell is removed. -/
lemma backwardRun_regionOrdered_of_reaches {B : ℕ} (nu : YoungDiagram) (start finish : HookGrid B)
    (T : Filling B) (hf : diagramHookGrid B nu finish=true)
    (hreach : (backwardRun start (diagramHookGrid B nu) T finish).2=start)
    (horder : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling T)) :
    RegionOrdered (processedRegion B nu (cellCode start+1))
      (shiftedFilling (backwardRun start (diagramHookGrid B nu) T finish).1) := by
  let grid:=diagramHookGrid B nu
  let f:=backwardStep start grid
  let S : ℕ → JTState B:=fun t=>f^[t] (T,finish)
  have hp : ∀ t,t≤2*B → (S t).2∈processedRegion B nu (cellCode start) := by
    intro t ht
    exact ⟨of_decide_eq_true (backward_iterate_present start grid (T,finish) hf t),
      cellCode_mono (backward_iterate_between start grid T finish hreach t ht).1⟩
  have hi : ∀ t,t≤2*B → HoleOrdered (processedRegion B nu (cellCode start)) (shiftedFilling (S t).1) (S t).2 := by
    intro t
    induction t with
    | zero=>intro ht;exact ⟨fun a b ha hb _ _=>horder.1 a b ha hb,fun a b ha hb _ _=>horder.2 a b ha hb⟩
    | succ t ih=>
      intro ht
      have ht' : t≤2*B:=by omega
      have hstep : S (t+1)=f (S t):=Function.iterate_succ_apply' f t (T,finish)
      rw [hstep]
      exact backwardStep_holeOrdered nu start (S t) (hp t ht') (by change (f (S t)).2∈_;rw [← hstep];exact hp (t+1) ht) (ih ht')
  have hh:=hi (2*B) le_rfl
  change HoleOrdered _ (shiftedFilling (backwardRun start grid T finish).1) (backwardRun start grid T finish).2 at hh
  rw [hreach] at hh
  have hsubset : processedRegion B nu (cellCode start+1) ⊆ processedRegion B nu (cellCode start):=
    fun a ha=>⟨ha.1,by have h:=ha.2;omega⟩
  have hne : ∀ a∈processedRegion B nu (cellCode start+1),a≠start:=by
    intro a ha he
    subst a
    have hh:=ha.2
    omega
  exact ⟨fun a b ha hb=>hh.1 a b (hsubset ha) (hsubset hb) (hne a ha) (hne b hb),
    fun a b ha hb=>hh.2 a b (hsubset ha) (hsubset hb) (hne a ha) (hne b hb)⟩

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBackwardOrder
-- END Solutions.HookContentBackwardOrder

-- BEGIN Solutions.HookContentReverseStepInverse
section p2mFlat_Solutions_HookContentReverseStepInverse

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma backwardStep_forward_inverse {B : ℕ} (nu : YoungDiagram) (start : HookGrid B) (state : JTState B)
    (hp : state.2∈processedRegion B nu (cellCode start))
    (hn : (backwardStep start (diagramHookGrid B nu) state).2∈processedRegion B nu (cellCode start))
    (ho : HoleOrdered (processedRegion B nu (cellCode start)) (shiftedFilling state.1) state.2)
    (hleft : ∀ d,d∈processedRegion B nu (cellCode start) → leftCell state.2=some d → state.1 d ≤ state.1 state.2)
    (hup : ∀ d,d∈processedRegion B nu (cellCode start) → upCell state.2=some d → state.1 d < state.1 state.2) :
    backwardStep start (diagramHookGrid B nu) state=state ∨
      jtStep (diagramHookGrid B nu) (backwardStep start (diagramHookGrid B nu) state)=state := by
  have hout:=backwardStep_result start (diagramHookGrid B nu) state
  generalize heq : backwardStep start (diagramHookGrid B nu) state=out at hout hn ⊢
  cases hout with
  | fixed=>exact Or.inl rfl
  | left d hd hg=>
    right
    dsimp only at hn ⊢
    exact leftMove_forward (diagramHookGrid B nu) state.1 state.2 d hd (processedRegion_present B nu _ _ hp)
      (hleft d hn hd) (by
        intro e he hge
        have hdc:=leftCell_spec hd
        have hec:=downCell_spec he
        have hde : d ≤ e:=⟨by change d.1.val ≤ e.1.val;omega,hec.2.ge⟩
        have hep:=processedRegion_upward B nu _ d hn e hde hge
        have hehole : e≠state.2:=by
          intro hh
          have hv:=congrArg (fun c : HookGrid B=>c.2.val) hh
          have hv':=congrArg Fin.val hec.2
          omega
        have hh:=ho.2 d e hn hep (Ne.symm (leftCell_ne hd)) hehole hec.2.symm (by omega)
        dsimp only [shiftedFilling,cellContent] at hh
        have hrv : (e.1.val : ℤ)=(d.1.val : ℤ)+1:=by exact_mod_cast hec.1
        have hcv:=congrArg Fin.val hec.2
        omega)
  | up d hd hg=>
    right
    dsimp only at hn ⊢
    exact upMove_forward (diagramHookGrid B nu) state.1 state.2 d hd (processedRegion_present B nu _ _ hp)
      (hup d hn hd) (by
        intro e he hge
        have hdc:=upCell_spec hd
        have hec:=rightCell_spec he
        have hde : d ≤ e:=⟨hec.1.ge,by change d.2.val ≤ e.2.val;omega⟩
        have hep:=processedRegion_upward B nu _ d hn e hde hge
        have hehole : e≠state.2:=by
          intro hh
          have hv:=congrArg (fun c : HookGrid B=>c.1.val) hh
          have hv':=congrArg Fin.val hec.1
          omega
        have hh:=ho.1 d e hn hep (Ne.symm (upCell_ne hd)) hehole hec.1.symm (by omega)
        dsimp only [shiftedFilling,cellContent] at hh
        have hcv : (e.2.val : ℤ)=(d.2.val : ℤ)+1:=by exact_mod_cast hec.2
        have hrv:=congrArg Fin.val hec.1
        omega)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReverseStepInverse
-- END Solutions.HookContentReverseStepInverse

-- BEGIN Solutions.HookContentReverseRunGeometry
section p2mFlat_Solutions_HookContentReverseRunGeometry

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma shiftedRegion_product_weak {B : ℕ} (P : Set (HookGrid B)) (hP : RegionConvex P) (T : Filling B)
    (ho : RegionOrdered P (shiftedFilling T)) (a c : HookGrid B) (ha : a∈P) (hc : c∈P) (hac : a ≤ c) : T a ≤ T c := by
  by_cases hr : a.1=c.1
  · have hh:=shiftedRegion_row_weak P hP T ho a.1 a.2 c.2 hac.2 ha (by simpa only [hr] using hc)
    change T a ≤ T (a.1,c.2) at hh
    have he : (a.1,c.2)=c:=Prod.ext hr rfl
    rw [he] at hh
    exact hh
  · have hlt : a.1.val < c.1.val:=by
      have hh : a.1.val ≤ c.1.val:=hac.1
      have hn : a.1.val≠c.1.val:=by intro he;exact hr (Fin.ext he)
      omega
    exact (shiftedRegion_product_strict P hP T ho a c ha hc hac hlt).le

lemma regionOrdered_jtStep_fixed {B : ℕ} (nu : YoungDiagram) (start c : HookGrid B) (T : Filling B)
    (hc : c∈processedRegion B nu (cellCode start))
    (ho : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling T)) :
    jtStep (diagramHookGrid B nu) (T,c)=(T,c) := by
  apply (jtStep_fixed_iff_stop _ _).mpr
  constructor
  · cases he : rightCell c with
    | none=>simp only [neighbor,le_top]
    | some e=>
      cases hg : diagramHookGrid B nu e with
      | false=>simp only [neighbor,hg,cond_false,le_top]
      | true=>
        have hcoords:=rightCell_spec he
        have hce : c ≤ e:=⟨hcoords.1.ge,by change c.2.val ≤ e.2.val;omega⟩
        have hep:=processedRegion_upward B nu _ c hc e hce hg
        have hh:=shiftedRegion_product_weak _ (processedRegion_convex B nu _) T ho c e hc hep hce
        simpa only [neighbor,hg,cond_true,WithTop.coe_le_coe] using hh
  · cases he : downCell c with
    | none=>simp only [neighbor,WithTop.coe_lt_top]
    | some e=>
      cases hg : diagramHookGrid B nu e with
      | false=>simp only [neighbor,hg,cond_false,WithTop.coe_lt_top]
      | true=>
        have hcoords:=downCell_spec he
        have hce : c ≤ e:=⟨by change c.1.val ≤ e.1.val;omega,hcoords.2.ge⟩
        have hep:=processedRegion_upward B nu _ c hc e hce hg
        have hh:=shiftedRegion_col_strict _ T ho c e hc hep hcoords.2.symm (by omega)
        simpa only [neighbor,hg,cond_true,WithTop.coe_lt_coe] using hh

lemma backward_iterate_holeOrdered_of_reaches {B : ℕ} (nu : YoungDiagram) (start finish : HookGrid B) (T : Filling B)
    (hf : diagramHookGrid B nu finish=true)
    (hreach : (backwardRun start (diagramHookGrid B nu) T finish).2=start)
    (ho : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling T)) :
    ∀ t,t ≤ 2*B → HoleOrdered (processedRegion B nu (cellCode start))
      (shiftedFilling (((backwardStep start (diagramHookGrid B nu))^[t]) (T,finish)).1)
      (((backwardStep start (diagramHookGrid B nu))^[t]) (T,finish)).2 := by
  let f:=backwardStep start (diagramHookGrid B nu)
  have hp : ∀ t,t ≤ 2*B → (f^[t] (T,finish)).2∈processedRegion B nu (cellCode start):=by
    intro t ht
    exact ⟨of_decide_eq_true (backward_iterate_present start _ (T,finish) hf t),
      cellCode_mono (backward_iterate_between start _ T finish hreach t ht).1⟩
  intro t
  induction t with
  | zero=>intro ht;exact ⟨fun a b ha hb _ _=>ho.1 a b ha hb,fun a b ha hb _ _=>ho.2 a b ha hb⟩
  | succ t ih=>
    intro ht
    have ht' : t ≤ 2*B:=by omega
    rw [Function.iterate_succ_apply']
    exact backwardStep_holeOrdered nu start _ (hp t ht')
      (by simpa only [Function.iterate_succ_apply'] using hp (t+1) ht) (ih ht')

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReverseRunGeometry
-- END Solutions.HookContentReverseRunGeometry


-- BEGIN Solutions.BoundedIteratePartialInverse
section p2mFlat_Solutions_BoundedIteratePartialInverse

set_option autoImplicit false
namespace RandomDimReduction.Channel

lemma iterate_partial_inverse_bounded {X : Type} (f g : X → X) (x : X) (N : ℕ)
    (hg : g x=x)
    (hi : ∀ n < N,f ((f^[n]) x)=(f^[n]) x ∨ g (f ((f^[n]) x))=(f^[n]) x) :
    ∀ n ≤ N,(g^[n]) ((f^[n]) x)=x := by
  intro n
  induction n with
  | zero=>intro hn;rfl
  | succ n ih=>
    intro hn
    rw [Function.iterate_succ_apply' f]
    rcases hi n (by omega) with he|he
    · rw [he,Function.iterate_succ_apply' g,ih (by omega),hg]
    · rw [Function.iterate_succ_apply g,he,ih (by omega)]

end RandomDimReduction.Channel
end p2mFlat_Solutions_BoundedIteratePartialInverse
-- END Solutions.BoundedIteratePartialInverse

-- BEGIN Solutions.HookContentReverseRunInverse
section p2mFlat_Solutions_HookContentReverseRunInverse

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  A full inverse slide, chosen on a sorted suffix and reaching its
specified start, is undone by the forward jeu de taquin run. -/
lemma jtRun_backwardRun_inverse {B : ℕ} (nu : YoungDiagram) (start finish : HookGrid B) (T : Filling B)
    (hf : diagramHookGrid B nu finish=true)
    (hreach : (backwardRun start (diagramHookGrid B nu) T finish).2=start)
    (ho : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling T)) :
    jtRun (diagramHookGrid B nu) (backwardRun start (diagramHookGrid B nu) T finish).1 start=(T,finish) := by
  let grid:=diagramHookGrid B nu
  let f:=backwardStep start grid
  let g:=jtStep grid
  have hsf : start ≤ finish:=(backward_iterate_between start grid T finish hreach 0 (by omega)).1
  have hfinish : finish∈processedRegion B nu (cellCode start):=⟨of_decide_eq_true hf,cellCode_mono hsf⟩
  have hp : ∀ t,t ≤ 2*B → (f^[t] (T,finish)).2∈processedRegion B nu (cellCode start):=by
    intro t ht
    exact ⟨of_decide_eq_true (backward_iterate_present start grid (T,finish) hf t),
      cellCode_mono (backward_iterate_between start grid T finish hreach t ht).1⟩
  have hfix : g (T,finish)=(T,finish):=regionOrdered_jtStep_fixed nu start finish T hfinish ho
  have hi : ∀ t < 2*B,f (f^[t] (T,finish))=f^[t] (T,finish) ∨
      g (f (f^[t] (T,finish)))=f^[t] (T,finish):=by
    intro t ht
    have ht' : t ≤ 2*B:=by omega
    have holet:=backward_iterate_holeOrdered_of_reaches nu start finish T hf hreach ho t ht'
    have hbetween:=backward_iterate_between start grid T finish hreach t ht'
    have hag:=backward_iterate_NWAgreement start grid (T,finish) t
    have hspec:=backward_iterate_special start grid (T,finish) t
    apply backwardStep_forward_inverse nu start _ (hp t ht')
      (by simpa only [Function.iterate_succ_apply'] using hp (t+1) (by omega)) holet
    · intro d hdp hd
      have hcoords:=leftCell_spec hd
      have hdc : d ≤ (f^[t] (T,finish)).2:=⟨hcoords.1.le,by change d.2.val ≤ (f^[t] (T,finish)).2.2.val;omega⟩
      have hdne : d≠(f^[t] (T,finish)).2:=Ne.symm (leftCell_ne hd)
      rw [hag d hdc hdne,hspec]
      exact shiftedRegion_product_weak _ (processedRegion_convex B nu _) T ho d finish hdp hfinish (hdc.trans hbetween.2)
    · intro d hdp hd
      have hcoords:=upCell_spec hd
      have hdc : d ≤ (f^[t] (T,finish)).2:=⟨by change d.1.val ≤ (f^[t] (T,finish)).2.1.val;omega,hcoords.2.le⟩
      have hdne : d≠(f^[t] (T,finish)).2:=Ne.symm (upCell_ne hd)
      rw [hag d hdc hdne,hspec]
      apply shiftedRegion_product_strict _ (processedRegion_convex B nu _) T ho d finish hdp hfinish (hdc.trans hbetween.2)
      have hr : (f^[t] (T,finish)).2.1.val ≤ finish.1.val:=hbetween.2.1
      omega
  have hh:=iterate_partial_inverse_bounded f g (T,finish) (2*B) hfix hi (2*B) le_rfl
  have hpair : (f^[2*B] (T,finish))=((backwardRun start grid T finish).1,start):=
    Prod.ext rfl hreach
  rw [hpair] at hh
  exact hh

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReverseRunInverse
-- END Solutions.HookContentReverseRunInverse


-- BEGIN Solutions.GridParentWords
section p2mFlat_Solutions_GridParentWords

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def IsGridParent {B : ℕ} (f : HookGrid B → HookGrid B) : Prop :=
  ∀ c,f c=c ∨ ((f c).1=c.1 ∧ (f c).2.val+1=c.2.val) ∨
    ((f c).1.val+1=c.1.val ∧ (f c).2=c.2)

/-  Right=0, end=1, down=2. Thus right extensions precede their prefix,
while down extensions follow it, as required in Definition P. -/
def outwardWord {B : ℕ} (f : HookGrid B → HookGrid B) : ℕ → HookGrid B → List (Fin 3)
  | 0,c=>[]
  | n+1,c=>if f c=c then [] else outwardWord f n (f c)++[if (f c).1=c.1 then 0 else 2]

lemma backwardParent_grid {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B) :
    IsGridParent (backwardParent start grid T) := by
  intro c
  have hout:=backwardStep_result start grid (T,c)
  dsimp only [backwardParent]
  generalize he : backwardStep start grid (T,c)=out at hout ⊢
  change out.2=c ∨ (out.2.1=c.1 ∧ out.2.2.val+1=c.2.val) ∨ (out.2.1.val+1=c.1.val ∧ out.2.2=c.2)
  cases hout with
  | fixed=>exact Or.inl rfl
  | left d hd hg=>exact Or.inr (Or.inl (leftCell_spec hd))
  | up d hd hg=>exact Or.inr (Or.inr (upCell_spec hd))

def backwardPathKey {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B) (c : HookGrid B) : List (Fin 3) :=
  outwardWord (backwardParent start grid T) (2*B) c++[1]

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridParentWords
-- END Solutions.GridParentWords

-- BEGIN Solutions.HookContentCandidates
section p2mFlat_Solutions_HookContentCandidates

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  HC*1 records a candidate in row r at column j-H(r,j), where H(r,j)≤0. -/
def IsCandidate {B : ℕ} (start : HookGrid B) (H : Filling B) (c : HookGrid B) : Prop :=
  start.1.val≤c.1.val ∧ start.2.val≤c.2.val ∧
    H (c.1,start.2)=(start.2.val : ℤ)-(c.2.val : ℤ)

def candidateSet {B : ℕ} (nu : YoungDiagram) (start : HookGrid B) (H : Filling B) : Finset (HookGrid B) :=
  Finset.univ.filter (fun c=>(c.1.val,c.2.val)∈nu ∧ IsCandidate start H c)

lemma mem_candidateSet {B : ℕ} (nu : YoungDiagram) (start : HookGrid B) (H : Filling B) (c : HookGrid B) :
    c∈candidateSet nu start H ↔ (c.1.val,c.2.val)∈nu ∧ IsCandidate start H c := by
  simp only [candidateSet,Finset.mem_filter,Finset.mem_univ,true_and]

lemma colLen_le_cellCard (nu : YoungDiagram) (j : ℕ) : nu.colLen j≤nu.cells.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (by intro c hc;exact (Finset.mem_filter.mp hc).1)

lemma rowLen_le_cellCard (nu : YoungDiagram) (i : ℕ) : nu.rowLen i≤nu.cells.card := by
  rw [YoungDiagram.rowLen_eq_card]
  exact Finset.card_le_card (by intro c hc;exact (Finset.mem_filter.mp hc).1)

/-  Every nonpositive hook entry below the distinguished cell specifies an
actual diagram cell; the arm bound prevents it leaving the row. -/
lemma candidate_of_hook_entry {B : ℕ} (nu : YoungDiagram) (hB : nu.cells.card≤B)
    (start : HookGrid B) (H : Filling B) (hH : IsHookTabloid nu H) (r : Fin B)
    (hr : start.1.val≤r.val) (hm : (r.val,start.2.val)∈nu) (he : H (r,start.2)≤0) :
    ∃ c : HookGrid B,c.1=r ∧ c∈candidateSet nu start H := by
  let v : ℤ:=(start.2.val : ℤ)-H (r,start.2)
  have hv0 : 0≤v:=by dsimp only [v];omega
  have hb:=hH (r,start.2) hm
  have hvlen : v<(nu.rowLen r.val : ℤ):=by dsimp only [v];dsimp only at hb;omega
  have hlen:= (rowLen_le_cellCard nu r.val).trans hB
  have hvB : v.toNat<B:=by
    have hcast : (v.toNat : ℤ)=v:=Int.toNat_of_nonneg hv0
    omega
  let c : HookGrid B:=(r,⟨v.toNat,hvB⟩)
  refine ⟨c,rfl,(mem_candidateSet nu start H c).mpr ⟨?_,hr,?_,?_⟩⟩
  · apply YoungDiagram.mem_iff_lt_rowLen.mpr
    change v.toNat<nu.rowLen r.val
    have hcast : (v.toNat : ℤ)=v:=Int.toNat_of_nonneg hv0
    omega
  · change start.2.val≤v.toNat
    have hcast : (v.toNat : ℤ)=v:=Int.toNat_of_nonneg hv0
    dsimp only [v] at hcast
    omega
  · change H (r,start.2)=(start.2.val : ℤ)-(v.toNat : ℤ)
    rw [Int.toNat_of_nonneg hv0]
    dsimp only [v]
    omega

/-  The bottommost cell of the distinguished column has a nonpositive
hook entry, so HC* always has at least one candidate. -/
lemma candidateSet_nonempty {B : ℕ} (nu : YoungDiagram) (hB : nu.cells.card≤B)
    (start : HookGrid B) (hs : (start.1.val,start.2.val)∈nu)
    (H : Filling B) (hH : IsHookTabloid nu H) : (candidateSet nu start H).Nonempty := by
  have hstart:=YoungDiagram.mem_iff_lt_colLen.mp hs
  have hlen:= (colLen_le_cellCard nu start.2.val).trans hB
  let r : Fin B:=⟨nu.colLen start.2.val-1,by omega⟩
  have hr : start.1.val≤r.val:=by dsimp only [r];omega
  have hm : (r.val,start.2.val)∈nu:=YoungDiagram.mem_iff_lt_colLen.mpr (by dsimp only [r];omega)
  have he : H (r,start.2)≤0:=by
    have hh:=(hH (r,start.2) hm).2
    dsimp only [r] at hh ⊢
    omega
  obtain ⟨c,hcr,hc⟩:=candidate_of_hook_entry nu hB start H hH r hr hm he
  exact ⟨c,hc⟩

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentCandidates
-- END Solutions.HookContentCandidates

-- BEGIN Solutions.HookContentFirstCandidate
section p2mFlat_Solutions_HookContentFirstCandidate

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  HC*1 chooses the first candidate path in the source's planar order.
Lexicographic keys use Right<End<Down; endpoint uniqueness holds whenever
all candidate paths reach the distinguished cell. -/
def firstCandidate {B : ℕ} (nu : YoungDiagram) (T H : Filling B) (start : HookGrid B) : HookGrid B :=
  if h : (candidateSet nu start H).Nonempty then
    Classical.choose (Finset.exists_min_image (candidateSet nu start H)
      (backwardPathKey start (diagramHookGrid B nu) T) h)
  else start

lemma firstCandidate_mem {B : ℕ} (nu : YoungDiagram) (T H : Filling B) (start : HookGrid B)
    (h : (candidateSet nu start H).Nonempty) : firstCandidate nu T H start∈candidateSet nu start H := by
  unfold firstCandidate
  rw [dif_pos h]
  exact (Classical.choose_spec (Finset.exists_min_image (candidateSet nu start H)
    (backwardPathKey start (diagramHookGrid B nu) T) h)).1

lemma firstCandidate_key_le {B : ℕ} (nu : YoungDiagram) (T H : Filling B) (start : HookGrid B)
    (c : HookGrid B) (hc : c∈candidateSet nu start H) :
    backwardPathKey start (diagramHookGrid B nu) T (firstCandidate nu T H start)≤
      backwardPathKey start (diagramHookGrid B nu) T c := by
  have h : (candidateSet nu start H).Nonempty:=⟨c,hc⟩
  unfold firstCandidate
  rw [dif_pos h]
  exact (Classical.choose_spec (Finset.exists_min_image (candidateSet nu start H)
    (backwardPathKey start (diagramHookGrid B nu) T) h)).2 c hc

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentFirstCandidate
-- END Solutions.HookContentFirstCandidate

-- BEGIN Solutions.HookContentHookInverse
section p2mFlat_Solutions_HookContentHookInverse

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  HC*2 shifts the distinguished hook column downward, subtracts one,
and clears the distinguished entry. -/
def hookUnupdate {B : ℕ} (H : Filling B) (start finish : HookGrid B) (c : HookGrid B) : ℤ :=
  if c=start then 0 else
  if h : c.2=start.2 ∧ start.1.val<c.1.val ∧ c.1.val≤finish.1.val then
    H (⟨c.1.val-1,by have hc:=c.1.isLt;omega⟩,c.2)-1
  else H c

lemma hookUnupdate_update {B : ℕ} (H : Filling B) (start finish : HookGrid B)
    (hr : start.1.val≤finish.1.val)
    (hl : H (finish.1,start.2)=(start.2.val : ℤ)-(finish.2.val : ℤ)) :
    hookUpdate (hookUnupdate H start finish) start finish=H := by
  funext c
  unfold hookUpdate
  split_ifs with hm he
  · unfold hookUnupdate
    let d : HookGrid B:=(⟨c.1.val+1,by have hf:=finish.1.isLt;omega⟩,c.2)
    have hdn : d≠start:=by
      intro hh
      have hv:=congrArg (fun z : HookGrid B=>z.1.val) hh
      dsimp only [d] at hv
      omega
    have hdp : d.2=start.2 ∧ start.1.val<d.1.val ∧ d.1.val≤finish.1.val := by
      dsimp only [d]
      exact ⟨hm.1,by omega,by omega⟩
    change (if d=start then 0 else if h : d.2=start.2 ∧ start.1.val<d.1.val ∧ d.1.val≤finish.1.val then
      H (⟨d.1.val-1,by have hd:=d.1.isLt;omega⟩,d.2)-1 else H d)+1=H c
    rw [if_neg hdn,dif_pos hdp]
    have hd : (⟨d.1.val-1,by have hd:=d.1.isLt;omega⟩ : Fin B)=c.1:=by
      apply Fin.ext
      dsimp only [d]
      omega
    rw [hd]
    change H c-1+1=H c
    omega
  · subst c
    exact hl.symm
  · unfold hookUnupdate
    have hcn : c≠start:=by
      intro hh
      subst c
      by_cases hv : start.1.val=finish.1.val
      · exact he (Prod.ext (Fin.ext hv) rfl)
      · exact hm ⟨rfl,le_rfl,by omega⟩
    rw [if_neg hcn]
    have hn : ¬(c.2=start.2 ∧ start.1.val<c.1.val ∧ c.1.val≤finish.1.val):=by
      intro hh
      by_cases hv : c.1.val=finish.1.val
      · exact he (Prod.ext (Fin.ext hv) hh.1)
      · exact hm ⟨hh.1,by omega,by omega⟩
    rw [dif_neg hn]

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentHookInverse
-- END Solutions.HookContentHookInverse


-- BEGIN Solutions.HookContentProcessInverse
section p2mFlat_Solutions_HookContentProcessInverse

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def reverseWithEndpoint {B : ℕ} (grid : HookGrid B → Bool) (state : HCState B) (start finish : HookGrid B) : HCState B :=
  ((backwardRun start grid state.1 finish).1,hookUnupdate state.2 start finish)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentProcessInverse
-- END Solutions.HookContentProcessInverse

-- BEGIN Solutions.HookContentInverseAlgorithm
section p2mFlat_Solutions_HookContentInverseAlgorithm

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  The actual HC*1--HC*2 operation, using the first candidate path rather
than an externally supplied endpoint. Absent padding cells do nothing. -/
def backwardProcess (B : ℕ) (nu : YoungDiagram) (state : HCState B) (start : HookGrid B) : HCState B :=
  bif diagramHookGrid B nu start then
    reverseWithEndpoint (diagramHookGrid B nu) state start (firstCandidate nu state.1 state.2 start)
  else state

/-  The reverse algorithm visits diagram cells in ascending column order. -/
def backwardAlgorithm {B : ℕ} (nu : YoungDiagram) (state : HCState B) : HCState B :=
  (gridOrder B).reverse.foldl (backwardProcess B nu) state

lemma backwardProcess_present {B : ℕ} (nu : YoungDiagram) (state : HCState B) (start : HookGrid B)
    (hs : diagramHookGrid B nu start=true) :
    backwardProcess B nu state start=
      reverseWithEndpoint (diagramHookGrid B nu) state start (firstCandidate nu state.1 state.2 start) := by
  unfold backwardProcess
  rw [hs]
  first | rfl | simp only [cond_true,cond_false]

lemma backwardProcess_absent {B : ℕ} (nu : YoungDiagram) (state : HCState B) (start : HookGrid B)
    (hs : diagramHookGrid B nu start=false) : backwardProcess B nu state start=state := by
  unfold backwardProcess
  rw [hs]
  first | rfl | simp only [cond_true,cond_false]

/-  Once the critical first-candidate statement is established, one HC*
stage exactly undoes the corresponding HC stage. -/
end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentInverseAlgorithm
-- END Solutions.HookContentInverseAlgorithm

-- BEGIN Solutions.HookContentPathOrder
section p2mFlat_Solutions_HookContentPathOrder

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  A fork with the first path on the right precedes a downward fork. This
is case (a) of the source's Definition P. -/
lemma pathKey_right_before_down (u p q : List (Fin 3)) :
    (u++0::p++[1])<(u++2::q++[1]) := by
  change List.Lex (· < ·) _ _
  have h : List.Lex (· < ·) ((0 : Fin 3)::(p++[1])) (2::(q++[1])):=List.Lex.rel (by decide)
  simpa only [List.append_assoc,List.cons_append] using List.Lex.append_left (· < ·) h u

/-  A path extended to the right precedes the path ending at its prefix:
case (c) of Definition P. -/
lemma pathKey_right_before_end (u p : List (Fin 3)) :
    (u++0::p++[1])<(u++[1]) := by
  change List.Lex (· < ·) _ _
  have h : List.Lex (· < ·) ((0 : Fin 3)::(p++[1])) [1]:=List.Lex.rel (by decide)
  simpa only [List.append_assoc,List.cons_append] using List.Lex.append_left (· < ·) h u

/-  A path ending at a prefix precedes its downward extension: case (b)
of Definition P. -/
lemma pathKey_end_before_down (u q : List (Fin 3)) :
    (u++[1])<(u++2::q++[1]) := by
  change List.Lex (· < ·) _ _
  have h : List.Lex (· < ·) ([1] : List (Fin 3)) (2::(q++[1])):=List.Lex.rel (by decide)
  simpa only [List.append_assoc,List.cons_append] using List.Lex.append_left (· < ·) h u

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentPathOrder
-- END Solutions.HookContentPathOrder

-- BEGIN Solutions.GridParentAncestry
section p2mFlat_Solutions_GridParentAncestry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Ancestors include the endpoint itself and the common root. -/
def GridAncestor {B : ℕ} (f : HookGrid B → HookGrid B) (u p : HookGrid B) : Prop:=∃ n,(f^[n]) p=u

lemma gridAncestor_refl {B : ℕ} (f : HookGrid B → HookGrid B) (p : HookGrid B) : GridAncestor f p p:=⟨0,rfl⟩

lemma gridAncestor_trans {B : ℕ} {f : HookGrid B → HookGrid B} {u v p : HookGrid B}
    (hu : GridAncestor f u v) (hv : GridAncestor f v p) : GridAncestor f u p := by
  obtain ⟨i,hi⟩:=hu
  obtain ⟨j,hj⟩:=hv
  refine ⟨i+j,?_⟩
  rw [Function.iterate_add_apply,hj,hi]

lemma gridParent_le {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f) (p : HookGrid B) : f p≤p := by
  rcases hf p with he|he|he
  · rw [he]
  · exact ⟨he.1.le,by change (f p).2.val≤p.2.val;omega⟩
  · exact ⟨by change (f p).1.val≤p.1.val;omega,he.2.le⟩

lemma gridParent_iterate_le {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f) (n : ℕ) (p : HookGrid B) :
    (f^[n]) p≤p := by
  induction n with
  | zero=>exact le_rfl
  | succ n ih=>rw [Function.iterate_succ_apply'];exact (gridParent_le hf _).trans ih

lemma gridParent_iterates_antitone {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    (p : HookGrid B) {i j : ℕ} (hij : i≤j) : (f^[j]) p≤(f^[i]) p := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm i k,Function.iterate_add_apply]
  exact gridParent_iterate_le hf k _

lemma gridAncestor_le {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f) {u p : HookGrid B}
    (hu : GridAncestor f u p) : u≤p := by
  obtain ⟨n,rfl⟩:=hu
  exact gridParent_iterate_le hf n p

lemma gridAncestor_col_order {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {u v p : HookGrid B} (hu : GridAncestor f u p) (hv : GridAncestor f v p) (hr : u.1.val<v.1.val) :
    u.2.val≤v.2.val := by
  obtain ⟨i,hi⟩:=hu
  obtain ⟨j,hj⟩:=hv
  rcases le_total i j with hij|hji
  · have hh:=gridParent_iterates_antitone hf p hij
    rw [hi,hj] at hh
    have hrow : v.1.val≤u.1.val:=hh.1
    omega
  · have hh:=gridParent_iterates_antitone hf p hji
    rw [hi,hj] at hh
    exact hh.2

lemma gridAncestor_row_intermediate {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p : HookGrid B} (hs : GridAncestor f s p) (r : ℕ) (hsr : s.1.val≤r) (hrp : r≤p.1.val) :
    ∃ u : HookGrid B,GridAncestor f u p ∧ u.1.val=r := by
  have hex : ∃ n : ℕ,((f^[n]) p).1.val≤r := by
    obtain ⟨n,hn⟩:=hs
    exact ⟨n,by rw [hn];exact hsr⟩
  let n:=Nat.find hex
  have hn : ((f^[n]) p).1.val≤r:=Nat.find_spec hex
  refine ⟨(f^[n]) p,⟨n,rfl⟩,?_⟩
  by_cases hz : n=0
  · rw [hz] at hn ⊢
    dsimp only [Function.iterate_zero,Function.id_def] at hn ⊢
    omega
  · obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hz
    have hp : ¬((f^[k]) p).1.val≤r:=Nat.find_min hex (by dsimp only [n] at hk;omega)
    rw [hk,Function.iterate_succ_apply'] at hn ⊢
    have hstep:=hf ((f^[k]) p)
    rcases hstep with he|he|he
    · rw [he] at hn ⊢
      omega
    · rw [he.1] at hn ⊢
      omega
    · omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridParentAncestry
-- END Solutions.GridParentAncestry

-- BEGIN Solutions.GridParentFixedPaths
section p2mFlat_Solutions_GridParentFixedPaths

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def gridParentPotential {B : ℕ} (c : HookGrid B) : ℕ:=2*B-1-(c.1.val+c.2.val)

lemma gridParent_fixed_bound {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f) (p : HookGrid B) :
    f ((f^[2*B]) p)=(f^[2*B]) p := by
  apply iterate_fixed_of_bounded_increase f gridParentPotential (2*B)
  · intro c
    have hr:=c.1.isLt
    have hc:=c.2.isLt
    unfold gridParentPotential
    omega
  · intro c
    rcases hf c with he|he|he
    · exact Or.inl he
    · right
      have hr:=c.1.isLt
      have hc:=c.2.isLt
      have hrow:=congrArg Fin.val he.1
      unfold gridParentPotential
      omega
    · right
      have hr:=c.1.isLt
      have hc:=c.2.isLt
      have hcol:=congrArg Fin.val he.2
      unfold gridParentPotential
      omega

lemma gridAncestor_bounded {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {u p : HookGrid B} (hu : GridAncestor f u p) : ∃ k≤2*B,(f^[k]) p=u := by
  obtain ⟨k,hk⟩:=hu
  by_cases hle : k≤2*B
  · exact ⟨k,hle,hk⟩
  · have hh:=gridParent_fixed_bound hf p
    obtain ⟨t,ht⟩:=Nat.exists_eq_add_of_le (show 2*B≤k by omega)
    rw [ht,Nat.add_comm (2*B) t,Function.iterate_add_apply,Function.iterate_fixed hh] at hk
    exact ⟨2*B,le_rfl,hk⟩

lemma gridAncestor_root {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {u p : HookGrid B} (hu : GridAncestor f u p) : (f^[2*B]) u=(f^[2*B]) p := by
  obtain ⟨k,hk⟩:=hu
  rw [← hk,← Function.iterate_add_apply,Nat.add_comm (2*B) k,Function.iterate_add_apply,
    Function.iterate_fixed (gridParent_fixed_bound hf p)]

lemma outwardWord_fixed {B : ℕ} (f : HookGrid B → HookGrid B) (p : HookGrid B) (hp : f p=p) (n : ℕ) :
    outwardWord f n p=[] := by
  cases n with
  | zero=>rfl
  | succ n=>rw [outwardWord,if_pos hp]

lemma outwardWord_add {B : ℕ} (f : HookGrid B → HookGrid B) (n k : ℕ) (p : HookGrid B) :
    outwardWord f (n+k) p=outwardWord f n ((f^[k]) p)++outwardWord f k p := by
  induction k generalizing p with
  | zero=>simp only [Nat.add_zero,Function.iterate_zero,Function.id_def,outwardWord,List.append_nil]
  | succ k ih=>
    rw [Nat.add_succ,outwardWord]
    by_cases hp : f p=p
    · rw [if_pos hp,Function.iterate_fixed hp,outwardWord_fixed f p hp,outwardWord_fixed f p hp]
      rfl
    · rw [if_neg hp,ih,Function.iterate_succ_apply,outwardWord,if_neg hp,List.append_assoc]

lemma outwardWord_ancestor_prefix {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {u p : HookGrid B} (hu : GridAncestor f u p) :
    ∃ w : List (Fin 3),outwardWord f (2*B) p=outwardWord f (2*B) u++w := by
  obtain ⟨k,hk,hku⟩:=gridAncestor_bounded hf hu
  have hsplit:=outwardWord_add f (2*B-k) k p
  have hnk : 2*B-k+k=2*B:=by omega
  rw [hnk,hku] at hsplit
  have huRoot : (f^[2*B-k]) u=(f^[2*B]) p := by
    rw [← hku,← Function.iterate_add_apply,hnk]
  have hpad:=outwardWord_add f k (2*B-k) u
  have hkn : k+(2*B-k)=2*B:=by omega
  rw [hkn,huRoot,outwardWord_fixed f _ (gridParent_fixed_bound hf p),List.nil_append] at hpad
  exact ⟨outwardWord f k p,by rw [hpad];exact hsplit⟩

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridParentFixedPaths
-- END Solutions.GridParentFixedPaths

-- BEGIN Solutions.HookContentPresentParent
section p2mFlat_Solutions_HookContentPresentParent

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma backwardParent_column_ge {B : ℕ} (start c : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B)
    (hc : start.2.val≤c.2.val) : start.2.val≤(backwardParent start grid T c).2.val := by
  have hout:=backwardStep_detailedResult start grid (T,c)
  unfold backwardParent
  generalize he : backwardStep start grid (T,c)=out at hout ⊢
  cases hout with
  | fixed=>exact hc
  | left d hd hg hfloor hchoice=>
    have hh:=leftCell_spec hd
    dsimp only at hfloor hh ⊢
    omega
  | up d hd hg hchoice=>
    dsimp only
    rw [(upCell_spec hd).2]
    exact hc

/-  Extending the predecessor graph by fixed absent cells lets geometric
invariants be stated on the entire square grid. -/
def presentBackwardParent {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B) (c : HookGrid B) : HookGrid B:=
  bif grid c then backwardParent start grid T c else c

lemma presentBackwardParent_grid {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B) :
    IsGridParent (presentBackwardParent start grid T) := by
  intro c
  unfold presentBackwardParent
  cases hc : grid c with
  | false=>simp only [cond_false,eq_self,true_or]
  | true=>simp only [cond_true];exact backwardParent_grid start grid T c

lemma presentBackwardParent_at_start {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B) :
    presentBackwardParent start grid T start=start := by
  unfold presentBackwardParent
  cases grid start <;> simp only [cond_false,cond_true,backwardParent,backwardStep_at_start]

lemma presentBackwardParent_column_ge {B : ℕ} (start c : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B)
    (hc : start.2.val≤c.2.val) : start.2.val≤(presentBackwardParent start grid T c).2.val := by
  unfold presentBackwardParent
  cases hg : grid c with
  | false=>exact hc
  | true=>exact backwardParent_column_ge start c grid T hc

lemma presentBackwardParent_iterate {B : ℕ} (start c : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B)
    (hc : grid c=true) (n : ℕ) :
    ((presentBackwardParent start grid T)^[n]) c=((backwardParent start grid T)^[n]) c := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    have hp : grid (((backwardParent start grid T)^[n]) c)=true:=by
      rw [← backward_iterate_parent]
      exact backward_iterate_present start grid (T,c) hc n
    simp only [presentBackwardParent,hp,cond_true]

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentPresentParent
-- END Solutions.HookContentPresentParent

-- BEGIN Solutions.HookContentFirstRowReach
section p2mFlat_Solutions_HookContentFirstRowReach

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma backwardRun_reaches_first_row {B : ℕ} (nu : YoungDiagram) (start c : HookGrid B) (T : Filling B)
    (hrow : start.1.val=0) (hc : diagramHookGrid B nu c=true) (hcol : start.2.val ≤ c.2.val) :
    (backwardRun start (diagramHookGrid B nu) T c).2=start := by
  have hi : ∀ n,start.2.val ≤ (((backwardParent start (diagramHookGrid B nu) T)^[n]) c).2.val:=by
    intro n
    induction n with
    | zero=>exact hcol
    | succ n ih=>rw [Function.iterate_succ_apply'];exact backwardParent_column_ge start _ _ T ih
  apply backwardRun_reaches_of_southeast nu start c T hc
  constructor
  · change start.1.val ≤ _
    rw [hrow]
    exact Nat.zero_le _
  · have hh:=hi (2*B)
    rw [← backward_iterate_parent] at hh
    exact hh

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentFirstRowReach
-- END Solutions.HookContentFirstRowReach

-- BEGIN Solutions.HookContentCandidateTransition
section p2mFlat_Solutions_HookContentCandidateTransition

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  The three possible new candidate locations after HC*2: an unchanged
lower candidate, a candidate in the distinguished column, or the diagonal
shift of an old candidate strictly above the selected endpoint. -/
lemma candidate_after_hookUnupdate {B : ℕ} (nu : YoungDiagram) (start finish nextStart v : HookGrid B) (H : Filling B)
    (hnrow : nextStart.1.val=start.1.val+1) (hncol : nextStart.2=start.2)
    (hv : v∈candidateSet nu nextStart (hookUnupdate H start finish)) :
    (finish.1.val < v.1.val ∧ v∈candidateSet nu start H) ∨
      (v.2=start.2) ∨
      ∃ q : HookGrid B,q∈candidateSet nu start H ∧ q.1.val < finish.1.val ∧
        v.1.val=q.1.val+1 ∧ v.2.val=q.2.val+1 := by
  obtain ⟨hvp,hvc⟩:=(mem_candidateSet nu nextStart _ v).mp hv
  have hvr : start.1.val < v.1.val:=by have hh:=hvc.1;omega
  have hvcol : start.2.val ≤ v.2.val:=by rw [← hncol];exact hvc.2.1
  have hentry:=hvc.2.2
  rw [hncol] at hentry
  have hneq : (v.1,start.2)≠start:=by intro he;have hh:=congrArg (fun a : HookGrid B=>a.1.val) he;dsimp only at hh;omega
  unfold hookUnupdate at hentry
  dsimp only at hentry
  rw [if_neg hneq] at hentry
  by_cases hlow : finish.1.val < v.1.val
  · left
    refine ⟨hlow,(mem_candidateSet nu start H v).mpr ⟨hvp,?_,hvcol,?_⟩⟩
    · omega
    · rw [dif_neg (by omega)] at hentry
      exact hentry
  · right
    by_cases hcol : v.2=start.2
    · exact Or.inl hcol
    · right
      have hcol' : start.2.val < v.2.val:=by
        have hn : start.2.val≠v.2.val:=by intro he;exact hcol (Fin.ext he.symm)
        omega
      rw [dif_pos ⟨rfl,hvr,by omega⟩] at hentry
      let q : HookGrid B:=(⟨v.1.val-1,by have hh:=v.1.isLt;omega⟩,⟨v.2.val-1,by have hh:=v.2.isLt;omega⟩)
      have hqr : q.1.val+1=v.1.val:=by dsimp only [q];omega
      have hqc : q.2.val+1=v.2.val:=by dsimp only [q];omega
      refine ⟨q,(mem_candidateSet nu start H q).mpr ⟨?_,?_,?_,?_⟩,by omega,hqr.symm,hqc.symm⟩
      · exact nu.up_left_mem (show q.1.val ≤ v.1.val by omega) (show q.2.val ≤ v.2.val by omega) hvp
      · omega
      · omega
      · change H (q.1,start.2)=(start.2.val : ℤ)-(q.2.val : ℤ)
        have hcast : (q.2.val : ℤ)+1=(v.2.val : ℤ):=by exact_mod_cast hqc
        have hentry' : H (q.1,start.2)-1=(start.2.val : ℤ)-(v.2.val : ℤ):=hentry
        omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentCandidateTransition
-- END Solutions.HookContentCandidateTransition

-- BEGIN Solutions.HookContentBackwardReads
section p2mFlat_Solutions_HookContentBackwardReads

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma backward_iterate_read_outside_NW {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool)
    (state : JTState B) (a : HookGrid B) (ha : ¬ a ≤ state.2) (n : ℕ) :
    ((backwardStep start grid)^[n] state).1 a=state.1 a := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply']
    have hle:=backward_iterate_position_le start grid state n
    have hle':=backward_iterate_position_le start grid state (n+1)
    rw [backwardStep_read start grid _ a]
    · exact ih
    · intro he;exact ha (he ▸ hle)
    · intro he
      apply ha
      rw [he]
      simpa only [Function.iterate_succ_apply'] using hle'

lemma backwardRun_read_not_ancestor {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool)
    (T : Filling B) (finish a : HookGrid B) (ha : ¬GridAncestor (backwardParent start grid T) a finish) :
    (backwardRun start grid T finish).1 a=T a := by
  have hi : ∀ n,((backwardStep start grid)^[n] (T,finish)).1 a=T a := by
    intro n
    induction n with
    | zero=>rfl
    | succ n ih=>
      rw [Function.iterate_succ_apply']
      rw [backwardStep_read start grid _ a]
      · exact ih
      · intro he
        apply ha
        exact ⟨n,(backward_iterate_parent start grid T finish n).symm.trans he.symm⟩
      · intro he
        apply ha
        exact ⟨n+1,(backward_iterate_parent start grid T finish (n+1)).symm.trans (by simpa only [Function.iterate_succ_apply'] using he.symm)⟩
  exact hi (2*B)

lemma backwardStep_left_of_position {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool)
    (state : JTState B) (d : HookGrid B) (hd : leftCell state.2=some d)
    (hp : (backwardStep start grid state).2=d) :
    backwardStep start grid state=(Function.update (Function.update state.1 state.2 (state.1 d-1)) d (state.1 state.2),d) := by
  have hout:=backwardStep_result start grid state
  generalize houtEq : backwardStep start grid state=out at hout hp ⊢
  cases hout with
  | fixed=>exact ((leftCell_ne hd) hp).elim
  | left e he hg=>have hh:=Option.some.inj (he.symm.trans hd);subst e;rfl
  | up e he hg=>
    dsimp only at hp
    subst e
    have hl:=leftCell_spec hd
    have hu:=upCell_spec he
    have hr:=congrArg Fin.val hl.1
    omega

/-  Each horizontal reverse move leaves the original left-neighbor value
minus one at its old hole. Later moves cannot revisit that cell. -/
lemma backwardRun_read_horizontal {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool)
    (T : Filling B) (finish c d : HookGrid B)
    (hc : GridAncestor (backwardParent start grid T) c finish)
    (hd : leftCell c=some d) (hpar : backwardParent start grid T c=d) :
    (backwardRun start grid T finish).1 c=T d-1 := by
  let f:=backwardStep start grid
  let g:=backwardParent start grid T
  obtain ⟨k,hk,hkc⟩:=gridAncestor_bounded (backwardParent_grid start grid T) hc
  have hcur : (f^[k] (T,finish)).2=c:=
    (backward_iterate_parent start grid T finish k).trans hkc
  have hnext : (f (f^[k] (T,finish))).2=d:=by
    have hh:=backward_iterate_parent start grid T finish (k+1)
    rw [Function.iterate_succ_apply' (backwardParent start grid T),hkc,hpar] at hh
    simpa only [Function.iterate_succ_apply'] using hh
  have hstep:=backwardStep_left_of_position start grid (f^[k] (T,finish)) d (by rw [hcur];exact hd) hnext
  have hne : c≠d:=leftCell_ne hd
  have hread : (f^[k] (T,finish)).1 d=T d:=by
    apply backward_iterate_NWAgreement start grid (T,finish) k d
    · rw [hcur]
      have hh:=leftCell_spec hd
      exact ⟨hh.1.le,by change d.2.val≤c.2.val;omega⟩
    · rw [hcur];exact Ne.symm hne
  have hplaced : (f (f^[k] (T,finish))).1 c=T d-1:=by
    change (backwardStep start grid (f^[k] (T,finish))).1 c=T d-1
    rw [hstep]
    dsimp only
    rw [Function.update_of_ne hne,hcur,Function.update_self,hread]
  have hklt : k<2*B:=by
    by_contra hn
    have heq : k=2*B:=by omega
    have hfix:=backwardRun_fixed start grid T finish
    change f (f^[2*B] (T,finish))=f^[2*B] (T,finish) at hfix
    rw [← heq] at hfix
    have hpos:=congrArg Prod.snd hfix
    rw [hnext,hcur] at hpos
    exact hne hpos.symm
  have hnot : ¬c≤d:=by
    intro hh
    have hl:=leftCell_spec hd
    have hcol : c.2.val≤d.2.val:=hh.2
    omega
  have htail:=backward_iterate_read_outside_NW start grid (f (f^[k] (T,finish))) c (by rw [hnext];exact hnot) (2*B-(k+1))
  change ((f^[2*B-(k+1)]) (f (f^[k] (T,finish)))).1 c=(f (f^[k] (T,finish))).1 c at htail
  rw [← Function.iterate_succ_apply' f k,← Function.iterate_add_apply] at htail
  have hsum : 2*B-(k+1)+(k+1)=2*B:=by omega
  rw [hsum] at htail
  exact htail.trans (by simpa only [Function.iterate_succ_apply'] using hplaced)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBackwardReads
-- END Solutions.HookContentBackwardReads

-- BEGIN Solutions.GridPathBoundary
section p2mFlat_Solutions_GridPathBoundary

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def pathRowSet {B : ℕ} (f : HookGrid B → HookGrid B) (p : HookGrid B) (r : ℕ) : Finset (HookGrid B):=
  Finset.univ.filter (fun u=>GridAncestor f u p ∧ u.1.val=r)

def pathRightBoundary {B : ℕ} (f : HookGrid B → HookGrid B) (p : HookGrid B) (r : ℕ) : ℕ:=
  (pathRowSet f p r).sup (fun u=>u.2.val)

lemma pathRightBoundary_ge {B : ℕ} {f : HookGrid B → HookGrid B} {u p : HookGrid B}
    (hu : GridAncestor f u p) : u.2.val≤pathRightBoundary f p u.1.val := by
  unfold pathRightBoundary
  apply Finset.le_sup (f:=fun u : HookGrid B=>u.2.val)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,rfl⟩

lemma pathRowSet_nonempty {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p : HookGrid B} (hs : GridAncestor f s p) (r : ℕ) (hsr : s.1.val≤r) (hrp : r≤p.1.val) :
    (pathRowSet f p r).Nonempty := by
  obtain ⟨u,hu,hr⟩:=gridAncestor_row_intermediate hf hs r hsr hrp
  exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hr⟩⟩

lemma pathRightBoundary_attained {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p : HookGrid B} (hs : GridAncestor f s p) (r : ℕ) (hsr : s.1.val≤r) (hrp : r≤p.1.val) :
    ∃ u : HookGrid B,GridAncestor f u p ∧ u.1.val=r ∧ u.2.val=pathRightBoundary f p r := by
  obtain ⟨u,hu,hmax⟩:=Finset.exists_max_image (pathRowSet f p r) (fun u=>u.2.val)
    (pathRowSet_nonempty hf hs r hsr hrp)
  have hup:= (Finset.mem_filter.mp hu).2
  have hle : pathRightBoundary f p r≤u.2.val:=Finset.sup_le hmax
  have hge : u.2.val≤pathRightBoundary f p r:=Finset.le_sup (f:=fun u : HookGrid B=>u.2.val) hu
  exact ⟨u,hup.1,hup.2,le_antisymm hge hle⟩

lemma pathRightBoundary_mono {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p : HookGrid B} (hs : GridAncestor f s p) {r t : ℕ}
    (hsr : s.1.val≤r) (hrt : r≤t) (htp : t≤p.1.val) :
    pathRightBoundary f p r≤pathRightBoundary f p t := by
  rcases eq_or_lt_of_le hrt with he|he
  · rw [he]
  · obtain ⟨u,hu,hur,huc⟩:=pathRightBoundary_attained hf hs r hsr (hrt.trans htp)
    obtain ⟨v,hv,hvr,hvc⟩:=pathRightBoundary_attained hf hs t (hsr.trans hrt) htp
    rw [← huc,← hvc]
    exact gridAncestor_col_order hf hu hv (by rw [hur,hvr];exact he)

lemma pathRightBoundary_strict_of_not_ancestor {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p u : HookGrid B} (hs : GridAncestor f s p) (hsu : s.1.val≤u.1.val) (hup : u.1.val≤p.1.val)
    (hcol : u.2.val≤pathRightBoundary f p u.1.val) (hn : ¬GridAncestor f u p) :
    u.2.val<pathRightBoundary f p u.1.val := by
  apply lt_of_le_of_ne hcol
  intro he
  obtain ⟨v,hv,hvr,hvc⟩:=pathRightBoundary_attained hf hs u.1.val hsu hup
  have huv : u=v:=Prod.ext (Fin.ext hvr.symm) (Fin.ext (he.trans hvc.symm))
  exact hn (huv.symm ▸ hv)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridPathBoundary
-- END Solutions.GridPathBoundary

-- BEGIN Solutions.GridPathColumnBoundary
section p2mFlat_Solutions_GridPathColumnBoundary

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def swapGridCell {B : ℕ} (c : HookGrid B) : HookGrid B:=(c.2,c.1)
def transposeParent {B : ℕ} (f : HookGrid B → HookGrid B) (c : HookGrid B) : HookGrid B:=swapGridCell (f (swapGridCell c))

lemma swapGridCell_twice {B : ℕ} (c : HookGrid B) : swapGridCell (swapGridCell c)=c:=rfl

lemma transposeParent_grid {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f) : IsGridParent (transposeParent f) := by
  intro c
  rcases hf (swapGridCell c) with he|he|he
  · exact Or.inl (congrArg swapGridCell he)
  · exact Or.inr (Or.inr ⟨he.2,he.1⟩)
  · exact Or.inr (Or.inl ⟨he.2,he.1⟩)

lemma transposeParent_iterate {B : ℕ} (f : HookGrid B → HookGrid B) (n : ℕ) (c : HookGrid B) :
    ((transposeParent f)^[n]) (swapGridCell c)=swapGridCell ((f^[n]) c) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih];rfl

lemma gridAncestor_swap {B : ℕ} {f : HookGrid B → HookGrid B} {u p : HookGrid B} :
    GridAncestor (transposeParent f) (swapGridCell u) (swapGridCell p) ↔ GridAncestor f u p := by
  constructor
  · rintro ⟨n,hn⟩
    rw [transposeParent_iterate] at hn
    exact ⟨n,congrArg swapGridCell hn⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by rw [transposeParent_iterate,hn]⟩

lemma gridAncestor_row_order {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {u v p : HookGrid B} (hu : GridAncestor f u p) (hv : GridAncestor f v p) (hc : u.2.val<v.2.val) :
    u.1.val≤v.1.val :=
  gridAncestor_col_order (transposeParent_grid hf) (gridAncestor_swap.mpr hu) (gridAncestor_swap.mpr hv) hc

lemma gridAncestor_col_intermediate {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p : HookGrid B} (hs : GridAncestor f s p) (c : ℕ) (hsc : s.2.val≤c) (hcp : c≤p.2.val) :
    ∃ u : HookGrid B,GridAncestor f u p ∧ u.2.val=c := by
  obtain ⟨u,hu,hc⟩:=gridAncestor_row_intermediate (transposeParent_grid hf) (gridAncestor_swap.mpr hs) c hsc hcp
  exact ⟨swapGridCell u,gridAncestor_swap.mp (by simpa only [swapGridCell_twice] using hu),hc⟩

def pathColumnSet {B : ℕ} (f : HookGrid B → HookGrid B) (p : HookGrid B) (c : ℕ) : Finset (HookGrid B):=
  Finset.univ.filter (fun u=>GridAncestor f u p ∧ u.2.val=c)

def pathTopBoundary {B : ℕ} (f : HookGrid B → HookGrid B) (p : HookGrid B) (c : ℕ) : ℕ:=
  if h : (pathColumnSet f p c).Nonempty then
    ((pathColumnSet f p c).image (fun u=>u.1.val)).min' (h.image _) else 0

lemma pathTopBoundary_le {B : ℕ} {f : HookGrid B → HookGrid B} {u p : HookGrid B}
    (hu : GridAncestor f u p) : pathTopBoundary f p u.2.val≤u.1.val := by
  have hmem : u∈pathColumnSet f p u.2.val:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,rfl⟩
  unfold pathTopBoundary
  rw [dif_pos ⟨u,hmem⟩]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u,hmem,rfl⟩)

lemma pathTopBoundary_attained {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p : HookGrid B} (hs : GridAncestor f s p) (c : ℕ) (hsc : s.2.val≤c) (hcp : c≤p.2.val) :
    ∃ u : HookGrid B,GridAncestor f u p ∧ u.2.val=c ∧ u.1.val=pathTopBoundary f p c := by
  obtain ⟨v,hv,hvc⟩:=gridAncestor_col_intermediate hf hs c hsc hcp
  have hmem : v∈pathColumnSet f p c:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hvc⟩
  have hn : (pathColumnSet f p c).Nonempty:=⟨v,hmem⟩
  have hh:=Finset.min'_mem ((pathColumnSet f p c).image (fun u=>u.1.val)) (hn.image _)
  obtain ⟨u,hu,he⟩:=Finset.mem_image.mp hh
  have hup:=(Finset.mem_filter.mp hu).2
  refine ⟨u,hup.1,hup.2,?_⟩
  unfold pathTopBoundary
  rw [dif_pos hn]
  exact he

lemma pathTopBoundary_mono {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p : HookGrid B} (hs : GridAncestor f s p) {a b : ℕ}
    (hsa : s.2.val≤a) (hab : a≤b) (hbp : b≤p.2.val) :
    pathTopBoundary f p a≤pathTopBoundary f p b := by
  rcases eq_or_lt_of_le hab with he|he
  · rw [he]
  · obtain ⟨u,hu,huc,hur⟩:=pathTopBoundary_attained hf hs a hsa (hab.trans hbp)
    obtain ⟨v,hv,hvc,hvr⟩:=pathTopBoundary_attained hf hs b (hsa.trans hab) hbp
    rw [← hur,← hvr]
    exact gridAncestor_row_order hf hu hv (by rw [huc,hvc];exact he)

lemma gridAncestor_of_ancestors_le {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s v p : HookGrid B} (hs : GridAncestor f s p) (hv : GridAncestor f v p) (hsv : s≤v) : GridAncestor f s v := by
  obtain ⟨i,hi⟩:=hs
  obtain ⟨j,hj⟩:=hv
  rcases le_total j i with hji|hij
  · obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hji
    refine ⟨k,?_⟩
    rw [hk,Nat.add_comm j k,Function.iterate_add_apply,hj] at hi
    exact hi
  · have hle:=gridParent_iterates_antitone hf p hij
    rw [hi,hj] at hle
    have he:=le_antisymm hsv hle
    rw [he]
    exact gridAncestor_refl f v

/-  If a row reaches column c on the reference path, the top of column c
is no lower than that row. -/
lemma pathTopBoundary_le_of_rightBoundary {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p : HookGrid B} (hs : GridAncestor f s p) {r c : ℕ}
    (hsr : s.1.val≤r) (hrp : r≤p.1.val) (hsc : s.2.val≤c) (hcR : c≤pathRightBoundary f p r) :
    pathTopBoundary f p c≤r := by
  obtain ⟨v,hv,hvr,hvc⟩:=pathRightBoundary_attained hf hs r hsr hrp
  have hsv : s≤v:=⟨by change s.1.val≤v.1.val;omega,by change s.2.val≤v.2.val;omega⟩
  obtain ⟨u,hu,huc⟩:=gridAncestor_col_intermediate hf (gridAncestor_of_ancestors_le hf hs hv hsv) c hsc (by omega)
  have hh:=pathTopBoundary_le (gridAncestor_trans hu hv)
  rw [huc] at hh
  have hle:=gridAncestor_le hf hu
  have hr : u.1.val≤v.1.val:=hle.1
  rw [hvr] at hr
  exact hh.trans hr

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridPathColumnBoundary
-- END Solutions.GridPathColumnBoundary

-- BEGIN Solutions.GridParentWordEdges
section p2mFlat_Solutions_GridParentWordEdges

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma outwardWord_full_succ {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f) (p : HookGrid B) :
    outwardWord f (2*B+1) p=outwardWord f (2*B) p := by
  have hh:=outwardWord_add f 1 (2*B) p
  rw [Nat.add_comm 1 (2*B),outwardWord_fixed f _ (gridParent_fixed_bound hf p),List.nil_append] at hh
  exact hh

lemma outwardWord_full_edge {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    (p : HookGrid B) (hn : f p≠p) :
    outwardWord f (2*B) p=outwardWord f (2*B) (f p)++[if (f p).1=p.1 then 0 else 2] := by
  rw [← outwardWord_full_succ hf p,outwardWord,if_neg hn]

lemma outwardWord_full_via_child {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {v p : HookGrid B} (hv : GridAncestor f v p) (hn : f v≠v) :
    ∃ w : List (Fin 3),outwardWord f (2*B) p=
      outwardWord f (2*B) (f v)++(if (f v).1=v.1 then 0 else 2)::w := by
  obtain ⟨w,hw⟩:=outwardWord_ancestor_prefix hf hv
  refine ⟨w,?_⟩
  rw [hw,outwardWord_full_edge hf v hn,List.append_assoc]
  rfl

/-  A rightward branch has an earlier key than either the shared prefix
itself or a downward branch from that prefix. -/
lemma pathKey_right_branch_before_end {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {v p u : HookGrid B} (hv : GridAncestor f v p) (hvu : f v=u)
    (hr : u.1=v.1) (hc : u.2.val+1=v.2.val) :
    outwardWord f (2*B) p++[1]<outwardWord f (2*B) u++[1] := by
  have hn : f v≠v:=by intro he;rw [hvu] at he;have hh:=congrArg (fun c : HookGrid B=>c.2.val) he;omega
  obtain ⟨w,hw⟩:=outwardWord_full_via_child hf hv hn
  rw [hvu,if_pos hr] at hw
  rw [hw]
  exact pathKey_right_before_end _ _

lemma pathKey_right_branch_before_down {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {v w p q u : HookGrid B} (hv : GridAncestor f v p) (hw : GridAncestor f w q)
    (hvu : f v=u) (hwu : f w=u)
    (hr : u.1=v.1) (hc : u.2.val+1=v.2.val) (hd : u.1.val+1=w.1.val) :
    outwardWord f (2*B) p++[1]<outwardWord f (2*B) q++[1] := by
  have hnv : f v≠v:=by intro he;rw [hvu] at he;have hh:=congrArg (fun c : HookGrid B=>c.2.val) he;omega
  have hnw : f w≠w:=by intro he;rw [hwu] at he;have hh:=congrArg (fun c : HookGrid B=>c.1.val) he;omega
  have hnrow : u.1≠w.1:=by intro he;have hh:=congrArg Fin.val he;omega
  obtain ⟨a,ha⟩:=outwardWord_full_via_child hf hv hnv
  obtain ⟨b,hb⟩:=outwardWord_full_via_child hf hw hnw
  rw [hvu,if_pos hr] at ha
  rw [hwu,if_neg hnrow] at hb
  rw [ha,hb]
  exact pathKey_right_before_down _ _ _

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridParentWordEdges
-- END Solutions.GridParentWordEdges

-- BEGIN Solutions.GridParentFirstMeeting
section p2mFlat_Solutions_GridParentFirstMeeting

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma gridAncestor_child {B : ℕ} {f : HookGrid B → HookGrid B} {u p : HookGrid B}
    (hu : GridAncestor f u p) (hne : u≠p) :
    ∃ w : HookGrid B,GridAncestor f w p ∧ f w=u ∧ f w≠w := by
  let n:=Nat.find hu
  have hn : (f^[n]) p=u:=Nat.find_spec hu
  have hn0 : n≠0:=by intro he;rw [he] at hn;exact hne hn.symm
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨(f^[k]) p,⟨k,rfl⟩,?_,?_⟩
  · rw [hk,Function.iterate_succ_apply'] at hn
    exact hn
  · intro hfix
    have hprev : (f^[k]) p=u:=by rw [hk,Function.iterate_succ_apply',hfix] at hn;exact hn
    exact Nat.find_min hu (by dsimp only [n] at hk;omega) hprev

/-  The first point of one backward path meeting another path has a
well-defined preceding edge, unless its endpoint was already on that path. -/
lemma gridPath_first_meeting {B : ℕ} {f : HookGrid B → HookGrid B} {p q : HookGrid B}
    (hcommon : ∃ n,GridAncestor f ((f^[n]) q) p) (hq : ¬GridAncestor f q p) :
    ∃ k : ℕ,GridAncestor f (f ((f^[k]) q)) p ∧
      ∀ i≤k,¬GridAncestor f ((f^[i]) q) p := by
  let n:=Nat.find hcommon
  have hn : GridAncestor f ((f^[n]) q) p:=Nat.find_spec hcommon
  have hn0 : n≠0:=by intro he;rw [he] at hn;exact hq hn
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨k,?_,?_⟩
  · rw [hk,Function.iterate_succ_apply'] at hn
    exact hn
  · intro i hi
    exact Nat.find_min hcommon (by dsimp only [n] at hk;omega)

/-  If the selected endpoint has the earlier key, a path outside it can
first enter it only from below. A rightward attachment would have a
strictly earlier lexicographic key. -/
lemma gridPath_first_meeting_from_below {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {p q v : HookGrid B} (hvq : GridAncestor f v q) (hvp : ¬GridAncestor f v p)
    (hu : GridAncestor f (f v) p)
    (hkey : outwardWord f (2*B) p++[1]≤outwardWord f (2*B) q++[1]) :
    (f v).1.val+1=v.1.val ∧ (f v).2=v.2 := by
  rcases hf v with he|he|he
  · exact (hvp (he ▸ hu)).elim
  · exfalso
    by_cases hup : f v=p
    · have hlt:=pathKey_right_branch_before_end hf hvq rfl he.1 he.2
      rw [hup] at hlt
      exact (not_lt_of_ge hkey) hlt
    · obtain ⟨w,hwp,hw,hnw⟩:=gridAncestor_child hu hup
      rcases hf w with hfix|hright|hdown
      · exact hnw hfix
      · have heq : w=v:=by
          apply Prod.ext
          · exact (hright.1.symm.trans (congrArg Prod.fst hw)).trans he.1
          · apply Fin.ext
            have hh:=congrArg (fun c : HookGrid B=>c.2.val) hw
            omega
        exact hvp (heq ▸ hwp)
      · have hdown' : (f v).1.val+1=w.1.val:=by rw [← hw];exact hdown.1
        have hlt:=pathKey_right_branch_before_down hf hvq hwp rfl hw he.1 he.2 hdown'
        exact (not_lt_of_ge hkey) hlt
  · exact he

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridParentFirstMeeting
-- END Solutions.GridParentFirstMeeting

-- BEGIN Solutions.GridPathNoncrossing
section p2mFlat_Solutions_GridPathNoncrossing

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  A path disjoint from the reference path cannot cross its right
boundary: a rightward step onto the boundary would meet the path. -/
lemma gridPath_nonancestor_boundary {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p v : HookGrid B} (hs : GridAncestor f s p) (hsv : s.1.val≤v.1.val)
    (hvcol : v.2.val≤pathRightBoundary f p v.1.val) (n : ℕ) :
    ∀ q : HookGrid B,(f^[n]) q=v → q.1.val≤p.1.val →
      (∀ i≤n,¬GridAncestor f ((f^[i]) q) p) → q.2.val<pathRightBoundary f p q.1.val := by
  induction n with
  | zero=>
    intro q hq hrow hn
    change q=v at hq
    subst q
    exact pathRightBoundary_strict_of_not_ancestor hf hs hsv hrow hvcol (hn 0 le_rfl)
  | succ n ih=>
    intro q hq hrow hn
    have hq' : (f^[n]) (f q)=v:=by rw [← Function.iterate_succ_apply];exact hq
    have hle:=gridParent_le hf q
    have hrow' : (f q).1.val≤p.1.val:=hle.1.trans hrow
    have hn' : ∀ i≤n,¬GridAncestor f ((f^[i]) (f q)) p:=by
      intro i hi
      rw [← Function.iterate_succ_apply]
      exact hn (i+1) (by omega)
    have hh:=ih (f q) hq' hrow' hn'
    have hvq : v≤f q:=by rw [← hq'];exact gridParent_iterate_le hf n (f q)
    have hsrow : s.1.val≤(f q).1.val:=hsv.trans hvq.1
    have hsrowq : s.1.val≤q.1.val:=hsrow.trans hle.1
    have hbound:=pathRightBoundary_mono hf hs hsrow hle.1 hrow
    apply pathRightBoundary_strict_of_not_ancestor hf hs hsrowq hrow ?_ (hn 0 (by omega))
    rcases hf q with he|he|he
    · rw [he] at hh;exact hh.le
    · have hrv:=congrArg Fin.val he.1
      rw [hrv] at hh
      omega
    · have hc:=congrArg Fin.val he.2
      omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridPathNoncrossing
-- END Solutions.GridPathNoncrossing

-- BEGIN Solutions.GridPathKeyBoundary
section p2mFlat_Solutions_GridPathKeyBoundary

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma gridAncestor_root_le {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s u p : HookGrid B} (hp : (f^[2*B]) p=s) (hu : GridAncestor f u p) : s≤u := by
  have hh:=gridAncestor_root hf hu
  rw [hp] at hh
  rw [← hh]
  exact gridParent_iterate_le hf (2*B) u

lemma pathKey_end_before_down_branch {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {w p u : HookGrid B} (hw : GridAncestor f w p) (hwu : f w=u) (hd : u.1.val+1=w.1.val) :
    outwardWord f (2*B) u++[1]<outwardWord f (2*B) p++[1] := by
  have hn : f w≠w:=by intro he;rw [hwu] at he;have hh:=congrArg (fun c : HookGrid B=>c.1.val) he;omega
  have hnrow : u.1≠w.1:=by intro he;have hh:=congrArg Fin.val he;omega
  obtain ⟨b,hb⟩:=outwardWord_full_via_child hf hw hn
  rw [hwu,if_neg hnrow] at hb
  rw [hb]
  exact pathKey_end_before_down _ _

/-  Among paths with a common root, an endpoint with a later key and no
lower row lies strictly to the left of the selected path's right boundary. -/
lemma pathKey_later_endpoint_left {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p q : HookGrid B} (hp : (f^[2*B]) p=s) (hq : (f^[2*B]) q=s)
    (hne : q≠p) (hrow : q.1.val≤p.1.val)
    (hkey : outwardWord f (2*B) p++[1]≤outwardWord f (2*B) q++[1]) :
    q.2.val<pathRightBoundary f p q.1.val := by
  have hs : GridAncestor f s p:=⟨2*B,hp⟩
  by_cases hqp : GridAncestor f q p
  · have hle:=pathRightBoundary_ge hqp
    apply lt_of_le_of_ne hle
    intro heq
    obtain ⟨w,hwp,hw,hnw⟩:=gridAncestor_child hqp hne
    rcases hf w with hfix|hright|hdown
    · exact hnw hfix
    · have hr : w.1=q.1:=hright.1.symm.trans (congrArg Prod.fst hw)
      have hcol : q.2.val+1=w.2.val:=by rw [← hw];exact hright.2
      have hmax:=pathRightBoundary_ge hwp
      rw [hr,← heq] at hmax
      omega
    · have hd : q.1.val+1=w.1.val:=by rw [← hw];exact hdown.1
      exact (not_lt_of_ge hkey) (pathKey_end_before_down_branch hf hwp hw hd)
  · have hcommon : ∃ n,GridAncestor f ((f^[n]) q) p:=⟨2*B,by rw [hq];exact hs⟩
    obtain ⟨k,hmeet,houtside⟩:=gridPath_first_meeting hcommon hqp
    let v : HookGrid B:=(f^[k]) q
    have hmeet' : GridAncestor f (f v) p:=hmeet
    have hbelow:=gridPath_first_meeting_from_below hf (show GridAncestor f v q from ⟨k,rfl⟩)
      (houtside k le_rfl) hmeet' hkey
    have hvq : v≤q:=gridParent_iterate_le hf k q
    have hvrow : v.1.val≤p.1.val:=hvq.1.trans hrow
    have hsu : s≤f v:=gridAncestor_root_le hf hp hmeet'
    have hsv : s.1.val≤v.1.val:=by have hh:=hsu.1;omega
    have hvcol : v.2.val≤pathRightBoundary f p v.1.val:=by
      have hu:=pathRightBoundary_ge hmeet'
      have hm:=pathRightBoundary_mono hf hs hsu.1 (show (f v).1.val≤v.1.val by omega) hvrow
      have he:=congrArg Fin.val hbelow.2
      omega
    exact gridPath_nonancestor_boundary hf hs hsv hvcol k q rfl hrow houtside

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridPathKeyBoundary
-- END Solutions.GridPathKeyBoundary

-- BEGIN Solutions.GridPathColumnEntrance
section p2mFlat_Solutions_GridPathColumnEntrance

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma pathTopBoundary_root_column {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p : HookGrid B} (hp : (f^[2*B]) p=s) : pathTopBoundary f p s.2.val=s.1.val := by
  have hs : GridAncestor f s p:=⟨2*B,hp⟩
  have hle:=pathTopBoundary_le hs
  obtain ⟨u,hu,huc,hur⟩:=pathTopBoundary_attained hf hs s.2.val le_rfl (gridAncestor_le hf hs).2
  have hsu:=gridAncestor_root_le hf hp hu
  have hge : s.1.val≤pathTopBoundary f p s.2.val:=by rw [← hur];exact hsu.1
  exact le_antisymm hle hge

/-  The topmost cell in every later column is entered by a rightward
edge of the outward reference path. -/
lemma pathTopBoundary_left_parent {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p : HookGrid B} (hp : (f^[2*B]) p=s) (c : ℕ) (hsc : s.2.val<c) (hcp : c≤p.2.val) :
    ∃ u : HookGrid B,GridAncestor f u p ∧ u.2.val=c ∧ u.1.val=pathTopBoundary f p c ∧
      (f u).1=u.1 ∧ (f u).2.val+1=u.2.val := by
  have hs : GridAncestor f s p:=⟨2*B,hp⟩
  obtain ⟨u,hu,huc,hur⟩:=pathTopBoundary_attained hf hs c hsc.le hcp
  refine ⟨u,hu,huc,hur,?_⟩
  rcases hf u with he|he|he
  · have hh:=gridAncestor_root hf hu
    rw [hp,Function.iterate_fixed he] at hh
    have hv:=congrArg (fun c : HookGrid B=>c.2.val) hh
    omega
  · exact he
  · have hfu : GridAncestor f (f u) p:=gridAncestor_trans ⟨1,rfl⟩ hu
    have hmin:=pathTopBoundary_le hfu
    have hcval:=congrArg Fin.val he.2
    rw [hcval,huc,← hur] at hmin
    change u.1.val≤(f u).1.val at hmin
    omega

/-  Moving a later-key candidate down and right places it strictly below
the top boundary of the selected path. -/
lemma shifted_later_candidate_below {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p q v : HookGrid B} (hp : (f^[2*B]) p=s) (hq : (f^[2*B]) q=s)
    (hne : q≠p) (hrow : q.1.val≤p.1.val)
    (hkey : outwardWord f (2*B) p++[1]≤outwardWord f (2*B) q++[1])
    (hvr : v.1.val=q.1.val+1) (hvc : v.2.val=q.2.val+1) :
    s.2.val≤v.2.val ∧ v.2.val≤p.2.val ∧ pathTopBoundary f p v.2.val<v.1.val := by
  have hs : GridAncestor f s p:=⟨2*B,hp⟩
  have hsq : s≤q:=by rw [← hq];exact gridParent_iterate_le hf (2*B) q
  have hR:=pathKey_later_endpoint_left hf hp hq hne hrow hkey
  obtain ⟨u,hu,hur,huc⟩:=pathRightBoundary_attained hf hs q.1.val hsq.1 hrow
  have hup:=gridAncestor_le hf hu
  have hvcP : v.2.val≤p.2.val:=by have hh : u.2.val≤p.2.val:=hup.2;omega
  have hscol : s.2.val≤v.2.val:=by have hh : s.2.val≤q.2.val:=hsq.2;omega
  refine ⟨hscol,hvcP,?_⟩
  have ht:=pathTopBoundary_le_of_rightBoundary hf hs hsq.1 hrow hscol (show v.2.val≤pathRightBoundary f p q.1.val by omega)
  omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridPathColumnEntrance
-- END Solutions.GridPathColumnEntrance

-- BEGIN Solutions.HookContentBackwardBarrier
section p2mFlat_Solutions_HookContentBackwardBarrier

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma backwardAncestor_present {B : ℕ} (start : HookGrid B) (grid : HookGrid B → Bool)
    (T : Filling B) (finish c : HookGrid B) (hf : grid finish=true)
    (hc : GridAncestor (backwardParent start grid T) c finish) : grid c=true := by
  obtain ⟨n,hn⟩:=hc
  have hh:=backward_iterate_present start grid (T,finish) hf n
  rw [backward_iterate_parent,hn] at hh
  exact hh

/-  The two-by-two comparison in Figure 7 of the source: the earlier
horizontal slide forces the later backward path left at a possible crossing. -/
lemma backwardRun_horizontal_barrier {B : ℕ} (nu : YoungDiagram)
    (start finish nextStart c d z v : HookGrid B) (T : Filling B)
    (hf : diagramHookGrid B nu finish=true)
    (hreach : (backwardRun start (diagramHookGrid B nu) T finish).2=start)
    (horder : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling T))
    (hc : GridAncestor (backwardParent start (diagramHookGrid B nu) T) c finish)
    (hd : leftCell c=some d) (hpar : backwardParent start (diagramHookGrid B nu) T c=d)
    (hvup : upCell v=some c) (hvleft : leftCell v=some z)
    (hv : diagramHookGrid B nu v=true) (hfloor : nextStart.2.val<v.2.val) :
    backwardParent nextStart (diagramHookGrid B nu)
      (backwardRun start (diagramHookGrid B nu) T finish).1 v=z := by
  let g:=backwardParent start (diagramHookGrid B nu) T
  have hroot : (g^[2*B]) finish=start:=
    (backward_iterate_parent start (diagramHookGrid B nu) T finish (2*B)).symm.trans hreach
  have hdc:=leftCell_spec hd
  have hvc:=upCell_spec hvup
  have hvz:=leftCell_spec hvleft
  have hdanc : GridAncestor g d finish:=gridAncestor_trans ⟨1,hpar⟩ hc
  have hdgrid:=backwardAncestor_present start (diagramHookGrid B nu) T finish d hf hdanc
  have hsd:=gridAncestor_root_le (backwardParent_grid start (diagramHookGrid B nu) T) hroot hdanc
  have hdp : d∈processedRegion B nu (cellCode start):=⟨of_decide_eq_true hdgrid,cellCode_mono hsd⟩
  have hdzcol : d.2=z.2:=by
    apply Fin.ext
    have hh:=congrArg Fin.val hvc.2
    omega
  have hdzrow : d.1.val+1=z.1.val:=by
    have hh:=congrArg Fin.val hdc.1
    have hh':=congrArg Fin.val hvz.1
    omega
  have hdz : d≤z:=⟨by change d.1.val≤z.1.val;omega,hdzcol.le⟩
  have hzv : z≤v:=⟨hvz.1.le,by change z.2.val≤v.2.val;omega⟩
  have hzgrid : diagramHookGrid B nu z=true:=decide_eq_true
    (nu.up_left_mem hzv.1 hzv.2 (of_decide_eq_true hv))
  have hzp : z∈processedRegion B nu (cellCode start):=
    processedRegion_upward B nu _ d hdp z hdz hzgrid
  have hTdz:=shiftedRegion_col_strict _ T horder d z hdp hzp hdzcol (by omega)
  have hzn : ¬GridAncestor g z finish:=by
    intro hza
    have hcol : z.2.val<c.2.val:=by have hh:=congrArg Fin.val hdzcol;omega
    have hrow:=gridAncestor_row_order (backwardParent_grid start (diagramHookGrid B nu) T) hza hc hcol
    have hh:=congrArg Fin.val hdc.1
    omega
  have hreadz:=backwardRun_read_not_ancestor start (diagramHookGrid B nu) T finish z hzn
  have hreadc:=backwardRun_read_horizontal start (diagramHookGrid B nu) T finish c d hc hd hpar
  have hneq : v≠nextStart:=by intro he;have hh:=congrArg (fun c : HookGrid B=>c.2.val) he;omega
  unfold backwardParent
  rw [backwardStep_left (diagramHookGrid B nu) _ nextStart v z hneq hfloor hvleft hzgrid]
  intro u hu hgu
  have he : u=c:=Option.some.inj (hu.symm.trans hvup)
  subst u
  rw [hreadc,hreadz]
  omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBackwardBarrier
-- END Solutions.HookContentBackwardBarrier

-- BEGIN Solutions.GridPathBelowInvariant
section p2mFlat_Solutions_GridPathBelowInvariant

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def BelowColumnPath {B : ℕ} (f : HookGrid B → HookGrid B) (s p c : HookGrid B) : Prop :=
  s.2.val≤c.2.val ∧ c.2.val≤p.2.val ∧ pathTopBoundary f p c.2.val<c.1.val

lemma belowColumnPath_southeast {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p nextStart c : HookGrid B} (hp : (f^[2*B]) p=s)
    (hnrow : nextStart.1.val=s.1.val+1) (hncol : nextStart.2=s.2)
    (hc : BelowColumnPath f s p c) : nextStart≤c := by
  obtain ⟨u,hu,huc,hur⟩:=pathTopBoundary_attained hf (show GridAncestor f s p from ⟨2*B,hp⟩)
    c.2.val hc.1 hc.2.1
  have hsu:=gridAncestor_root_le hf hp hu
  constructor
  · change nextStart.1.val≤c.1.val
    have hh : s.1.val≤u.1.val:=hsu.1
    have ht:=hc.2.2
    omega
  · rw [hncol];exact hc.1

/-  A grid-parent map that cannot cross the top boundary preserves the
region strictly below a reference path. -/
lemma belowColumnPath_parent {B : ℕ} {f g : HookGrid B → HookGrid B}
    (hf : IsGridParent f) (hg : IsGridParent g) {s p nextStart : HookGrid B}
    (hp : (f^[2*B]) p=s) (hnrow : nextStart.1.val=s.1.val+1) (hncol : nextStart.2=s.2)
    (hgstart : g nextStart=nextStart)
    (hfloor : ∀ c,BelowColumnPath f s p c → s.2.val≤(g c).2.val)
    (hbarrier : ∀ c,BelowColumnPath f s p c → s.2.val<c.2.val →
      c.1.val=pathTopBoundary f p c.2.val+1 → (g c).1=c.1)
    (c : HookGrid B) (hc : BelowColumnPath f s p c) : BelowColumnPath f s p (g c) := by
  have hgc:=gridParent_le hg c
  refine ⟨hfloor c hc, hgc.2.trans hc.2.1,?_⟩
  rcases hg c with he|he|he
  · rw [he];exact hc.2.2
  · have hmono:=pathTopBoundary_mono hf (show GridAncestor f s p from ⟨2*B,hp⟩)
      (hfloor c hc) hgc.2 hc.2.1
    have hrv:=congrArg Fin.val he.1
    have hh:=hc.2.2
    omega
  · rw [he.2]
    have ht:=hc.2.2
    by_cases hb : c.1.val=pathTopBoundary f p c.2.val+1
    · exfalso
      by_cases hcol : s.2.val<c.2.val
      · have hh:=congrArg Fin.val (hbarrier c hc hcol hb)
        omega
      · have hcol' : c.2=s.2:=Fin.ext (by have hh:=hc.1;omega)
        have hroot:=pathTopBoundary_root_column hf hp
        rw [hcol',hroot] at hb
        have hcn : c=nextStart:=Prod.ext (Fin.ext (by omega)) (hcol'.trans hncol.symm)
        rw [hcn,hgstart] at he
        omega
    · omega

lemma belowColumnPath_iterate {B : ℕ} {f g : HookGrid B → HookGrid B}
    (hf : IsGridParent f) (hg : IsGridParent g) {s p nextStart : HookGrid B}
    (hp : (f^[2*B]) p=s) (hnrow : nextStart.1.val=s.1.val+1) (hncol : nextStart.2=s.2)
    (hgstart : g nextStart=nextStart)
    (hfloor : ∀ c,BelowColumnPath f s p c → s.2.val≤(g c).2.val)
    (hbarrier : ∀ c,BelowColumnPath f s p c → s.2.val<c.2.val →
      c.1.val=pathTopBoundary f p c.2.val+1 → (g c).1=c.1)
    (c : HookGrid B) (hc : BelowColumnPath f s p c) (n : ℕ) : BelowColumnPath f s p ((g^[n]) c) := by
  induction n with
  | zero=>exact hc
  | succ n ih=>rw [Function.iterate_succ_apply'];exact belowColumnPath_parent hf hg hp hnrow hncol hgstart hfloor hbarrier _ ih

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridPathBelowInvariant
-- END Solutions.GridPathBelowInvariant

-- BEGIN Solutions.HookContentBelowBarrier
section p2mFlat_Solutions_HookContentBelowBarrier

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma backwardRun_below_barrier_row {B : ℕ} (nu : YoungDiagram)
    (start finish nextStart c : HookGrid B) (T : Filling B)
    (hf : diagramHookGrid B nu finish=true)
    (hreach : (backwardRun start (diagramHookGrid B nu) T finish).2=start)
    (horder : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling T))
    (hncol : nextStart.2=start.2)
    (hc : BelowColumnPath (backwardParent start (diagramHookGrid B nu) T) start finish c)
    (hcol : start.2.val<c.2.val)
    (hrow : c.1.val=pathTopBoundary (backwardParent start (diagramHookGrid B nu) T) finish c.2.val+1) :
    (presentBackwardParent nextStart (diagramHookGrid B nu)
      (backwardRun start (diagramHookGrid B nu) T finish).1 c).1=c.1 := by
  let g:=backwardParent start (diagramHookGrid B nu) T
  have hroot : (g^[2*B]) finish=start:=
    (backward_iterate_parent start (diagramHookGrid B nu) T finish (2*B)).symm.trans hreach
  unfold presentBackwardParent
  cases hgrid : diagramHookGrid B nu c with
  | false=>rfl
  | true=>
    simp only [cond_true]
    obtain ⟨u,hu,huc,hur,hparent⟩:=pathTopBoundary_left_parent
      (backwardParent_grid start (diagramHookGrid B nu) T) hroot c.2.val hcol hc.2.1
    have hup : upCell c=some u:=upCell_of_coordinates (by omega) (Fin.ext huc)
    have hul : leftCell u=some (g u):=leftCell_of_coordinates hparent.1 hparent.2
    let z : HookGrid B:=(c.1,⟨c.2.val-1,by have hh:=c.2.isLt;omega⟩)
    have hzl : leftCell c=some z:=leftCell_of_coordinates rfl (by dsimp only [z];omega)
    have hfloor : nextStart.2.val<c.2.val:=by rw [hncol];exact hcol
    have hh:=backwardRun_horizontal_barrier nu start finish nextStart u (g u) z c T hf hreach horder
      hu hul rfl hup hzl hgrid hfloor
    rw [hh]

/-  Every present cell below the old path reaches the next cell in the
same distinguished column in the changed filling. -/
lemma backwardRun_reaches_from_below {B : ℕ} (nu : YoungDiagram)
    (start finish nextStart c : HookGrid B) (T : Filling B)
    (hf : diagramHookGrid B nu finish=true)
    (hreach : (backwardRun start (diagramHookGrid B nu) T finish).2=start)
    (horder : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling T))
    (hnrow : nextStart.1.val=start.1.val+1) (hncol : nextStart.2=start.2)
    (hgrid : diagramHookGrid B nu c=true)
    (hc : BelowColumnPath (backwardParent start (diagramHookGrid B nu) T) start finish c) :
    (backwardRun nextStart (diagramHookGrid B nu) (backwardRun start (diagramHookGrid B nu) T finish).1 c).2=nextStart := by
  let f:=backwardParent start (diagramHookGrid B nu) T
  let U:=(backwardRun start (diagramHookGrid B nu) T finish).1
  let g:=presentBackwardParent nextStart (diagramHookGrid B nu) U
  have hroot : (f^[2*B]) finish=start:=
    (backward_iterate_parent start (diagramHookGrid B nu) T finish (2*B)).symm.trans hreach
  have hbelow : BelowColumnPath f start finish ((g^[2*B]) c):=by
    apply belowColumnPath_iterate (backwardParent_grid start (diagramHookGrid B nu) T)
      (presentBackwardParent_grid nextStart (diagramHookGrid B nu) U) hroot hnrow hncol
      (presentBackwardParent_at_start nextStart (diagramHookGrid B nu) U) ?_ ?_ c hc (2*B)
    · intro a ha
      rw [← hncol]
      exact presentBackwardParent_column_ge nextStart a (diagramHookGrid B nu) U (by rw [hncol];exact ha.1)
    · intro a ha hcol hrow
      exact backwardRun_below_barrier_row nu start finish nextStart a T hf hreach horder hncol ha hcol hrow
  have hse:=belowColumnPath_southeast (backwardParent_grid start (diagramHookGrid B nu) T) hroot hnrow hncol hbelow
  rw [presentBackwardParent_iterate nextStart c (diagramHookGrid B nu) U hgrid] at hse
  rw [← backward_iterate_parent] at hse
  exact backwardRun_reaches_of_southeast nu nextStart c U hgrid hse

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBelowBarrier
-- END Solutions.HookContentBelowBarrier

-- BEGIN Solutions.HookContentExteriorAgreement
section p2mFlat_Solutions_HookContentExteriorAgreement

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma predecessor_congr_of_values {B : ℕ} (grid : HookGrid B → Bool) (T U : Filling B) (o : Option (HookGrid B))
    (h : ∀ a,o=some a → grid a=true → T a=U a) : predecessor grid T o=predecessor grid U o := by
  cases o with
  | none=>rfl
  | some a=>
    cases hg : grid a with
    | false=>simp only [predecessor,hg,cond_false]
    | true=>simp only [predecessor,hg,cond_true,h a rfl hg]

/-  To the southeast of the selected endpoint, neither predecessor has
been changed by the earlier reverse slide. The old and new paths agree. -/
lemma backwardParent_exterior_agreement {B : ℕ} (start finish nextStart c : HookGrid B)
    (grid : HookGrid B → Bool) (T : Filling B)
    (hc : finish.2.val<c.2.val) (hr : finish.1.val<c.1.val)
    (hstart : start.2.val≤finish.2.val) (hnext : nextStart.2.val≤finish.2.val) :
    backwardParent nextStart grid (backwardRun start grid T finish).1 c=backwardParent start grid T c := by
  let U:=(backwardRun start grid T finish).1
  have hread : ∀ a,(finish.2.val<a.2.val ∨ finish.1.val<a.1.val) → U a=T a:=by
    intro a ha
    apply backwardRun_read_not_ancestor start grid T finish a
    intro hh
    have hle:=gridAncestor_le (backwardParent_grid start grid T) hh
    have hcol : a.2.val≤finish.2.val:=hle.2
    have hrow : a.1.val≤finish.1.val:=hle.1
    omega
  have hl : predecessor grid U (leftCell c)=predecessor grid T (leftCell c):=by
    apply predecessor_congr_of_values
    intro a ha hg
    apply hread
    right
    have he:=(leftCell_spec ha).1
    rw [he]
    exact hr
  have hu : predecessor grid U (upCell c)=predecessor grid T (upCell c):=by
    apply predecessor_congr_of_values
    intro a ha hg
    apply hread
    left
    rw [(upCell_spec ha).2]
    exact hc
  have hcf : start.2.val<c.2.val:=hstart.trans_lt hc
  have hcn : nextStart.2.val<c.2.val:=hnext.trans_lt hc
  have hn : c≠start:=by intro he;have hh:=congrArg (fun a : HookGrid B=>a.2.val) he;omega
  have hn' : c≠nextStart:=by intro he;have hh:=congrArg (fun a : HookGrid B=>a.2.val) he;omega
  unfold backwardParent
  rw [backwardStep_position,backwardStep_position,if_neg hn',if_neg hn,if_pos hcn,if_pos hcf,hl,hu]

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentExteriorAgreement
-- END Solutions.HookContentExteriorAgreement

-- BEGIN Solutions.GridPathExterior
section p2mFlat_Solutions_GridPathExterior

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  A later-key path cannot enter the endpoint row to the right of the
selected endpoint. This includes paths whose endpoints start lower. -/
lemma pathKey_later_exterior_row {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p q a : HookGrid B} (hp : (f^[2*B]) p=s) (hq : (f^[2*B]) q=s)
    (hkey : outwardWord f (2*B) p++[1] ≤ outwardWord f (2*B) q++[1])
    (ha : GridAncestor f a q) (hcol : p.2.val < a.2.val) : p.1.val < a.1.val := by
  by_contra hrow
  have harow : a.1.val ≤ p.1.val:=by omega
  have hs : GridAncestor f s p:=⟨2*B,hp⟩
  have hqp : ¬GridAncestor f q p:=by
    intro hqp
    have hap:=gridAncestor_trans ha hqp
    have hle:=gridAncestor_le hf hap
    have hh : a.2.val ≤ p.2.val:=hle.2
    omega
  obtain ⟨k,hmeet,houtside⟩:=gridPath_first_meeting (show ∃ n,GridAncestor f ((f^[n]) q) p from ⟨2*B,by rw [hq];exact hs⟩) hqp
  let v : HookGrid B:=(f^[k]) q
  have hmeet' : GridAncestor f (f v) p:=hmeet
  have hbelow:=gridPath_first_meeting_from_below hf (show GridAncestor f v q from ⟨k,rfl⟩)
    (houtside k le_rfl) hmeet' hkey
  obtain ⟨i,hi⟩:=ha
  have hik : i ≤ k:=by
    by_contra hn
    have hki : k ≤ i:=by omega
    have hle:=gridParent_iterates_antitone hf q hki
    rw [hi] at hle
    change a ≤ v at hle
    have hu:=gridAncestor_le hf hmeet'
    have haCol : a.2.val ≤ v.2.val:=hle.2
    have huCol : (f v).2.val ≤ p.2.val:=hu.2
    have he:=congrArg Fin.val hbelow.2
    omega
  have hva : v ≤ a:=by
    have hh:=gridParent_iterates_antitone hf q hik
    rw [hi] at hh
    exact hh
  have hvrow : v.1.val ≤ p.1.val:=hva.1.trans harow
  have hsu:=gridAncestor_root_le hf hp hmeet'
  have hsv : s.1.val ≤ v.1.val:=by have hh : s.1.val ≤ (f v).1.val:=hsu.1;omega
  have hvcol : v.2.val ≤ pathRightBoundary f p v.1.val:=by
    have hu:=pathRightBoundary_ge hmeet'
    have hm:=pathRightBoundary_mono hf hs hsu.1 (show (f v).1.val ≤ v.1.val by omega) hvrow
    have he:=congrArg Fin.val hbelow.2
    omega
  have hiterate : (f^[k-i]) a=v:=by
    rw [← hi,← Function.iterate_add_apply]
    have he : k-i+i=k:=by omega
    rw [he]
  have hout : ∀ j ≤ k-i,¬GridAncestor f ((f^[j]) a) p:=by
    intro j hj
    rw [← hi,← Function.iterate_add_apply]
    exact houtside (j+i) (by omega)
  have hleft:=gridPath_nonancestor_boundary hf hs hsv hvcol (k-i) a hiterate harow hout
  obtain ⟨u,hu,hur,huc⟩:=pathRightBoundary_attained hf hs a.1.val
    (show s.1.val ≤ a.1.val from hsv.trans hva.1) harow
  have hup:=gridAncestor_le hf hu
  have hucol : u.2.val ≤ p.2.val:=hup.2
  omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridPathExterior
-- END Solutions.GridPathExterior

-- BEGIN Solutions.GridPathExteriorEntry
section p2mFlat_Solutions_GridPathExteriorEntry

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  A later path starting to the right first enters the endpoint column
strictly below the selected endpoint, before it can approach the old path. -/
lemma pathKey_later_exterior_entry {B : ℕ} {f : HookGrid B → HookGrid B} (hf : IsGridParent f)
    {s p q : HookGrid B} (hp : (f^[2*B]) p=s) (hq : (f^[2*B]) q=s)
    (hcol : p.2.val < q.2.val)
    (hkey : outwardWord f (2*B) p++[1] ≤ outwardWord f (2*B) q++[1]) :
    ∃ n ≤ 2*B,BelowColumnPath f s p ((f^[n]) q) ∧
      ∀ i < n,p.2.val < ((f^[i]) q).2.val ∧ p.1.val < ((f^[i]) q).1.val := by
  have hs : GridAncestor f s p:=⟨2*B,hp⟩
  have hsp:=gridAncestor_le hf hs
  have hex : ∃ n,((f^[n]) q).2.val ≤ p.2.val:=⟨2*B,by rw [hq];exact hsp.2⟩
  let n:=Nat.find hex
  have hn : ((f^[n]) q).2.val ≤ p.2.val:=Nat.find_spec hex
  have hnb : n ≤ 2*B:=Nat.find_min' hex (by rw [hq];exact hsp.2)
  have hout : ∀ i < n,p.2.val < ((f^[i]) q).2.val ∧ p.1.val < ((f^[i]) q).1.val:=by
    intro i hi
    have hci : p.2.val < ((f^[i]) q).2.val:=by have hh:=Nat.find_min hex hi;omega
    exact ⟨hci,pathKey_later_exterior_row hf hp hq hkey ⟨i,rfl⟩ hci⟩
  refine ⟨n,hnb,?_,hout⟩
  have hn0 : n≠0:=by intro he;rw [he] at hn;dsimp only [Function.iterate_zero,Function.id_def] at hn;omega
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hn0
  have hkout:=hout k (by omega)
  rw [hk,Function.iterate_succ_apply'] at hn ⊢
  rcases hf ((f^[k]) q) with he|he|he
  · rw [he] at hn
    omega
  · have hcolEq : (f ((f^[k]) q)).2.val=p.2.val:=by omega
    refine ⟨?_,hn,?_⟩
    · rw [hcolEq];exact hsp.2
    · rw [hcolEq,he.1]
      have ht:=pathTopBoundary_le (gridAncestor_refl f p)
      omega
  · have hh:=congrArg Fin.val he.2
    omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_GridPathExteriorEntry
-- END Solutions.GridPathExteriorEntry

-- BEGIN Solutions.HookContentLowerCandidates
section p2mFlat_Solutions_HookContentLowerCandidates

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma iterate_agree_before {α : Type} (f g : α → α) (x : α) (n : ℕ)
    (h : ∀ i < n,g ((f^[i]) x)=f ((f^[i]) x)) : (g^[n]) x=(f^[n]) x := by
  have hi : ∀ k,k ≤ n → (g^[k]) x=(f^[k]) x:=by
    intro k
    induction k with
    | zero=>intro hk;rfl
    | succ k ih=>intro hk;rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega),h k (by omega)]
  exact hi n le_rfl

/-  Later candidate endpoints strictly below the chosen endpoint still
reach the next distinguished cell after the selected inverse slide. -/
lemma backwardRun_reaches_lower_candidate {B : ℕ} (nu : YoungDiagram)
    (start finish nextStart q : HookGrid B) (T : Filling B)
    (hf : diagramHookGrid B nu finish=true) (hq : diagramHookGrid B nu q=true)
    (hreach : (backwardRun start (diagramHookGrid B nu) T finish).2=start)
    (hqreach : (backwardRun start (diagramHookGrid B nu) T q).2=start)
    (horder : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling T))
    (hnrow : nextStart.1.val=start.1.val+1) (hncol : nextStart.2=start.2)
    (hrow : finish.1.val < q.1.val)
    (hkey : backwardPathKey start (diagramHookGrid B nu) T finish ≤ backwardPathKey start (diagramHookGrid B nu) T q) :
    (backwardRun nextStart (diagramHookGrid B nu) (backwardRun start (diagramHookGrid B nu) T finish).1 q).2=nextStart := by
  let f:=backwardParent start (diagramHookGrid B nu) T
  let U:=(backwardRun start (diagramHookGrid B nu) T finish).1
  let g:=backwardParent nextStart (diagramHookGrid B nu) U
  have hfgrid:=backwardParent_grid start (diagramHookGrid B nu) T
  have hproot : (f^[2*B]) finish=start:=
    (backward_iterate_parent start (diagramHookGrid B nu) T finish (2*B)).symm.trans hreach
  have hqroot : (f^[2*B]) q=start:=
    (backward_iterate_parent start (diagramHookGrid B nu) T q (2*B)).symm.trans hqreach
  have hs : GridAncestor f start finish:=⟨2*B,hproot⟩
  have hsf:=gridAncestor_le hfgrid hs
  have hsq : start ≤ q:=by rw [← hqroot];exact gridParent_iterate_le hfgrid (2*B) q
  have hkey' : outwardWord f (2*B) finish++[1] ≤ outwardWord f (2*B) q++[1]:=hkey
  by_cases hcol : q.2.val ≤ finish.2.val
  · have hbelow : BelowColumnPath f start finish q:=by
      refine ⟨hsq.2,hcol,?_⟩
      have hm:=pathTopBoundary_mono hfgrid hs hsq.2 hcol le_rfl
      have ht:=pathTopBoundary_le (gridAncestor_refl f finish)
      change pathTopBoundary f finish q.2.val ≤ pathTopBoundary f finish finish.2.val at hm
      omega
    exact backwardRun_reaches_from_below nu start finish nextStart q T hf hreach horder hnrow hncol hq hbelow
  · have hcol' : finish.2.val < q.2.val:=by omega
    obtain ⟨n,hn,hbelow,hexterior⟩:=pathKey_later_exterior_entry hfgrid hproot hqroot hcol' hkey'
    have hprefix : (g^[n]) q=(f^[n]) q:=by
      apply iterate_agree_before
      intro i hi
      have he:=hexterior i hi
      exact backwardParent_exterior_agreement start finish nextStart ((f^[i]) q) (diagramHookGrid B nu) T
        he.1 he.2 hsf.2 (by rw [hncol];exact hsf.2)
    have hwp : diagramHookGrid B nu ((f^[n]) q)=true:=by
      rw [← backward_iterate_parent]
      exact backward_iterate_present start (diagramHookGrid B nu) (T,q) hq n
    have hwreach:=backwardRun_reaches_from_below nu start finish nextStart ((f^[n]) q) T hf hreach horder hnrow hncol hwp hbelow
    have hwroot : (g^[2*B]) ((f^[n]) q)=nextStart:=
      (backward_iterate_parent nextStart (diagramHookGrid B nu) U ((f^[n]) q) (2*B)).symm.trans hwreach
    have hanc : GridAncestor g ((f^[n]) q) q:=⟨n,hprefix⟩
    have hroot:=gridAncestor_root (backwardParent_grid nextStart (diagramHookGrid B nu) U) hanc
    rw [hwroot] at hroot
    exact (backward_iterate_parent nextStart (diagramHookGrid B nu) U q (2*B)).trans hroot.symm

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentLowerCandidates
-- END Solutions.HookContentLowerCandidates

-- BEGIN Solutions.HookContentCandidateReachTransition
section p2mFlat_Solutions_HookContentCandidateReachTransition

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Source Lemma HC*: reachability of every candidate is preserved when
the distinguished cell moves one row down in its current column. -/
lemma candidate_reaches_after_hookUnupdate {B : ℕ} (nu : YoungDiagram)
    (start finish nextStart : HookGrid B) (T H : Filling B)
    (hfinish : finish∈candidateSet nu start H)
    (hreaches : ∀ q∈candidateSet nu start H,(backwardRun start (diagramHookGrid B nu) T q).2=start)
    (hminimal : ∀ q∈candidateSet nu start H,backwardPathKey start (diagramHookGrid B nu) T finish ≤ backwardPathKey start (diagramHookGrid B nu) T q)
    (horder : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling T))
    (hnrow : nextStart.1.val=start.1.val+1) (hncol : nextStart.2=start.2) :
    ∀ v∈candidateSet nu nextStart (hookUnupdate H start finish),
      (backwardRun nextStart (diagramHookGrid B nu) (backwardRun start (diagramHookGrid B nu) T finish).1 v).2=nextStart := by
  intro v hv
  have hvdata:=(mem_candidateSet nu nextStart _ v).mp hv
  have hfp:=(mem_candidateSet nu start H finish).mp hfinish
  have hf : diagramHookGrid B nu finish=true:=decide_eq_true hfp.1
  have hvp : diagramHookGrid B nu v=true:=decide_eq_true hvdata.1
  have hreach:=hreaches finish hfinish
  let f:=backwardParent start (diagramHookGrid B nu) T
  have hroot : (f^[2*B]) finish=start:=
    (backward_iterate_parent start (diagramHookGrid B nu) T finish (2*B)).symm.trans hreach
  rcases candidate_after_hookUnupdate nu start finish nextStart v H hnrow hncol hv with hlow|hfresh|hshift
  · exact backwardRun_reaches_lower_candidate nu start finish nextStart v T hf hvp hreach (hreaches v hlow.2)
      horder hnrow hncol hlow.1 (hminimal v hlow.2)
  · apply backwardRun_reaches_from_below nu start finish nextStart v T hf hreach horder hnrow hncol hvp
    refine ⟨by rw [hfresh],?_,?_⟩
    · rw [hfresh];exact hfp.2.2.1
    · rw [hfresh,pathTopBoundary_root_column (backwardParent_grid start (diagramHookGrid B nu) T) hroot]
      have hh:=hvdata.2.1
      omega
  · obtain ⟨q,hq,hqrow,hvr,hvc⟩:=hshift
    have hqroot : (f^[2*B]) q=start:=
      (backward_iterate_parent start (diagramHookGrid B nu) T q (2*B)).symm.trans (hreaches q hq)
    have hqne : q≠finish:=by intro he;subst q;omega
    have hbelow:=shifted_later_candidate_below (backwardParent_grid start (diagramHookGrid B nu) T)
      hroot hqroot hqne hqrow.le (hminimal q hq) hvr hvc
    exact backwardRun_reaches_from_below nu start finish nextStart v T hf hreach horder hnrow hncol hvp hbelow

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentCandidateReachTransition
-- END Solutions.HookContentCandidateReachTransition

-- BEGIN Solutions.HookContentPathDiagram
section p2mFlat_Solutions_HookContentPathDiagram

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma backward_path_row_left_present {B : ℕ} (nu : YoungDiagram) (start finish c : HookGrid B) (T : Filling B)
    (hf : diagramHookGrid B nu finish=true)
    (hroot : ((backwardParent start (diagramHookGrid B nu) T)^[2*B]) finish=start)
    (hsrow : start.1.val ≤ c.1.val) (hrow : c.1.val ≤ finish.1.val)
    (hcol : c.2.val ≤ pathRightBoundary (backwardParent start (diagramHookGrid B nu) T) finish c.1.val) :
    diagramHookGrid B nu c=true := by
  obtain ⟨u,hu,hur,huc⟩:=pathRightBoundary_attained
    (backwardParent_grid start (diagramHookGrid B nu) T) (show GridAncestor _ start finish from ⟨2*B,hroot⟩)
    c.1.val hsrow hrow
  have hup:=backwardAncestor_present start (diagramHookGrid B nu) T finish u hf hu
  apply decide_eq_true
  apply nu.up_left_mem (show c.1.val ≤ u.1.val by omega) (show c.2.val ≤ u.2.val by omega) (of_decide_eq_true hup)

lemma backward_shifted_candidate_present {B : ℕ} (nu : YoungDiagram) (start finish q v : HookGrid B) (T : Filling B)
    (hf : diagramHookGrid B nu finish=true)
    (hroot : ((backwardParent start (diagramHookGrid B nu) T)^[2*B]) finish=start)
    (hsrow : start.1.val ≤ q.1.val) (hrow : q.1.val < finish.1.val)
    (hleft : q.2.val < pathRightBoundary (backwardParent start (diagramHookGrid B nu) T) finish q.1.val)
    (hvr : v.1.val=q.1.val+1) (hvc : v.2.val=q.2.val+1) : diagramHookGrid B nu v=true := by
  have hmono:=pathRightBoundary_mono (backwardParent_grid start (diagramHookGrid B nu) T)
    (show GridAncestor _ start finish from ⟨2*B,hroot⟩) hsrow (show q.1.val ≤ v.1.val by omega)
    (show v.1.val ≤ finish.1.val by omega)
  apply backward_path_row_left_present nu start finish v T hf hroot (by omega) (by omega)
  omega

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentPathDiagram
-- END Solutions.HookContentPathDiagram

-- BEGIN Solutions.HookContentReverseHookBounds
section p2mFlat_Solutions_HookContentReverseHookBounds

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma hookUnupdate_isHookTabloid_of_paths {B : ℕ} (nu : YoungDiagram) (hB : nu.cells.card ≤ B)
    (start finish : HookGrid B) (T H : Filling B) (hH : IsHookTabloid nu H)
    (hfinish : finish∈candidateSet nu start H)
    (hreaches : ∀ q∈candidateSet nu start H,(backwardRun start (diagramHookGrid B nu) T q).2=start)
    (hminimal : ∀ q∈candidateSet nu start H,backwardPathKey start (diagramHookGrid B nu) T finish ≤ backwardPathKey start (diagramHookGrid B nu) T q) :
    IsHookTabloid nu (hookUnupdate H start finish) := by
  obtain ⟨hfp,hfc⟩:=(mem_candidateSet nu start H finish).mp hfinish
  let f:=backwardParent start (diagramHookGrid B nu) T
  have hroot : (f^[2*B]) finish=start:=
    (backward_iterate_parent start (diagramHookGrid B nu) T finish (2*B)).symm.trans (hreaches finish hfinish)
  intro c hc
  unfold hookUnupdate
  split_ifs with he hm
  · subst c
    have hr:=YoungDiagram.mem_iff_lt_rowLen.mp hc
    have hv:=YoungDiagram.mem_iff_lt_colLen.mp hc
    constructor <;> omega
  · let a : HookGrid B:=(⟨c.1.val-1,by have hh:=c.1.isLt;omega⟩,c.2)
    have har : a.1.val+1=c.1.val:=by dsimp only [a];omega
    have hap : (a.1.val,a.2.val)∈nu:=nu.up_left_mem (show a.1.val ≤ c.1.val by omega) le_rfl hc
    have hab:=hH a hap
    have hcurr:=YoungDiagram.mem_iff_lt_rowLen.mp hc
    change (c.2.val : ℤ)+1-(nu.rowLen c.1.val : ℤ) ≤ H a-1 ∧ H a-1 ≤ (nu.colLen c.2.val : ℤ)-(c.1.val : ℤ)-1
    constructor
    · by_cases hpos : 0 < H a
      · omega
      · have hnon : H (a.1,start.2) ≤ 0:=by
          have hnonA : H a ≤ 0:=le_of_not_gt hpos
          change H (a.1,c.2) ≤ 0 at hnonA
          rw [hm.1] at hnonA
          exact hnonA
        have has : start.1.val ≤ a.1.val:=by omega
        have hastart : (a.1.val,start.2.val)∈nu:=by simpa only [a,hm.1] using hap
        obtain ⟨q,hqr,hq⟩:=candidate_of_hook_entry nu hB start H hH a.1 has hastart hnon
        have hqdata:=(mem_candidateSet nu start H q).mp hq
        have hqrow : q.1.val < finish.1.val:=by have hh:=congrArg Fin.val hqr;omega
        have hqne : q≠finish:=by intro heq;subst q;omega
        have hqroot : (f^[2*B]) q=start:=
          (backward_iterate_parent start (diagramHookGrid B nu) T q (2*B)).symm.trans (hreaches q hq)
        have hleft:=pathKey_later_endpoint_left (backwardParent_grid start (diagramHookGrid B nu) T)
          hroot hqroot hqne hqrow.le (hminimal q hq)
        obtain ⟨u,hu,hur,huc⟩:=pathRightBoundary_attained (backwardParent_grid start (diagramHookGrid B nu) T)
          (show GridAncestor f start finish from ⟨2*B,hroot⟩) q.1.val hqdata.2.1 hqrow.le
        have huf:=gridAncestor_le (backwardParent_grid start (diagramHookGrid B nu) T) hu
        have hnewcol : q.2.val+1 < B:=by
          have hh : u.2.val < B:=u.2.isLt
          omega
        let v : HookGrid B:=(c.1,⟨q.2.val+1,hnewcol⟩)
        have hvr : v.1.val=q.1.val+1:=by dsimp only [v];have hh:=congrArg Fin.val hqr;omega
        have hvp:=backward_shifted_candidate_present nu start finish q v T (decide_eq_true hfp) hroot
          hqdata.2.1 hqrow hleft hvr rfl
        have hvlen:=YoungDiagram.mem_iff_lt_rowLen.mp (of_decide_eq_true hvp)
        have hentry:=hqdata.2.2.2
        rw [hqr] at hentry
        have heentry : H a=(start.2.val : ℤ)-(q.2.val : ℤ):=by
          change H (a.1,c.2)=(start.2.val : ℤ)-(q.2.val : ℤ)
          rw [hm.1]
          exact hentry
        dsimp only [v] at hvlen
        have hcol:=congrArg Fin.val hm.1
        omega
    · dsimp only [a] at hab
      have hcast : (a.1.val : ℤ)+1=(c.1.val : ℤ):=by exact_mod_cast har
      have hbupper:=hab.2
      change H a ≤ (nu.colLen c.2.val : ℤ)-(a.1.val : ℤ)-1 at hbupper
      omega
  · exact hH c hc

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReverseHookBounds
-- END Solutions.HookContentReverseHookBounds

-- BEGIN Solutions.HookContentReversePrefix
section p2mFlat_Solutions_HookContentReversePrefix

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

def reverseSweepCells (B k : ℕ) (hk : k ≤ B*B) : List (HookGrid B):=
  List.ofFn (fun t : Fin k=>codeCell (Fin.castLE hk t))

lemma reverseSweepCells_full (B : ℕ) : reverseSweepCells B (B*B) le_rfl=(gridOrder B).reverse := by
  unfold reverseSweepCells gridOrder
  simp only [← List.map_reverse,List.reverse_reverse,List.ofFn_eq_map,Fin.castLE_refl]

lemma reverseSweepCells_succ (B k : ℕ) (hk : k+1 ≤ B*B) :
    reverseSweepCells B (k+1) hk=reverseSweepCells B k (by omega)++[codeCell ⟨k,by omega⟩] := by
  unfold reverseSweepCells
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

lemma cellCode_adjacent_predecessor {B : ℕ} {a b : HookGrid B}
    (hcode : cellCode a+1=cellCode b) (hb : 0 < b.1.val) :
    a.1.val+1=b.1.val ∧ a.2=b.2 := by
  let d : HookGrid B:=(⟨b.1.val-1,by have hh:=b.1.isLt;omega⟩,b.2)
  have hd : cellCode d+1=cellCode b:=by
    change b.1.val-1+B*b.2.val+1=b.1.val+B*b.2.val
    omega
  have had : a=d:=cellCode_injective B (by omega)
  rw [had]
  exact ⟨by dsimp only [d];omega,rfl⟩

lemma hookUnupdate_earlier {B : ℕ} (H : Filling B) (start finish a : HookGrid B)
    (ha : cellCode a < cellCode start) : hookUnupdate H start finish a=H a := by
  unfold hookUnupdate
  have hn : a≠start:=by intro he;subst a;omega
  rw [if_neg hn]
  rw [dif_neg]
  intro hh
  have hsa : start ≤ a:=⟨hh.2.1.le,hh.1.ge⟩
  have hc:=cellCode_mono hsa
  omega

/-  The invariant needed by the inverse sweep, before processing code k. -/
def ReverseInvariant {B : ℕ} (nu : YoungDiagram) (b : ℤ) (k : ℕ) (state : HCState B) : Prop :=
  RegionOrdered (processedRegion B nu k) (shiftedFilling state.1) ∧
  EntryBounds (diagramHookGrid B nu) b state.1 ∧ IsHookTabloid nu state.2 ∧
  (∀ a,diagramHookGrid B nu a=true → cellCode a < k → state.2 a=0) ∧
  (∀ hk : k < B*B,diagramHookGrid B nu (codeCell ⟨k,hk⟩)=true →
    ∀ q∈candidateSet nu (codeCell ⟨k,hk⟩) state.2,
      (backwardRun (codeCell ⟨k,hk⟩) (diagramHookGrid B nu) state.1 q).2=codeCell ⟨k,hk⟩)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReversePrefix
-- END Solutions.HookContentReversePrefix

-- BEGIN Solutions.HookContentReverseStepReach
section p2mFlat_Solutions_HookContentReverseStepReach

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma backwardProcess_next_reaches {B : ℕ} (nu : YoungDiagram) (hB : nu.cells.card ≤ B)
    (state : HCState B) (start nextStart : HookGrid B)
    (hcode : cellCode start+1=cellCode nextStart)
    (hH : IsHookTabloid nu state.2)
    (horder : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling state.1))
    (hreach : diagramHookGrid B nu start=true → ∀ q∈candidateSet nu start state.2,
      (backwardRun start (diagramHookGrid B nu) state.1 q).2=start)
    (hnp : diagramHookGrid B nu nextStart=true) :
    ∀ q∈candidateSet nu nextStart (backwardProcess B nu state start).2,
      (backwardRun nextStart (diagramHookGrid B nu) (backwardProcess B nu state start).1 q).2=nextStart := by
  by_cases hnrow : nextStart.1.val=0
  · intro q hq
    have hdata:=(mem_candidateSet nu nextStart _ q).mp hq
    exact backwardRun_reaches_first_row nu nextStart q _ hnrow (decide_eq_true hdata.1) hdata.2.2.1
  · have hpos : 0 < nextStart.1.val:=by omega
    obtain ⟨hrow,hcol⟩:=cellCode_adjacent_predecessor hcode hpos
    have hsp : diagramHookGrid B nu start=true:=decide_eq_true
      (nu.up_left_mem (show start.1.val ≤ nextStart.1.val by omega) (by rw [hcol]) (of_decide_eq_true hnp))
    let finish:=firstCandidate nu state.1 state.2 start
    have hmem : finish∈candidateSet nu start state.2:=firstCandidate_mem nu state.1 state.2 start
      (candidateSet_nonempty nu hB start (of_decide_eq_true hsp) state.2 hH)
    rw [backwardProcess_present nu state start hsp]
    exact candidate_reaches_after_hookUnupdate nu start finish nextStart state.1 state.2 hmem (hreach hsp)
      (firstCandidate_key_le nu state.1 state.2 start) horder hrow.symm hcol.symm

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReverseStepReach
-- END Solutions.HookContentReverseStepReach

-- BEGIN Solutions.HookContentReverseInvariantStep
section p2mFlat_Solutions_HookContentReverseInvariantStep

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma reverseInvariant_step {B : ℕ} (nu : YoungDiagram) (hB : nu.cells.card ≤ B) (b : ℤ)
    (k : ℕ) (hk : k < B*B) (state : HCState B) (hi : ReverseInvariant nu b k state) :
    ReverseInvariant nu b (k+1) (backwardProcess B nu state (codeCell ⟨k,hk⟩)) := by
  obtain ⟨horder,hbounds,hH,hzero,hreach⟩:=hi
  let start : HookGrid B:=codeCell ⟨k,hk⟩
  have hcode : cellCode start=k:=cellCode_codeCell ⟨k,hk⟩
  have horder' : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling state.1):=by rw [hcode];exact horder
  have hreach' : diagramHookGrid B nu start=true → ∀ q∈candidateSet nu start state.2,
      (backwardRun start (diagramHookGrid B nu) state.1 q).2=start:=hreach hk
  have hnext : ∀ hkn : k+1 < B*B,diagramHookGrid B nu (codeCell ⟨k+1,hkn⟩)=true →
      ∀ q∈candidateSet nu (codeCell ⟨k+1,hkn⟩) (backwardProcess B nu state start).2,
        (backwardRun (codeCell ⟨k+1,hkn⟩) (diagramHookGrid B nu) (backwardProcess B nu state start).1 q).2=codeCell ⟨k+1,hkn⟩:=by
    intro hkn hnp
    exact backwardProcess_next_reaches nu hB state start _ (by rw [hcode,cellCode_codeCell]) hH horder' hreach' hnp
  change ReverseInvariant nu b (k+1) (backwardProcess B nu state start)
  cases hs : diagramHookGrid B nu start with
  | false=>
    have hnext' := hnext
    rw [backwardProcess_absent nu state start hs] at hnext' ⊢
    refine ⟨regionOrdered_mono horder (fun a ha=>⟨ha.1,by have hh:=ha.2;omega⟩),hbounds,hH,?_,hnext'⟩
    intro a hap hacode
    by_cases hak : cellCode a < k
    · exact hzero a hap hak
    · have hae : a=start:=cellCode_injective B (by omega)
      subst a
      rw [hs] at hap
      cases hap
  | true=>
    let finish:=firstCandidate nu state.1 state.2 start
    have hmem : finish∈candidateSet nu start state.2:=firstCandidate_mem nu state.1 state.2 start
      (candidateSet_nonempty nu hB start (of_decide_eq_true hs) state.2 hH)
    have hfp : diagramHookGrid B nu finish=true:=decide_eq_true ((mem_candidateSet nu start _ finish).mp hmem).1
    have hfr:=hreach' hs finish hmem
    have hmin : ∀ q∈candidateSet nu start state.2,backwardPathKey start (diagramHookGrid B nu) state.1 finish ≤ backwardPathKey start (diagramHookGrid B nu) state.1 q:=
      firstCandidate_key_le nu state.1 state.2 start
    have hrunorder:=backwardRun_regionOrdered_of_reaches nu start finish state.1 hfp hfr horder'
    rw [hcode] at hrunorder
    have hrunbounds:=backwardRun_entryBounds_of_reaches nu start finish state.1 b hfp hfr horder' hbounds
    have hhook:=hookUnupdate_isHookTabloid_of_paths nu hB start finish state.1 state.2 hH hmem (hreach' hs) hmin
    have hnext' := hnext
    rw [backwardProcess_present nu state start hs] at hnext' ⊢
    refine ⟨hrunorder,hrunbounds,hhook,?_,hnext'⟩
    intro a hap hacode
    change hookUnupdate state.2 start finish a=0
    by_cases hak : cellCode a < k
    · rw [hookUnupdate_earlier state.2 start finish a (by omega)]
      exact hzero a hap hak
    · have hae : a=start:=cellCode_injective B (by omega)
      subst a
      simp only [hookUnupdate,if_true]

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReverseInvariantStep
-- END Solutions.HookContentReverseInvariantStep

-- BEGIN Solutions.HookContentReverseProcessInverse
section p2mFlat_Solutions_HookContentReverseProcessInverse

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma processCell_reverseWithEndpoint {B : ℕ} (nu : YoungDiagram) (state : HCState B) (start finish : HookGrid B)
    (hs : diagramHookGrid B nu start=true) (hfinish : finish∈candidateSet nu start state.2)
    (hreach : (backwardRun start (diagramHookGrid B nu) state.1 finish).2=start)
    (ho : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling state.1)) :
    processCell (diagramHookGrid B nu) (reverseWithEndpoint (diagramHookGrid B nu) state start finish) start=state := by
  have hrun:=jtRun_backwardRun_inverse nu start finish state.1
    (decide_eq_true ((mem_candidateSet nu start _ finish).mp hfinish).1) hreach ho
  have hdata:=((mem_candidateSet nu start _ finish).mp hfinish).2
  have hhook:=hookUnupdate_update state.2 start finish hdata.1 hdata.2.2
  unfold processCell reverseWithEndpoint
  rw [hs]
  dsimp only
  rw [hrun]
  exact Prod.ext rfl hhook

lemma processCell_backwardProcess {B : ℕ} (nu : YoungDiagram) (hB : nu.cells.card ≤ B) (b : ℤ)
    (k : ℕ) (hk : k < B*B) (state : HCState B) (hi : ReverseInvariant nu b k state) :
    processCell (diagramHookGrid B nu) (backwardProcess B nu state (codeCell ⟨k,hk⟩)) (codeCell ⟨k,hk⟩)=state := by
  let start : HookGrid B:=codeCell ⟨k,hk⟩
  change processCell (diagramHookGrid B nu) (backwardProcess B nu state start) start=state
  cases hs : diagramHookGrid B nu start with
  | false=>rw [backwardProcess_absent nu state start hs];unfold processCell;rw [hs];rfl
  | true=>
    let finish:=firstCandidate nu state.1 state.2 start
    have hmem : finish∈candidateSet nu start state.2:=firstCandidate_mem nu state.1 state.2 start
      (candidateSet_nonempty nu hB start (of_decide_eq_true hs) state.2 hi.2.2.1)
    have hreach:=hi.2.2.2.2 hk hs finish hmem
    have horder : RegionOrdered (processedRegion B nu (cellCode start)) (shiftedFilling state.1):=by
      rw [cellCode_codeCell]
      exact hi.1
    rw [backwardProcess_present nu state start hs]
    exact processCell_reverseWithEndpoint nu state start finish hs hmem hreach horder

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReverseProcessInverse
-- END Solutions.HookContentReverseProcessInverse

-- BEGIN Solutions.SchurSemistandardDimension
section p2mFlat_Solutions_SchurSemistandardDimension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma polynomialRepresentation_one {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    QAlgorithms.Schur.polynomialRepresentation lam (1 : Op (Fin d))=1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (QAlgorithms.Schur.schurModule lam).starProjection
    (Matrix.toEuclideanLin (QAlgorithms.piKron n (1 : Op (Fin d))) x.val)=x.val
  have he : QAlgorithms.piKron n (1 : Op (Fin d))=1 := tensor_one n
  rw [he]
  have hx : Matrix.toEuclideanLin (1 : Op (Word n d)) x.val=x.val := by
    simp only [Matrix.toEuclideanLin,Matrix.toLpLin_one,LinearMap.id_apply]
  rw [hx]
  exact (QAlgorithms.Schur.schurModule lam).starProjection_eq_self_iff.mpr x.property

lemma schurModule_finrank_semistandard {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    Module.finrank ℂ (QAlgorithms.Schur.schurModule lam)=
      (Finset.univ.filter (QAlgorithms.Schur.IsSemistandardFilling lam)).card := by
  have he := KWSpectrum.Estimator.eq_20 lam (1 : Op (Fin d)) (by simp) (fun _ => 1)
  have hId : (1 : Op (Fin d))*Matrix.diagonal (fun _ : Fin d => ((1:ℝ):ℂ))*star (1 : Op (Fin d))=1 := by simp
  rw [hId,polynomialRepresentation_one,LinearMap.trace_one] at he
  have hpoly : MvPolynomial.eval (fun _ => (1:ℝ)) (QAlgorithms.Schur.schurPolynomial lam)=
      ((Finset.univ.filter (QAlgorithms.Schur.IsSemistandardFilling lam)).card:ℝ) := by
    simp [QAlgorithms.Schur.schurPolynomial]
  rw [hpoly] at he
  exact_mod_cast he

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SchurSemistandardDimension
-- END Solutions.SchurSemistandardDimension

-- BEGIN Solutions.BoundedSemistandardFilling
section p2mFlat_Solutions_BoundedSemistandardFilling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-  Mathlib's bounded tableaux and the published cell-filling model use the
same row and column conditions. -/
def boundedSemistandardFilling {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n)
    (T : BoundedSemistandard lam.val d) :
    {f : lam.val.cells → Fin d // QAlgorithms.Schur.IsSemistandardFilling lam f} where
  val:=boundedSemistandardCells T
  property:=by
    intro a b
    constructor
    · intro hr hc
      change T.val a.val.1 a.val.2 ≤ T.val b.val.1 b.val.2
      rw [hr]
      exact T.val.row_weak hc b.property
    · intro hc hr
      change T.val a.val.1 a.val.2 < T.val b.val.1 b.val.2
      rw [hc]
      exact T.val.col_strict hr b.property

def fillingToBoundedSemistandard {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n)
    (f : lam.val.cells → Fin d) (hf : QAlgorithms.Schur.IsSemistandardFilling lam f) :
    BoundedSemistandard lam.val d := by
  let T : SemistandardYoungTableau lam.val :=
    {entry:=fun i j=>if h : (i,j)∈lam.val.cells then (f ⟨(i,j),h⟩).val else 0
     row_weak':=by
       intro i a b hab hb
       have ha : (i,a)∈lam.val:=lam.val.up_left_mem le_rfl hab.le hb
       change (i,a)∈lam.val.cells at ha
       change (i,b)∈lam.val.cells at hb
       rw [dif_pos ha,dif_pos hb]
       exact (hf ⟨(i,a),ha⟩ ⟨(i,b),hb⟩).1 rfl hab
     col_strict':=by
       intro a b j hab hb
       have ha : (a,j)∈lam.val:=lam.val.up_left_mem hab.le le_rfl hb
       change (a,j)∈lam.val.cells at ha
       change (b,j)∈lam.val.cells at hb
       rw [dif_pos ha,dif_pos hb]
       exact (hf ⟨(a,j),ha⟩ ⟨(b,j),hb⟩).2 rfl hab
     zeros':=by intro i j hn;change (i,j)∉lam.val.cells at hn;exact dif_neg hn}
  refine ⟨T,?_⟩
  intro i j hc
  change (i,j)∈lam.val.cells at hc
  change (if h : (i,j)∈lam.val.cells then (f ⟨(i,j),h⟩).val else 0) < d
  rw [dif_pos hc]
  exact (f ⟨(i,j),hc⟩).isLt

lemma fillingToBoundedSemistandard_cells {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n)
    (f : lam.val.cells → Fin d) (hf : QAlgorithms.Schur.IsSemistandardFilling lam f) :
    boundedSemistandardCells (fillingToBoundedSemistandard lam f hf)=f := by
  funext c
  apply Fin.ext
  simp only [boundedSemistandardCells,fillingToBoundedSemistandard]
  change (if h : (c.val.1,c.val.2)∈lam.val.cells then (f ⟨(c.val.1,c.val.2),h⟩).val else 0)=(f c).val
  rw [dif_pos c.property]

/-  The finite cell encodings form an actual equivalence, not only a
cardinality comparison. -/
def boundedSemistandardEquivFilling {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    BoundedSemistandard lam.val d ≃ {f : lam.val.cells → Fin d // QAlgorithms.Schur.IsSemistandardFilling lam f} :=
  Equiv.ofBijective (boundedSemistandardFilling lam)
    ⟨fun T U he=>boundedSemistandardCells_injective lam.val d (congrArg Subtype.val he),by
      intro f
      refine ⟨fillingToBoundedSemistandard lam f.val f.property,?_⟩
      apply Subtype.ext
      exact fillingToBoundedSemistandard_cells lam f.val f.property⟩

lemma boundedSemistandard_card {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    Fintype.card (BoundedSemistandard lam.val d)=
      (Finset.univ.filter (QAlgorithms.Schur.IsSemistandardFilling lam)).card := by
  let S:=Finset.univ.filter (QAlgorithms.Schur.IsSemistandardFilling lam)
  let e : {f : lam.val.cells → Fin d // QAlgorithms.Schur.IsSemistandardFilling lam f} ≃ S :=
    {toFun:=fun f=>⟨f.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property⟩⟩
     invFun:=fun f=>⟨f.val,(Finset.mem_filter.mp f.property).2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  have he:=Fintype.card_congr ((boundedSemistandardEquivFilling lam).trans e)
  simpa only [S,Fintype.card_coe] using he

lemma schurModule_finrank_boundedSemistandard {d n : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    Module.finrank ℂ (QAlgorithms.Schur.schurModule lam)=Fintype.card (BoundedSemistandard lam.val d) :=
  (schurModule_finrank_semistandard lam).trans (boundedSemistandard_card lam).symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BoundedSemistandardFilling
-- END Solutions.BoundedSemistandardFilling

-- BEGIN Solutions.SemistandardHeight
section p2mFlat_Solutions_SemistandardHeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma semistandard_entry_ge_row {nu : YoungDiagram} (T : SemistandardYoungTableau nu)
    (i j : ℕ) (hc : (i,j)∈nu) : i ≤ T i j := by
  induction i with
  | zero=>exact Nat.zero_le _
  | succ i ih=>
    have hc' : (i,j)∈nu:=nu.up_left_mem (Nat.le_succ i) le_rfl hc
    have h:=T.col_strict (Nat.lt_succ_self i) hc
    exact Nat.succ_le_of_lt ((ih hc').trans_lt h)

lemma boundedSemistandard_height {nu : YoungDiagram} {d : ℕ} (T : BoundedSemistandard nu d) :
    nu.colLen 0 ≤ d := by
  by_contra hh
  have hd : d < nu.colLen 0:=by omega
  have hc : (d,0)∈nu:=YoungDiagram.mem_iff_lt_colLen.mpr hd
  have hlo:=semistandard_entry_ge_row T.val d 0 hc
  have hhi:=T.property d 0 hc
  omega

lemma boundedSemistandard_card_absent (nu : YoungDiagram) (d : ℕ) (h : ¬nu.colLen 0 ≤ d) :
    Fintype.card (BoundedSemistandard nu d)=0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun T=>h (boundedSemistandard_height T)⟩

lemma weylDim_eq_card_boundedSemistandard {n d : ℕ} (lam : Shape n) :
    weylDim d lam=Fintype.card (BoundedSemistandard lam.val d) := by
  by_cases h : height lam ≤ d
  · unfold weylDim
    rw [dif_pos h]
    convert schurModule_finrank_boundedSemistandard (shapeAt lam h) using 1
    rfl
  · rw [boundedSemistandard_card_absent lam.val d h]
    simp only [weylDim,dif_neg h]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SemistandardHeight
-- END Solutions.SemistandardHeight

-- BEGIN Solutions.HookContentReverseInput
section p2mFlat_Solutions_HookContentReverseInput

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma semistandard_col_gap {nu : YoungDiagram} (T : SemistandardYoungTableau nu) (a b j : ℕ)
    (hab : a ≤ b) (hb : (b,j)∈nu) : T a j+b ≤ T b j+a := by
  induction b with
  | zero=>
    have he : a=0:=by omega
    subst a
    rfl
  | succ b ih=>
    by_cases hle : a ≤ b
    · have hb' : (b,j)∈nu:=nu.up_left_mem (Nat.le_succ b) le_rfl hb
      have hgap:=ih hle hb'
      have hstep:=T.col_strict (Nat.lt_succ_self b) hb
      change T b j < T (b+1) j at hstep
      omega
    · have he : a=b+1:=by omega
      subst a
      rfl

def extendTableau {nu : YoungDiagram} {b B : ℕ} (T : BoundedSemistandard nu b) : Filling B:=
  fun c=>if hc : (c.1.val,c.2.val)∈nu then (T.val c.1.val c.2.val : ℤ)+1 else 0

def extendHook {nu : YoungDiagram} {B : ℕ} (H : HookTabloid nu) : Filling B:=
  fun c=>if hc : (c.1.val,c.2.val)∈nu.cells then (H ⟨(c.1.val,c.2.val),hc⟩).val else 0

lemma extendHook_valid {nu : YoungDiagram} {B : ℕ} (H : HookTabloid nu) : IsHookTabloid (B:=B) nu (extendHook H) := by
  intro c hc
  have hm : (c.1.val,c.2.val)∈nu.cells:=hc
  unfold extendHook
  rw [dif_pos hm]
  exact (H ⟨(c.1.val,c.2.val),hc⟩).property

lemma extendTableau_bounds {nu : YoungDiagram} {b B : ℕ} (T : BoundedSemistandard nu b) :
    EntryBounds (diagramHookGrid B nu) (b : ℤ) (extendTableau T) := by
  constructor
  · intro c hc
    have hm : (c.1.val,c.2.val)∈nu:=of_decide_eq_true hc
    unfold extendTableau
    rw [dif_pos hm]
    have hh:=T.property c.1.val c.2.val hm
    omega
  · intro c hc
    have hm : (c.1.val,c.2.val)∈nu:=of_decide_eq_true hc
    dsimp only [shiftedFilling,cellContent,extendTableau]
    rw [dif_pos hm]
    have hh:=semistandard_entry_ge_row T.val c.1.val c.2.val hm
    omega

lemma extendTableau_ordered {nu : YoungDiagram} {b B : ℕ} (T : BoundedSemistandard nu b) :
    RegionOrdered (processedRegion B nu 0) (shiftedFilling (extendTableau T)) := by
  constructor
  · intro a c ha hc hr hcol
    have hrval:=congrArg Fin.val hr
    have hT : T.val a.1.val a.2.val ≤ T.val c.1.val c.2.val:=by
      rw [hrval]
      exact T.val.row_weak hcol hc.1
    dsimp only [shiftedFilling,cellContent,extendTableau]
    rw [dif_pos ha.1,dif_pos hc.1]
    omega
  · intro a c ha hc hcol hrow
    have hcolval:=congrArg Fin.val hcol
    have hT:=semistandard_col_gap T.val a.1.val c.1.val c.2.val hrow.le hc.1
    dsimp only [shiftedFilling,cellContent,extendTableau]
    rw [dif_pos ha.1,dif_pos hc.1,hcolval]
    omega

lemma reverseInvariant_initial {B b : ℕ} (nu : YoungDiagram) (T : BoundedSemistandard nu b) (H : HookTabloid nu) :
    ReverseInvariant (B:=B) nu (b : ℤ) 0 (extendTableau T,extendHook H) := by
  refine ⟨extendTableau_ordered T,extendTableau_bounds T,extendHook_valid H,?_,?_⟩
  · intro a ha hcode
    omega
  · intro hk hs q hq
    have hdata:=(mem_candidateSet nu (codeCell ⟨0,hk⟩) _ q).mp hq
    apply backwardRun_reaches_first_row nu _ q _ ?_ (decide_eq_true hdata.1) hdata.2.2.1
    change 0 % B=0
    exact Nat.zero_mod B

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReverseInput
-- END Solutions.HookContentReverseInput

-- BEGIN Solutions.HookContentReverseSweep
section p2mFlat_Solutions_HookContentReverseSweep

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma reverseSweepCells_invariant (B k : ℕ) (hk : k ≤ B*B) (nu : YoungDiagram) (hB : nu.cells.card ≤ B)
    (b : ℤ) (state : HCState B) (hi : ReverseInvariant nu b 0 state) :
    ReverseInvariant nu b k ((reverseSweepCells B k hk).foldl (backwardProcess B nu) state) := by
  induction k with
  | zero=>exact hi
  | succ k ih=>
    rw [reverseSweepCells_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact reverseInvariant_step nu hB b k (by omega) _ (ih (by omega))

lemma backwardAlgorithm_invariant {B b : ℕ} (nu : YoungDiagram) (hB : nu.cells.card ≤ B)
    (T : BoundedSemistandard nu b) (H : HookTabloid nu) :
    ReverseInvariant nu (b : ℤ) (B*B) (backwardAlgorithm nu (extendTableau (B:=B) T,extendHook H)) := by
  have h:=reverseSweepCells_invariant B (B*B) le_rfl nu hB (b : ℤ) (extendTableau T,extendHook H)
    (reverseInvariant_initial nu T H)
  rw [reverseSweepCells_full] at h
  exact h

/-  Algorithm HC* produces a content tabloid, using the actual
first-candidate rule and the full source sweep. -/
lemma backwardAlgorithm_contentBounds {B b : ℕ} (nu : YoungDiagram) (hB : nu.cells.card ≤ B)
    (T : BoundedSemistandard nu b) (H : HookTabloid nu) :
    IsContentTabloid (diagramHookGrid B nu) b
      (backwardAlgorithm nu (extendTableau (B:=B) T,extendHook H)).1 := by
  exact (isContentTabloid_iff_entryBounds _ _ _).mpr (backwardAlgorithm_invariant nu hB T H).2.1

lemma backwardAlgorithm_hook_zero {B b : ℕ} (nu : YoungDiagram) (hB : nu.cells.card ≤ B)
    (T : BoundedSemistandard nu b) (H : HookTabloid nu) (a : HookGrid B) (ha : diagramHookGrid B nu a=true) :
    (backwardAlgorithm nu (extendTableau (B:=B) T,extendHook H)).2 a=0 :=
  (backwardAlgorithm_invariant nu hB T H).2.2.2.1 a ha (cellCode_bound a)

def backwardContent {nu : YoungDiagram} {b B : ℕ} (hB : nu.cells.card ≤ B)
    (T : BoundedSemistandard nu b) (H : HookTabloid nu) : ContentTabloid nu b :=
  fun a=>⟨(backwardAlgorithm nu (extendTableau (B:=B) T,extendHook H)).1 (diagramCellGrid hB a),
    backwardAlgorithm_contentBounds nu hB T H (diagramCellGrid hB a) (decide_eq_true a.property)⟩

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReverseSweep
-- END Solutions.HookContentReverseSweep

-- BEGIN Solutions.HookContentReverseSweepInverse
section p2mFlat_Solutions_HookContentReverseSweepInverse

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma reverseSweepCells_forward_inverse (B k : ℕ) (hk : k ≤ B*B) (nu : YoungDiagram) (hB : nu.cells.card ≤ B)
    (b : ℤ) (state : HCState B) (hi : ReverseInvariant nu b 0 state) :
    ((reverseSweepCells B k hk).reverse).foldl (processCell (diagramHookGrid B nu))
      ((reverseSweepCells B k hk).foldl (backwardProcess B nu) state)=state := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [reverseSweepCells_succ,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
    rw [List.foldl_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have hbefore:=reverseSweepCells_invariant B k (by omega) nu hB b state hi
    rw [processCell_backwardProcess nu hB b k (by omega) _ hbefore]
    exact ih (by omega)

/-  The complete forward sweep recovers every tableau--hook pair from the
content filling produced by the actual inverse sweep. -/
lemma backwardAlgorithm_forward_inverse {B b : ℕ} (nu : YoungDiagram) (hB : nu.cells.card ≤ B)
    (T : BoundedSemistandard nu b) (H : HookTabloid nu) :
    (gridOrder B).foldl (processCell (diagramHookGrid B nu))
      (backwardAlgorithm nu (extendTableau (B:=B) T,extendHook H))=(extendTableau T,extendHook H) := by
  have hh:=reverseSweepCells_forward_inverse B (B*B) le_rfl nu hB (b : ℤ) (extendTableau T,extendHook H)
    (reverseInvariant_initial nu T H)
  rw [reverseSweepCells_full,List.reverse_reverse] at hh
  exact hh

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReverseSweepInverse
-- END Solutions.HookContentReverseSweepInverse

-- BEGIN Solutions.HookContentReversePadding
section p2mFlat_Solutions_HookContentReversePadding

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma backwardRun_absent_read {B : ℕ} (start finish a : HookGrid B) (grid : HookGrid B → Bool) (T : Filling B)
    (hf : grid finish=true) (ha : grid a=false) : (backwardRun start grid T finish).1 a=T a := by
  apply backwardRun_read_not_ancestor start grid T finish a
  intro hanc
  have hh:=backwardAncestor_present start grid T finish a hf hanc
  rw [ha] at hh
  cases hh

lemma hookUnupdate_absent_read {B : ℕ} (nu : YoungDiagram) (start finish a : HookGrid B) (H : Filling B)
    (hs : diagramHookGrid B nu start=true) (hf : diagramHookGrid B nu finish=true)
    (hcol : start.2.val ≤ finish.2.val) (ha : diagramHookGrid B nu a=false) : hookUnupdate H start finish a=H a := by
  unfold hookUnupdate
  have han : a≠start:=by intro he;subst a;rw [hs] at ha;cases ha
  rw [if_neg han,dif_neg]
  intro hh
  have hap : (a.1.val,a.2.val)∈nu:=nu.up_left_mem hh.2.2 (by rw [hh.1];exact hcol) (of_decide_eq_true hf)
  have hh' : diagramHookGrid B nu a=true:=decide_eq_true hap
  rw [ha] at hh'
  cases hh'

lemma backwardProcess_absent_read {B : ℕ} (nu : YoungDiagram) (hB : nu.cells.card ≤ B)
    (state : HCState B) (hH : IsHookTabloid nu state.2) (start a : HookGrid B) (ha : diagramHookGrid B nu a=false) :
    (backwardProcess B nu state start).1 a=state.1 a ∧ (backwardProcess B nu state start).2 a=state.2 a := by
  cases hs : diagramHookGrid B nu start with
  | false=>rw [backwardProcess_absent nu state start hs];exact ⟨rfl,rfl⟩
  | true=>
    let finish:=firstCandidate nu state.1 state.2 start
    have hmem : finish∈candidateSet nu start state.2:=firstCandidate_mem nu state.1 state.2 start
      (candidateSet_nonempty nu hB start (of_decide_eq_true hs) state.2 hH)
    have hdata:=(mem_candidateSet nu start _ finish).mp hmem
    rw [backwardProcess_present nu state start hs]
    exact ⟨backwardRun_absent_read start finish a _ state.1 (decide_eq_true hdata.1) ha,
      hookUnupdate_absent_read nu start finish a state.2 hs (decide_eq_true hdata.1) hdata.2.2.1 ha⟩

lemma reverseSweepCells_absent_read (B k : ℕ) (hk : k ≤ B*B) (nu : YoungDiagram) (hB : nu.cells.card ≤ B)
    (b : ℤ) (state : HCState B) (hi : ReverseInvariant nu b 0 state) (a : HookGrid B) (ha : diagramHookGrid B nu a=false) :
    ((reverseSweepCells B k hk).foldl (backwardProcess B nu) state).1 a=state.1 a ∧
      ((reverseSweepCells B k hk).foldl (backwardProcess B nu) state).2 a=state.2 a := by
  induction k with
  | zero=>exact ⟨rfl,rfl⟩
  | succ k ih=>
    rw [reverseSweepCells_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have hbefore:=reverseSweepCells_invariant B k (by omega) nu hB b state hi
    have hread:=backwardProcess_absent_read nu hB _ hbefore.2.2.1 (codeCell ⟨k,by omega⟩) a ha
    have hp:=ih (by omega)
    exact ⟨hread.1.trans hp.1,hread.2.trans hp.2⟩

lemma backwardAlgorithm_absent_zero {B b : ℕ} (nu : YoungDiagram) (hB : nu.cells.card ≤ B)
    (T : BoundedSemistandard nu b) (H : HookTabloid nu) (a : HookGrid B) (ha : diagramHookGrid B nu a=false) :
    (backwardAlgorithm nu (extendTableau (B:=B) T,extendHook H)).1 a=0 ∧
      (backwardAlgorithm nu (extendTableau (B:=B) T,extendHook H)).2 a=0 := by
  have hh:=reverseSweepCells_absent_read B (B*B) le_rfl nu hB (b : ℤ) (extendTableau T,extendHook H)
    (reverseInvariant_initial nu T H) a ha
  rw [reverseSweepCells_full] at hh
  have hn : (a.1.val,a.2.val)∉nu:=by intro hm;have hh':=decide_eq_true hm;change diagramHookGrid B nu a=true at hh';rw [ha] at hh';cases hh'
  have hn' : (a.1.val,a.2.val)∉nu.cells:=hn
  exact ⟨hh.1.trans (dif_neg hn),hh.2.trans (dif_neg hn')⟩

lemma backwardAlgorithm_hook_eq_zero {B b : ℕ} (nu : YoungDiagram) (hB : nu.cells.card ≤ B)
    (T : BoundedSemistandard nu b) (H : HookTabloid nu) :
    (backwardAlgorithm nu (extendTableau (B:=B) T,extendHook H)).2=fun _=>0 := by
  funext a
  cases ha : diagramHookGrid B nu a with
  | false=>exact (backwardAlgorithm_absent_zero nu hB T H a ha).2
  | true=>exact backwardAlgorithm_hook_zero nu hB T H a ha

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentReversePadding
-- END Solutions.HookContentReversePadding

-- BEGIN Solutions.HookContentMapRightInverse
section p2mFlat_Solutions_HookContentMapRightInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma extendContent_backwardContent {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B)
    (T : BoundedSemistandard nu b) (H : HookTabloid nu) :
    extendContent (B:=B) (backwardContent hB T H)=
      (backwardAlgorithm nu (extendTableau (B:=B) T,extendHook H)).1 := by
  funext a
  cases ha : diagramHookGrid B nu a with
  | false=>
    have hn : (a.1.val,a.2.val)∉nu.cells:=by intro hm;have hh:=decide_eq_true hm;change diagramHookGrid B nu a=true at hh;rw [ha] at hh;cases hh
    rw [extendContent,dif_neg hn]
    exact (backwardAlgorithm_absent_zero nu hB T H a ha).1.symm
  | true=>
    have hm : (a.1.val,a.2.val)∈nu.cells:=of_decide_eq_true ha
    rw [extendContent,dif_pos hm]
    change (backwardAlgorithm nu (extendTableau (B:=B) T,extendHook H)).1 (diagramCellGrid hB ⟨(a.1.val,a.2.val),hm⟩)=_
    have he : diagramCellGrid hB ⟨(a.1.val,a.2.val),hm⟩=a:=Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    rw [he]

lemma algorithm_backwardContent {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B)
    (T : BoundedSemistandard nu b) (H : HookTabloid nu) :
    algorithm (diagramHookGrid B nu) (extendContent (B:=B) (backwardContent hB T H))=(extendTableau T,extendHook H) := by
  have hpair : (extendContent (B:=B) (backwardContent hB T H),fun _=>0)=
      backwardAlgorithm nu (extendTableau (B:=B) T,extendHook H):=Prod.ext
    (extendContent_backwardContent hB T H) (backwardAlgorithm_hook_eq_zero nu hB T H).symm
  unfold algorithm
  rw [hpair]
  exact backwardAlgorithm_forward_inverse nu hB T H

/-  The actual inverse content map is a right inverse for Algorithm HC. -/
lemma forward_backwardContent {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B)
    (T : BoundedSemistandard nu b) (H : HookTabloid nu) : forward hB (backwardContent hB T H)=(T,H) := by
  apply Prod.ext
  · apply boundedSemistandardCells_injective nu b
    rw [forward_tableau_cells]
    funext a
    apply Fin.ext
    dsimp only [gridTableauLabels]
    rw [algorithm_backwardContent hB T H]
    dsimp only
    have hm : ((diagramCellGrid hB a).1.val,(diagramCellGrid hB a).2.val)∈nu:=a.property
    rw [extendTableau,dif_pos hm]
    change (((T.val a.val.1 a.val.2 : ℤ)+1-1).toNat)=T.val a.val.1 a.val.2
    simp only [add_sub_cancel_right,Int.toNat_natCast]
  · funext a
    apply Subtype.ext
    change (algorithm (diagramHookGrid B nu) (extendContent (B:=B) (backwardContent hB T H))).2 (diagramCellGrid hB a)=(H a).val
    rw [algorithm_backwardContent hB T H]
    dsimp only
    have hm : ((diagramCellGrid hB a).1.val,(diagramCellGrid hB a).2.val)∈nu.cells:=a.property
    rw [extendHook,dif_pos hm]
    have he : (⟨((diagramCellGrid hB a).1.val,(diagramCellGrid hB a).2.val),hm⟩ : nu.cells)=a:=Subtype.ext rfl
    rw [he]

lemma forward_surjective {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B) : Function.Surjective (@forward nu b B hB) := by
  intro p
  exact ⟨backwardContent hB p.1 p.2,forward_backwardContent hB p.1 p.2⟩

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentMapRightInverse
-- END Solutions.HookContentMapRightInverse


-- BEGIN Solutions.YoungFourierRepresentation
section p2mFlat_Solutions_YoungFourierRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26
open GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngMatrixAt (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) :
    Equiv.Perm (Fin n) →* Op (SYT lam) :=
  (youngEndToMatrix lam).toMonoidHom.comp (youngRepresentationAt lam n hn)

lemma youngMatrixAt_unitary (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n)
    (g : Equiv.Perm (Fin n)) : (youngMatrixAt lam n hn g)ᴴ*youngMatrixAt lam n hn g=1 := by
  cases n with
  | zero =>
    have hg : g=1 := Subsingleton.elim _ _
    rw [hg,map_one,Matrix.conjTranspose_one,Matrix.one_mul]
  | succ n => exact youngMatrixRepresentationPlus_unitary lam n hn g

def youngUnitaryAt (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (SYT lam) ℂ where
  toFun g := ⟨youngMatrixAt lam n hn g,Matrix.mem_unitaryGroup_iff'.mpr (youngMatrixAt_unitary lam n hn g)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g h)

def youngTableauCoordinates {n : ℕ} (lam : Shape n) : SYT lam.val ≃ Fin (spechtDim lam) :=
  (Fintype.equivFin (SYT lam.val)).trans (finCongr (spechtDim_eq_card_standardTableaux lam).symm)

def youngFiniteUnitary {n : ℕ} (lam : Shape n) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin (spechtDim lam)) ℂ :=
  (reindexUnitaryHom (youngTableauCoordinates lam)).comp (youngUnitaryAt lam.val n lam.property.1)

lemma youngMatrixAt_entry (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n)
    (g : Equiv.Perm (Fin n)) (T U : SYT lam) :
    youngMatrixAt lam n hn g T U=(youngRepresentationAt lam n hn g (vT U)) T := by
  change youngEndToMatrix lam (youngRepresentationAt lam n hn g) T U=_
  change (((Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam)).conjAlgEquiv ℂ)
    (youngRepresentationAt lam n hn g)) (Pi.single U 1) T=_
  simp only [LinearEquiv.conjAlgEquiv_apply,LinearMap.comp_apply,
    Finsupp.linearEquivFunOnFinite_symm_single]
  change (Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam))
    ((youngRepresentationAt lam n hn g) ((Finsupp.linearEquivFunOnFinite ℂ ℂ (SYT lam)).symm (Pi.single U 1))) T=_
  rw [Finsupp.linearEquivFunOnFinite_symm_single]
  rfl

lemma youngFiniteUnitary_trace {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) :
    (youngFiniteUnitary lam g : Op (Fin (spechtDim lam))).trace=QAlgorithms.Schur.spechtCharacter lam g := by
  change (Matrix.reindex (youngTableauCoordinates lam) (youngTableauCoordinates lam)
    (youngMatrixAt lam.val n lam.property.1 g)).trace=_
  change (∑ i : Fin (spechtDim lam), youngMatrixAt lam.val n lam.property.1 g
    ((youngTableauCoordinates lam).symm i) ((youngTableauCoordinates lam).symm i))=_
  rw [(youngTableauCoordinates lam).symm.sum_comp (fun T => youngMatrixAt lam.val n lam.property.1 g T T)]
  simp only [youngMatrixAt_entry]
  exact youngCharacter_eq_spechtCharacter lam g

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFourierRepresentation
-- END Solutions.YoungFourierRepresentation

-- BEGIN Solutions.YoungFourierMatrix
section p2mFlat_Solutions_YoungFourierMatrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngFiniteUnitary_entry {n : ℕ} (lam : Shape n) (g : Equiv.Perm (Fin n)) (T U : SYT lam.val) :
    (youngFiniteUnitary lam g : Op (Fin (spechtDim lam)))
      (youngTableauCoordinates lam T) (youngTableauCoordinates lam U)=
      (youngRepresentationAt lam.val n lam.property.1 g (vT U)) T := by
  change youngMatrixAt lam.val n lam.property.1 g
    ((youngTableauCoordinates lam).symm (youngTableauCoordinates lam T))
    ((youngTableauCoordinates lam).symm (youngTableauCoordinates lam U))=_
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,youngMatrixAt_entry]

/-  The source's standard Fourier coefficient in Young's orthogonal basis. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFourierMatrix
-- END Solutions.YoungFourierMatrix

-- BEGIN Solutions.YoungBranchMatrices
section p2mFlat_Solutions_YoungBranchMatrices

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngAppendEmbedding {mu lam : YoungDiagram} (h : YoungEdge mu lam) : SYT mu ↪ SYT lam :=
  ⟨appendStandardTableau h,appendStandardTableau_injective h⟩

lemma vT_to_basisColumn {lam : YoungDiagram} (T : SYT lam) :
    (fun U => vT T U)=basisColumn T := by
  funext U
  simp only [vT,Finsupp.single_apply,basisColumn]
  by_cases h : T=U
  · subst U;simp
  · simp [h,Ne.symm h]

lemma youngBranchEmbedding_function {mu lam : YoungDiagram} (h : YoungEdge mu lam) (x : V mu) :
    (fun U => youngBranchEmbedding h x U)=inclusionMatrix (youngAppendEmbedding h)*ᵥ(fun T => x T) := by
  induction x using Finsupp.induction_linear with
  | zero =>
    change (0 : SYT lam → ℂ)=inclusionMatrix (youngAppendEmbedding h)*ᵥ(0 : SYT mu → ℂ)
    rw [Matrix.mulVec_zero]
  | add x y hx hy =>
    change (fun U => youngBranchEmbedding h (x+y) U)=_
    simp only [map_add,Finsupp.add_apply,Matrix.mulVec_add]
    change ((fun U => youngBranchEmbedding h x U)+(fun U => youngBranchEmbedding h y U))=
      inclusionMatrix (youngAppendEmbedding h)*ᵥ((fun T => x T)+(fun T => y T))
    rw [Matrix.mulVec_add,hx,hy]
  | single T z =>
    rw [show Finsupp.single T z=z • vT T by simp [vT],map_smul,youngBranchEmbedding_single]
    change z • (fun U => vT (appendStandardTableau h T) U)=
      inclusionMatrix (youngAppendEmbedding h)*ᵥ(z • (fun U => vT T U))
    rw [vT_to_basisColumn,vT_to_basisColumn,Matrix.mulVec_smul,inclusionMatrix_mulVec_basisColumn]
    rfl

lemma youngMatrixAt_mulVec {lam : YoungDiagram} (n : ℕ) (hn : lam.cells.card=n)
    (g : Equiv.Perm (Fin n)) (x : V lam) :
    youngMatrixAt lam n hn g*ᵥ(fun T => x T)=(fun T => youngRepresentationAt lam n hn g x T) :=
  youngEndToMatrix_mulVec lam _ x

lemma youngBranchMatrix_intertwines {n : ℕ} (mu : Shape n) (lam : Shape (n+1))
    (h : YoungEdge mu.val lam.val) (g : Equiv.Perm (Fin n)) :
    youngMatrixAt lam.val (n+1) lam.property.1
      (g.viaEmbedding (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n)))*inclusionMatrix (youngAppendEmbedding h)=
      inclusionMatrix (youngAppendEmbedding h)*youngMatrixAt mu.val n mu.property.1 g := by
  ext U T
  have he := youngBranchEmbedding_intertwines mu.val lam.val h n mu.property.1 lam.property.1 g (vT T)
  have hv := congrArg (fun x : V lam.val => (fun V => x V)) he
  rw [youngBranchEmbedding_single] at hv
  rw [youngBranchEmbedding_function] at hv
  rw [← youngMatrixAt_mulVec n mu.property.1,← youngMatrixAt_mulVec (n+1) lam.property.1,
    vT_to_basisColumn,vT_to_basisColumn] at hv
  have hc := congrFun hv.symm U
  change (youngMatrixAt lam.val (n+1) lam.property.1
    (g.viaEmbedding (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n)))*ᵥ
    basisColumn (appendStandardTableau h T)) U=
      (inclusionMatrix (youngAppendEmbedding h)*ᵥ(youngMatrixAt mu.val n mu.property.1 g*ᵥbasisColumn T)) U at hc
  rw [matrix_mulVec_basisColumn,matrix_mulVec_basisColumn] at hc
  rw [matrix_mul_inclusion]
  simpa only [Matrix.submatrix_apply,id_eq,youngAppendEmbedding,Function.Embedding.coeFn_mk,
    Matrix.mul_apply,Matrix.mulVec,dotProduct] using hc

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungBranchMatrices
-- END Solutions.YoungBranchMatrices

-- BEGIN Solutions.PartitionedInclusions
section p2mFlat_Solutions_PartitionedInclusions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

variable {L b : Type} {A : L → Type} [Fintype L] [Fintype b]
  [DecidableEq L] [DecidableEq b] [∀ l,Fintype (A l)] [∀ l,DecidableEq (A l)]

def partitionInclusion (e : (Σ l,A l) ≃ b) (l : L) : A l ↪ b :=
  ⟨fun x => e ⟨l,x⟩,by intro x y h;exact eq_of_heq (Sigma.mk.inj (e.injective h)).2⟩

lemma partitionInclusion_complete (e : (Σ l,A l) ≃ b) :
    (∑ l : L,inclusionMatrix (partitionInclusion e l)*(inclusionMatrix (partitionInclusion e l))ᴴ)=1 := by
  have hE : inclusionMatrix e.toEmbedding*(inclusionMatrix e.toEmbedding)ᴴ=1 :=
    (Matrix.mul_eq_one_comm_of_equiv e.symm).mpr (inclusionMatrix_isometry e.toEmbedding)
  ext x y
  have he := congrArg (fun M : Op b => M x y) hE
  have hx (l : L) (z : A l) : inclusionMatrix (partitionInclusion e l) x z=
      inclusionMatrix e.toEmbedding x ⟨l,z⟩ := rfl
  have hy (l : L) (z : A l) : inclusionMatrix (partitionInclusion e l) y z=
      inclusionMatrix e.toEmbedding y ⟨l,z⟩ := rfl
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,hx,hy]
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sigma] using he

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_PartitionedInclusions
-- END Solutions.PartitionedInclusions

-- BEGIN Solutions.BranchTraceProducts
section p2mFlat_Solutions_BranchTraceProducts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma branch_trace_product {L b : Type} {A : L → Type}
    [Fintype L] [Fintype b] [DecidableEq b] [∀ l,Fintype (A l)]
    (J : (l : L) → Matrix b (A l) ℂ) (U V : Op b) (R : (l : L) → Op (A l))
    (hcomplete : (∑ l,J l*(J l)ᴴ)=1) (hinter : ∀ l,V*J l=J l*R l) :
    (U*V).trace=∑ l : L,((J l)ᴴ*U*J l*R l).trace := by
  calc
    _ = ((U*V)*(∑ l : L,J l*(J l)ᴴ)).trace := by rw [hcomplete,Matrix.mul_one]
    _ = ∑ l : L,((U*V)*(J l*(J l)ᴴ)).trace := by rw [Matrix.mul_sum,Matrix.trace_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Matrix.mul_assoc (U*V) (J l) _,Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
      rw [hinter]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_BranchTraceProducts
-- END Solutions.BranchTraceProducts

-- BEGIN Solutions.SymmetricCosets
section p2mFlat_Solutions_SymmetricCosets

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def prefixPermutation (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n+1)) :=
  Equiv.Perm.viaEmbeddingHom (QAlgorithms.Papers.Independent.Renew46.P26.prefixEmbedding (Nat.le_succ n))

def lastTransversal {n : ℕ} (i : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.swap i (Fin.last n)

lemma prefixPermutation_castSucc {n : ℕ} (g : Equiv.Perm (Fin n)) (i : Fin n) :
    prefixPermutation n g i.castSucc=(g i).castSucc :=
  Equiv.Perm.viaEmbedding_apply _ _ _

lemma prefixPermutation_last {n : ℕ} (g : Equiv.Perm (Fin n)) :
    prefixPermutation n g (Fin.last n)=Fin.last n := by
  apply Equiv.Perm.viaEmbedding_apply_of_notMem
  rintro ⟨i,hi⟩
  have he := congrArg (fun j : Fin (n+1) => j.val) hi
  change i.val=n at he
  omega

lemma prefixPermutation_injective (n : ℕ) : Function.Injective (prefixPermutation n) :=
  Equiv.Perm.viaEmbeddingHom_injective _

lemma lastTransversal_last {n : ℕ} (i : Fin (n+1)) : lastTransversal i (Fin.last n)=i :=
  Equiv.swap_apply_right _ _

/-  Distinct last-coordinate representatives lie in distinct left cosets of
S_n inside S_(n+1), with the source's prefix embedding convention. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricCosets
-- END Solutions.SymmetricCosets

-- BEGIN Solutions.YoungFiniteBranches
section p2mFlat_Solutions_YoungFiniteBranches

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngFiniteBranchMatrix {n : ℕ} (mu : Shape n) (lam : Shape (n+1))
    (h : YoungEdge mu.val lam.val) : Matrix (Fin (spechtDim lam)) (Fin (spechtDim mu)) ℂ :=
  Matrix.reindex (youngTableauCoordinates lam) (youngTableauCoordinates mu)
    (inclusionMatrix (youngAppendEmbedding h))

lemma youngFiniteBranch_intertwines {n : ℕ} (mu : Shape n) (lam : Shape (n+1))
    (h : YoungEdge mu.val lam.val) (g : Equiv.Perm (Fin n)) :
    (youngFiniteUnitary lam (prefixPermutation n g) : Op (Fin (spechtDim lam)))*youngFiniteBranchMatrix mu lam h=
      youngFiniteBranchMatrix mu lam h*(youngFiniteUnitary mu g : Op (Fin (spechtDim mu))) := by
  have he := congrArg (Matrix.reindex (youngTableauCoordinates lam) (youngTableauCoordinates mu))
    (youngBranchMatrix_intertwines mu lam h g)
  change Matrix.reindex _ _ _*Matrix.reindex _ _ _=Matrix.reindex _ _ _*Matrix.reindex _ _ _
  rw [reindex_mul,reindex_mul]
  exact he

lemma youngBranchInclusions_complete {n : ℕ} (lam : Shape (n+1)) :
    (∑ mu : YoungPredecessor n lam.val,inclusionMatrix (youngAppendEmbedding mu.property)*
      (inclusionMatrix (youngAppendEmbedding mu.property))ᴴ)=1 := by
  have h := partitionInclusion_complete (predecessorTableauxEquiv n lam.val lam.property.1)
  have he (mu : YoungPredecessor n lam.val) :
      partitionInclusion (predecessorTableauxEquiv n lam.val lam.property.1) mu=youngAppendEmbedding mu.property := rfl
  simpa only [he] using h

lemma youngFiniteBranches_complete {n : ℕ} (lam : Shape (n+1)) :
    (∑ mu : YoungPredecessor n lam.val,youngFiniteBranchMatrix mu.val lam mu.property*
      (youngFiniteBranchMatrix mu.val lam mu.property)ᴴ)=1 := by
  simp only [youngFiniteBranchMatrix,Matrix.conjTranspose_reindex,reindex_mul]
  have hs : (∑ mu : YoungPredecessor n lam.val,
      Matrix.reindex (youngTableauCoordinates lam) (youngTableauCoordinates lam)
        (inclusionMatrix (youngAppendEmbedding mu.property)*(inclusionMatrix (youngAppendEmbedding mu.property))ᴴ))=
      Matrix.reindex (youngTableauCoordinates lam) (youngTableauCoordinates lam)
        (∑ mu : YoungPredecessor n lam.val,inclusionMatrix (youngAppendEmbedding mu.property)*
          (inclusionMatrix (youngAppendEmbedding mu.property))ᴴ) := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.reindex_apply,Matrix.submatrix_apply]
  rw [hs,youngBranchInclusions_complete,reindex_one]

/-  Restricted matrix traces split into the actual multiplicity-free Young
predecessor blocks, also when the other factor is outside the subgroup. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFiniteBranches
-- END Solutions.YoungFiniteBranches

-- BEGIN Solutions.YoungFiniteYjm
section p2mFlat_Solutions_YoungFiniteYjm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngYjmPlus_last_sum (lam : YoungDiagram) (n : ℕ) (hn : lam.cells.card=n+1) :
    youngYjmPlus lam n hn (Fin.last n)=
      ∑ i : Fin n,youngOrthogonalRepresentationPlus lam n hn (lastTransversal i.castSucc) := by
  unfold youngYjmPlus yjm
  rw [Finset.sum_filter,Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_lt_last,ite_true,lt_self_iff_false,ite_false,add_zero,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [swapAlgebraElement,youngGroupAlgebraPlus_single,one_smul]
  rfl

def youngFiniteYjm {n : ℕ} (lam : Shape (n+1)) : Op (Fin (spechtDim lam)):=
  ∑ i : Fin n,(youngFiniteUnitary lam (lastTransversal i.castSucc) : Op (Fin (spechtDim lam)))

lemma youngFiniteYjm_entry {n : ℕ} (lam : Shape (n+1)) (T U : SYT lam.val) :
    youngFiniteYjm lam (youngTableauCoordinates lam T) (youngTableauCoordinates lam U)=
      (boxContent (U.val.val (Fin.cast lam.property.1.symm (Fin.last n))):ℂ)*(vT U) T := by
  have hs:=congrArg (fun L : Module.End ℂ (V lam.val)=>(L (vT U)) T)
    (youngYjmPlus_last_sum lam.val n lam.property.1)
  rw [youngYjmPlus_single] at hs
  simp only [Finsupp.smul_apply,smul_eq_mul,LinearMap.sum_apply,Finsupp.finsetSum_apply] at hs
  unfold youngFiniteYjm
  simp only [Matrix.sum_apply,youngFiniteUnitary_entry]
  exact hs.symm

lemma youngFiniteYjm_diagonal {n : ℕ} (lam : Shape (n+1)) :
    youngFiniteYjm lam=Matrix.diagonal (fun i=>
      (boxContent (((youngTableauCoordinates lam).symm i).val.val (Fin.cast lam.property.1.symm (Fin.last n))):ℂ)) := by
  ext i j
  obtain ⟨T,rfl⟩:=(youngTableauCoordinates lam).surjective i
  obtain ⟨U,rfl⟩:=(youngTableauCoordinates lam).surjective j
  rw [youngFiniteYjm_entry]
  simp only [Matrix.diagonal_apply,Equiv.symm_apply_apply,vT,Finsupp.single_apply]
  by_cases he : T=U
  · subst U;simp
  · have hcoords : youngTableauCoordinates lam T≠youngTableauCoordinates lam U:=
      fun hh=>he ((youngTableauCoordinates lam).injective hh)
    simp only [hcoords,if_false,Ne.symm he,mul_zero]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFiniteYjm
-- END Solutions.YoungFiniteYjm








-- BEGIN Solutions.ReindexedInclusions
section p2mFlat_Solutions_ReindexedInclusions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma reindex_inclusion {a b a' b' : Type} (ea : a ≃ a') (eb : b ≃ b') (e : a ↪ b) :
    Matrix.reindex eb ea (inclusionMatrix e)=
      inclusionMatrix ((ea.symm.toEmbedding.trans e).trans eb.toEmbedding) := by
  ext y x
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,inclusionMatrix,
    Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  by_cases h : eb.symm y=e (ea.symm x)
  · have h' : y=eb (e (ea.symm x)) := eb.symm_apply_eq.mp h
    simp only [if_pos h,if_pos h']
  · have h' : y≠eb (e (ea.symm x)) := fun he => h (eb.symm_apply_eq.mpr he)
    simp only [if_neg h,if_neg h']

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_ReindexedInclusions
-- END Solutions.ReindexedInclusions

-- BEGIN Solutions.YoungInductionSource
section p2mFlat_Solutions_YoungInductionSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

def youngFiniteAppendEmbedding {n : ℕ} (lam : Shape n) (mu : Shape (n+1))
    (h : YoungEdge lam.val mu.val) : Fin (spechtDim lam) ↪ Fin (spechtDim mu) :=
  ((youngTableauCoordinates lam).symm.toEmbedding.trans (youngAppendEmbedding h)).trans
    (youngTableauCoordinates mu).toEmbedding

lemma youngFiniteBranchMatrix_inclusion {n : ℕ} (lam : Shape n) (mu : Shape (n+1))
    (h : YoungEdge lam.val mu.val) :
    youngFiniteBranchMatrix lam mu h=inclusionMatrix (youngFiniteAppendEmbedding lam mu h) :=
  reindex_inclusion (youngTableauCoordinates lam) (youngTableauCoordinates mu) (youngAppendEmbedding h)

lemma youngFiniteAppendEmbedding_coordinate {n : ℕ} (lam : Shape n) (mu : Shape (n+1))
    (h : YoungEdge lam.val mu.val) (T : SYT lam.val) :
    youngFiniteAppendEmbedding lam mu h (youngTableauCoordinates lam T)=
      youngTableauCoordinates mu (appendStandardTableau h T) := by
  simp only [youngFiniteAppendEmbedding,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply,youngAppendEmbedding,Function.Embedding.coeFn_mk]

/-  The verified induction matrix has exactly the source's path-extension
coefficients, for each transversal word and each Young tableau. -/
end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungInductionSource
-- END Solutions.YoungInductionSource

-- BEGIN Solutions.YoungFiniteYjmBranches
section p2mFlat_Solutions_YoungFiniteYjmBranches

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngFiniteBranch_isometry {n : ℕ} (mu : Shape n) (lam : Shape (n+1)) (h : YoungEdge mu.val lam.val) :
    (youngFiniteBranchMatrix mu lam h)ᴴ*youngFiniteBranchMatrix mu lam h=1 := by
  rw [youngFiniteBranchMatrix_inclusion]
  exact inclusionMatrix_isometry _

lemma youngFiniteYjm_branch {n : ℕ} (mu : Shape n) (lam : Shape (n+1)) (h : YoungEdge mu.val lam.val) :
    youngFiniteYjm lam*youngFiniteBranchMatrix mu lam h=
      (boxContent (youngEdgeCorner h):ℂ) • youngFiniteBranchMatrix mu lam h := by
  rw [youngFiniteBranchMatrix_inclusion,youngFiniteYjm_diagonal]
  ext P Q
  obtain ⟨T,rfl⟩:=(youngTableauCoordinates mu).surjective Q
  simp only [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,inclusionMatrix]
  by_cases he : P=youngFiniteAppendEmbedding mu lam h (youngTableauCoordinates mu T)
  · rw [if_pos he]
    subst P
    rw [youngFiniteAppendEmbedding_coordinate,Equiv.symm_apply_apply]
    have hidx : Fin.cast lam.property.1.symm (Fin.last n)=
        Fin.cast (youngEdge_card h).symm (Fin.last mu.val.cells.card):=Fin.ext (by exact mu.property.1.symm)
    rw [hidx,appendStandardTableau_last]
  · rw [if_neg he]
    simp only [mul_zero]

lemma youngFiniteYjm_branch_compression {n : ℕ} (mu : Shape n) (lam : Shape (n+1)) (h : YoungEdge mu.val lam.val) :
    (youngFiniteBranchMatrix mu lam h)ᴴ*youngFiniteYjm lam*youngFiniteBranchMatrix mu lam h=
      (boxContent (youngEdgeCorner h):ℂ) • (1 : Op (Fin (spechtDim mu))) := by
  rw [Matrix.mul_assoc,youngFiniteYjm_branch,Matrix.mul_smul,youngFiniteBranch_isometry]

lemma spechtDim_sum_predecessors {n : ℕ} (lam : Shape (n+1)) :
    (∑ mu : YoungPredecessor n lam.val,spechtDim mu.val)=spechtDim lam := by
  have hh:=congrArg Matrix.trace (youngFiniteBranches_complete lam)
  simp only [Matrix.trace_sum,Matrix.trace_one] at hh
  have he (mu : YoungPredecessor n lam.val) :
      (youngFiniteBranchMatrix mu.val lam mu.property*(youngFiniteBranchMatrix mu.val lam mu.property)ᴴ).trace=
        (spechtDim mu.val : ℂ):=by
    rw [Matrix.trace_mul_comm,youngFiniteBranch_isometry,Matrix.trace_one]
    simp only [Fintype.card_fin]
  simp only [he,Fintype.card_fin] at hh
  exact_mod_cast hh

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungFiniteYjmBranches
-- END Solutions.YoungFiniteYjmBranches


-- BEGIN Solutions.TensorMultiplicity
section p2mFlat_Solutions_TensorMultiplicity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev tensorWordDimension (n d : ℕ) := Fintype.card (Word n d)

def finiteTensorPermutationRep (n d : ℕ) :
    Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin (tensorWordDimension n d)) ℂ :=
  (reindexUnitaryHom (Fintype.equivFin (Word n d))).comp (tensorPermutation_rep n d)

lemma finiteTensorPermutationRep_apply (n d : ℕ) (g : Equiv.Perm (Fin n)) :
    (finiteTensorPermutationRep n d g : Op (Fin (tensorWordDimension n d))) =
      Matrix.reindex (Fintype.equivFin (Word n d)) (Fintype.equivFin (Word n d))
        (QAlgorithms.Schur.tensorPermutation d n g) := rfl

lemma reindex_trace {a b : Type} [Fintype a] [Fintype b] (e : a ≃ b) (A : Op a) :
    (Matrix.reindex e e A).trace = A.trace := by
  change (∑ i : b, A (e.symm i) (e.symm i)) = ∑ i : a, A i i
  exact e.symm.sum_comp (fun i => A i i)

lemma finiteTensor_trace (n d : ℕ) (g : Equiv.Perm (Fin n)) :
    (finiteTensorPermutationRep n d g : Op (Fin (tensorWordDimension n d))).trace =
      (QAlgorithms.Schur.tensorPermutation d n g).trace := by
  rw [finiteTensorPermutationRep_apply,reindex_trace]

lemma tensorMultiplicity_present {n d : ℕ} (hn : 0 < n) (κ : SpechtModel n)
    (lam : Shape n) (hlam : height lam ≤ d) :
    intertwinerMultiplicity (κ.action lam) (finiteTensorPermutationRep n d) = weylDim d lam := by
  have hdim := intertwinerMultiplicity_character (κ.action lam) (finiteTensorPermutationRep n d)
  simp only [Fintype.card_perm,Fintype.card_fin,finiteTensor_trace,SpechtModel_trace] at hdim
  have htr := (KWSpectrum.Estimator.eq_2_4_projections (shapeAt lam hlam)).2.2.2.2.2.2.2 1
  rw [tensorPermutation_one,Matrix.one_mul] at htr
  have he : QAlgorithms.Schur.spechtCharacter (shapeAt lam hlam) 1 =
      QAlgorithms.Schur.spechtCharacter lam 1 := rfl
  rw [he,specht_char_one' κ] at htr
  have htr' : (QAlgorithms.Schur.isotypicProjector (shapeAt lam hlam)).trace =
      (weylDim d lam : ℂ) * (spechtDim lam : ℂ) := by
    simpa only [weylDim,dif_pos hlam] using htr
  have hraw : (QAlgorithms.Schur.isotypicProjector (shapeAt lam hlam)).trace =
      (spechtDim lam : ℂ) * (intertwinerMultiplicity (κ.action lam) (finiteTensorPermutationRep n d) : ℂ) := by
    rw [hdim]
    simp only [QAlgorithms.Schur.isotypicProjector,Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul]
    have hcast : Module.finrank ℂ (QAlgorithms.Schur.spechtSpace (shapeAt lam hlam)) = spechtDim lam := rfl
    rw [hcast]
    simp only [div_eq_mul_inv,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    have hg : QAlgorithms.Schur.spechtCharacter (shapeAt lam hlam) g⁻¹ =
        QAlgorithms.Schur.spechtCharacter lam g⁻¹ := rfl
    rw [hg]
    ring
  have hsp : (spechtDim lam : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (spechtDim_pos_of_model hn κ lam))
  have h := hraw.symm.trans htr'
  rw [mul_comm (weylDim d lam : ℂ)] at h
  exact_mod_cast mul_left_cancel₀ hsp h

lemma shapeOfPartition {n d : ℕ} (lam : QAlgorithms.Schur.Partition d n) :
    ∃ mu : Shape n, mu.val = lam.val := by
  exact ⟨⟨lam.val,lam.property.1,(diagram_colLen_le_card lam.val 0).trans_eq lam.property.1⟩,rfl⟩

lemma finite_projector_intertwiner {n d : ℕ} (hn : 0 < n) (κ : SpechtModel n)
    (lam mu : Shape n) (hmu : height mu ≤ d)
    (T : Matrix (Fin (tensorWordDimension n d)) (Fin (spechtDim lam)) ℂ)
    (hT : ∀ g, T * (κ.action lam g : Op (Fin (spechtDim lam))) =
      (finiteTensorPermutationRep n d g : Op (Fin (tensorWordDimension n d))) * T) :
    Matrix.reindex (Fintype.equivFin (Word n d)) (Fintype.equivFin (Word n d))
      (QAlgorithms.Schur.isotypicProjector (shapeAt mu hmu)) * T = if mu = lam then T else 0 := by
  let e := Fintype.equivFin (Word n d)
  have he : Matrix.reindex e e (QAlgorithms.Schur.isotypicProjector (shapeAt mu hmu)) =
      ((spechtDim mu : ℂ) / (n.factorial : ℂ)) • ∑ g : Equiv.Perm (Fin n),
        QAlgorithms.Schur.spechtCharacter mu g⁻¹ •
          (finiteTensorPermutationRep n d g : Op (Fin (tensorWordDimension n d))) := by
    change reindexStarAlgEquiv e (QAlgorithms.Schur.isotypicProjector (shapeAt mu hmu)) = _
    change reindexStarAlgEquiv e (((spechtDim mu : ℂ) / (n.factorial : ℂ)) •
      ∑ g : Equiv.Perm (Fin n), QAlgorithms.Schur.spechtCharacter mu g⁻¹ •
        QAlgorithms.Schur.tensorPermutation d n g) = _
    simp only [map_smul,map_sum]
    rfl
  rw [he]
  have hh : (((spechtDim mu : ℂ) / (n.factorial : ℂ)) • ∑ g : Equiv.Perm (Fin n),
      QAlgorithms.Schur.spechtCharacter mu g⁻¹ •
        (finiteTensorPermutationRep n d g : Op (Fin (tensorWordDimension n d)))) * T =
      T * (((spechtDim mu : ℂ) / (n.factorial : ℂ)) • ∑ g : Equiv.Perm (Fin n),
        QAlgorithms.Schur.spechtCharacter mu g⁻¹ • (κ.action lam g : Op (Fin (spechtDim lam)))) := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [hT]
  rw [hh,specht_central_character_action hn κ mu lam]
  split_ifs <;> simp

lemma tensorMultiplicity_absent {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (κ : SpechtModel n)
    (lam : Shape n) (hlam : ¬height lam ≤ d) :
    intertwinerMultiplicity (κ.action lam) (finiteTensorPermutationRep n d) = 0 := by
  have hzero : ∀ x : intertwinerVectors (κ.action lam) (finiteTensorPermutationRep n d), x = 0 := by
    intro x
    let T := vectorMatrixEquiv (spechtDim lam) (tensorWordDimension n d) x.val
    have hT := x.property
    haveI : Nonempty (QAlgorithms.Schur.Partition d n) :=
      ⟨⟨oneRowDiagram n,(oneRowShape n).property.1,(oneRow_colLen_le_one n).trans hd⟩⟩
    let mu0 := Classical.choice (inferInstance : Nonempty (QAlgorithms.Schur.Partition d n))
    have hp := (KWSpectrum.Estimator.eq_2_4_projections mu0).2.2.2.2.1
    have he := congrArg (reindexStarAlgEquiv (Fintype.equivFin (Word n d))) hp
    simp only [map_sum,map_one] at he
    have hproj (mu : QAlgorithms.Schur.Partition d n) :
        reindexStarAlgEquiv (Fintype.equivFin (Word n d)) (QAlgorithms.Schur.isotypicProjector mu) * T = 0 := by
      obtain ⟨s,hs⟩ := shapeOfPartition mu
      have hheight : height s ≤ d := by simpa only [height,hs] using mu.property.2
      have hsm : shapeAt s hheight = mu := Subtype.ext hs
      have hne : s ≠ lam := by intro h; subst s; exact hlam hheight
      have h := finite_projector_intertwiner hn κ lam s hheight T hT
      rw [hsm,if_neg hne] at h
      exact h
    have hmul := congrArg (fun P : Op (Fin (tensorWordDimension n d)) => P*T) he
    simp only [Matrix.sum_mul,hproj,Finset.sum_const_zero,Matrix.one_mul] at hmul
    apply Subtype.ext
    apply (vectorMatrixEquiv (spechtDim lam) (tensorWordDimension n d)).injective
    simpa only [Submodule.coe_zero,map_zero] using hmul.symm
  haveI : Subsingleton (intertwinerVectors (κ.action lam) (finiteTensorPermutationRep n d)) :=
    ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  exact Module.finrank_zero_of_subsingleton

lemma tensorMultiplicity_eq_weylDim {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (κ : SpechtModel n)
    (lam : Shape n) :
    intertwinerMultiplicity (κ.action lam) (finiteTensorPermutationRep n d) = weylDim d lam := by
  by_cases h : height lam ≤ d
  · exact tensorMultiplicity_present hn κ lam h
  · rw [tensorMultiplicity_absent hn hd κ lam h]
    simp [weylDim,h]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TensorMultiplicity
-- END Solutions.TensorMultiplicity

-- BEGIN Solutions.SymmetricCosetCoordinates
section p2mFlat_Solutions_SymmetricCosetCoordinates

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def lastCosetAssemble (n : ℕ) (p : Fin (n+1)×Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  lastTransversal p.1*prefixPermutation n p.2

lemma lastCosetAssemble_injective (n : ℕ) : Function.Injective (lastCosetAssemble n) := by
  rintro ⟨i,g⟩ ⟨j,h⟩ he
  have hi : i=j := by
    have hh:=congrArg (fun p : Equiv.Perm (Fin (n+1)) => p (Fin.last n)) he
    simpa only [lastCosetAssemble,Equiv.Perm.mul_apply,prefixPermutation_last,lastTransversal_last] using hh
  subst j
  have hg : g=h := prefixPermutation_injective n (mul_left_cancel he)
  exact Prod.ext rfl hg

lemma lastCoset_card (n : ℕ) :
    Fintype.card (Fin (n+1)×Equiv.Perm (Fin n))=Fintype.card (Equiv.Perm (Fin (n+1))) := by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_perm,Nat.factorial_succ]

def lastCosetEquiv (n : ℕ) : Fin (n+1)×Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (lastCosetAssemble n)
    ((Fintype.bijective_iff_injective_and_card (lastCosetAssemble n)).mpr
      ⟨lastCosetAssemble_injective n,lastCoset_card n⟩)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_SymmetricCosetCoordinates
-- END Solutions.SymmetricCosetCoordinates

-- BEGIN Solutions.TensorPermutationFixedWords
section p2mFlat_Solutions_TensorPermutationFixedWords

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

def IsFixedWord {n d : ℕ} (g : Equiv.Perm (Fin n)) (w : Word n d) : Prop:=∀ j,w (g j)=w j
abbrev FixedWord (n d : ℕ) (g : Equiv.Perm (Fin n)) := {w : Word n d // IsFixedWord g w}

lemma fixedWord_iff_comp_symm {n d : ℕ} (g : Equiv.Perm (Fin n)) (w : Word n d) :
    IsFixedWord g w ↔ w=w ∘ g.symm := by
  constructor
  · intro h
    funext j
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (g.symm j)
  · intro h j
    have hh:=congrFun h (g j)
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hh

lemma tensorPermutation_trace_fixedWords (n d : ℕ) (g : Equiv.Perm (Fin n)) :
    (QAlgorithms.Schur.tensorPermutation d n g).trace=(Fintype.card (FixedWord n d g) : ℂ) := by
  simp only [Fintype.card_subtype,Finset.card_filter, Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  unfold Matrix.trace QAlgorithms.Schur.tensorPermutation
  simp only [Matrix.diag,Matrix.of_apply,fixedWord_iff_comp_symm]

lemma isFixedWord_snoc_swapPrefix {n d : ℕ} (h : Equiv.Perm (Fin n)) (i : Fin n) (w : Word n d) (a : Fin d) :
    IsFixedWord (lastTransversal i.castSucc*prefixPermutation n h) (Fin.snoc w a) ↔ IsFixedWord h w ∧ a=w i := by
  constructor
  · intro hf
    have ha : w i=a:=by
      have hh:=hf (Fin.last n)
      simpa only [Equiv.Perm.mul_apply,prefixPermutation_last,lastTransversal_last,Fin.snoc_castSucc,Fin.snoc_last] using hh
    refine ⟨?_,ha.symm⟩
    intro j
    have hh:=hf j.castSucc
    simp only [Equiv.Perm.mul_apply,prefixPermutation_castSucc,lastTransversal] at hh
    by_cases he : h j=i
    · rw [he,Equiv.swap_apply_left,Fin.snoc_last,Fin.snoc_castSucc,ha.symm] at hh
      rw [he]
      exact hh
    · have hne : (h j).castSucc≠i.castSucc:=by intro hh;exact he (Fin.castSucc_injective n hh)
      have hlast : (h j).castSucc≠Fin.last n:=Fin.castSucc_ne_last (h j)
      rw [Equiv.swap_apply_of_ne_of_ne hne hlast,Fin.snoc_castSucc,Fin.snoc_castSucc] at hh
      exact hh
  · rintro ⟨hw,rfl⟩
    intro j
    refine Fin.lastCases ?_ (fun j=>?_) j
    · simp only [Equiv.Perm.mul_apply,prefixPermutation_last,lastTransversal_last,Fin.snoc_castSucc,Fin.snoc_last]
    · simp only [Equiv.Perm.mul_apply,prefixPermutation_castSucc,lastTransversal]
      by_cases he : h j=i
      · rw [he,Equiv.swap_apply_left,Fin.snoc_last,Fin.snoc_castSucc]
        simpa only [he] using hw j
      · have hne : (h j).castSucc≠i.castSucc:=by intro hh;exact he (Fin.castSucc_injective n hh)
        rw [Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last (h j)),Fin.snoc_castSucc,Fin.snoc_castSucc]
        exact hw j

lemma isFixedWord_snoc_prefix {n d : ℕ} (h : Equiv.Perm (Fin n)) (w : Word n d) (a : Fin d) :
    IsFixedWord (prefixPermutation n h) (Fin.snoc w a) ↔ IsFixedWord h w := by
  constructor
  · intro hf j
    have hh:=hf j.castSucc
    simpa only [prefixPermutation_castSucc,Fin.snoc_castSucc] using hh
  · intro hf j
    refine Fin.lastCases ?_ (fun j=>?_) j
    · simp only [prefixPermutation_last]
    · simpa only [prefixPermutation_castSucc,Fin.snoc_castSucc] using hf j

lemma isFixedWord_inv_iff {n d : ℕ} (g : Equiv.Perm (Fin n)) (w : Word n d) : IsFixedWord g⁻¹ w ↔ IsFixedWord g w := by
  constructor
  · intro h j
    have hh:=h (g j)
    simpa only [Equiv.Perm.inv_def,Equiv.symm_apply_apply] using hh.symm
  · intro h j
    have hh:=h (g⁻¹ j)
    simpa only [Equiv.Perm.inv_def,Equiv.apply_symm_apply] using hh.symm

def fixedWordSwapPrefixEquiv {n d : ℕ} (h : Equiv.Perm (Fin n)) (i : Fin n) :
    FixedWord (n+1) d (lastTransversal i.castSucc*prefixPermutation n h) ≃ FixedWord n d h where
  toFun v:=⟨Fin.init v.val,((isFixedWord_snoc_swapPrefix h i (Fin.init v.val) (v.val (Fin.last n))).mp
    (by simpa only [Fin.snoc_init_self] using v.property)).1⟩
  invFun w:=⟨Fin.snoc w.val (w.val i),(isFixedWord_snoc_swapPrefix h i w.val (w.val i)).mpr ⟨w.property,rfl⟩⟩
  left_inv v:=by
    apply Subtype.ext
    have hh:=((isFixedWord_snoc_swapPrefix h i (Fin.init v.val) (v.val (Fin.last n))).mp
      (by simpa only [Fin.snoc_init_self] using v.property)).2
    change Fin.snoc (Fin.init v.val) ((Fin.init v.val) i)=v.val
    rw [← hh,Fin.snoc_init_self]
  right_inv w:=by
    apply Subtype.ext
    funext j
    simp only [Fin.init,Fin.snoc_castSucc]

def fixedWordPrefixEquiv {n d : ℕ} (h : Equiv.Perm (Fin n)) :
    FixedWord (n+1) d (prefixPermutation n h) ≃ FixedWord n d h × Fin d where
  toFun v:=(⟨Fin.init v.val,(isFixedWord_snoc_prefix h (Fin.init v.val) (v.val (Fin.last n))).mp
    (by simpa only [Fin.snoc_init_self] using v.property)⟩,v.val (Fin.last n))
  invFun w:=⟨Fin.snoc w.1.val w.2,(isFixedWord_snoc_prefix h w.1.val w.2).mpr w.1.property⟩
  left_inv v:=Subtype.ext (Fin.snoc_init_self v.val)
  right_inv w:=by
    apply Prod.ext
    · apply Subtype.ext
      funext j
      simp only [Fin.init,Fin.snoc_castSucc]
    · simp only [Fin.snoc_last]

lemma tensorPermutation_trace_inv (n d : ℕ) (g : Equiv.Perm (Fin n)) :
    (QAlgorithms.Schur.tensorPermutation d n g⁻¹).trace=(QAlgorithms.Schur.tensorPermutation d n g).trace := by
  rw [tensorPermutation_trace_fixedWords,tensorPermutation_trace_fixedWords]
  congr 1
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun w=>isFixedWord_inv_iff g w))

lemma tensorPermutation_trace_lastCoset (n d : ℕ) (h : Equiv.Perm (Fin n)) (i : Fin (n+1)) :
    (QAlgorithms.Schur.tensorPermutation d (n+1) (lastTransversal i*prefixPermutation n h)).trace=
      (if i=Fin.last n then (d : ℂ) else 1)*(QAlgorithms.Schur.tensorPermutation d n h).trace := by
  refine Fin.lastCases ?_ (fun j=>?_) i
  · have ht : lastTransversal (Fin.last n)=(1 : Equiv.Perm (Fin (n+1))):=Equiv.swap_self _
    rw [ht,one_mul,if_pos rfl]
    rw [tensorPermutation_trace_fixedWords,tensorPermutation_trace_fixedWords,Fintype.card_congr (fixedWordPrefixEquiv (d:=d) h),Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    ring
  · rw [if_neg (Fin.castSucc_ne_last _),one_mul,tensorPermutation_trace_fixedWords,tensorPermutation_trace_fixedWords]
    exact_mod_cast Fintype.card_congr (fixedWordSwapPrefixEquiv (d:=d) h j)

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_TensorPermutationFixedWords
-- END Solutions.TensorPermutationFixedWords

-- BEGIN Solutions.YoungTensorCharacterBranch
section p2mFlat_Solutions_YoungTensorCharacterBranch

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped Matrix ComplexConjugate
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma lastTransversal_last_eq_one (n : ℕ) : lastTransversal (Fin.last n)=(1 : Equiv.Perm (Fin (n+1))):=Equiv.swap_self _

lemma youngFinite_weighted_coset_trace {n : ℕ} (d : ℕ) (lam : Shape (n+1)) (h : Equiv.Perm (Fin n)) :
    (∑ i : Fin (n+1),(if i=Fin.last n then (d : ℂ) else 1)*
      (youngFiniteUnitary lam (lastTransversal i*prefixPermutation n h) : Op (Fin (spechtDim lam))).trace)=
      (((d : ℂ) • (1 : Op (Fin (spechtDim lam)))+youngFiniteYjm lam)*
        (youngFiniteUnitary lam (prefixPermutation n h) : Op (Fin (spechtDim lam)))).trace := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_ne_last,if_false,one_mul,if_true,lastTransversal_last_eq_one,one_mul]
  simp only [youngFiniteYjm,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_add,Matrix.trace_smul,
    Matrix.sum_mul,Matrix.trace_sum,smul_eq_mul,map_mul,Submonoid.coe_mul]
  ring

lemma youngFinite_weighted_branch_trace {n : ℕ} (d : ℕ) (lam : Shape (n+1)) (h : Equiv.Perm (Fin n)) :
    (∑ i : Fin (n+1),(if i=Fin.last n then (d : ℂ) else 1)*
      (youngFiniteUnitary lam (lastTransversal i*prefixPermutation n h) : Op (Fin (spechtDim lam))).trace)=
      ∑ mu : YoungPredecessor n lam.val,((d : ℂ)+(boxContent (youngEdgeCorner mu.property):ℂ))*
        (youngFiniteUnitary mu.val h : Op (Fin (spechtDim mu.val))).trace := by
  rw [youngFinite_weighted_coset_trace]
  rw [branch_trace_product (fun mu : YoungPredecessor n lam.val=>youngFiniteBranchMatrix mu.val lam mu.property)
    _ _ (fun mu=>(youngFiniteUnitary mu.val h : Op (Fin (spechtDim mu.val))))
    (youngFiniteBranches_complete lam) (fun mu=>youngFiniteBranch_intertwines mu.val lam mu.property h)]
  apply Finset.sum_congr rfl
  intro mu hmu
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    youngFiniteBranch_isometry,youngFiniteYjm_branch_compression,← add_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.trace_smul]
  rfl

def youngTensorCharacterSum {n : ℕ} (d : ℕ) (lam : Shape n) : ℂ:=
  ∑ g : Equiv.Perm (Fin n),(QAlgorithms.Schur.tensorPermutation d n g).trace*
    (youngFiniteUnitary lam g : Op (Fin (spechtDim lam))).trace

lemma youngTensorCharacterSum_branch {n : ℕ} (d : ℕ) (lam : Shape (n+1)) :
    youngTensorCharacterSum d lam=
      ∑ mu : YoungPredecessor n lam.val,((d : ℂ)+(boxContent (youngEdgeCorner mu.property):ℂ))*
        youngTensorCharacterSum d mu.val := by
  unfold youngTensorCharacterSum
  rw [← (lastCosetEquiv n).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [lastCosetEquiv,Equiv.ofBijective_apply,lastCosetAssemble,tensorPermutation_trace_lastCoset]
  rw [Finset.sum_comm]
  have he (h : Equiv.Perm (Fin n)) :
      (∑ i : Fin (n+1),((if i=Fin.last n then (d : ℂ) else 1)*(QAlgorithms.Schur.tensorPermutation d n h).trace)*
        (youngFiniteUnitary lam (lastTransversal i*prefixPermutation n h) : Op (Fin (spechtDim lam))).trace)=
      (QAlgorithms.Schur.tensorPermutation d n h).trace*
        ∑ mu : YoungPredecessor n lam.val,((d : ℂ)+(boxContent (youngEdgeCorner mu.property):ℂ))*
          (youngFiniteUnitary mu.val h : Op (Fin (spechtDim mu.val))).trace := by
    rw [← youngFinite_weighted_branch_trace]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro mu hmu
  apply Finset.sum_congr rfl
  intro h hh
  ring

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTensorCharacterBranch
-- END Solutions.YoungTensorCharacterBranch

-- BEGIN Solutions.YoungTensorCharacterProduct
section p2mFlat_Solutions_YoungTensorCharacterProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
open QAlgorithms.Papers.Independent.Renew46.P26 GTAlternating.Bases
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngTensorCharacterSum_zero (d : ℕ) (lam : Shape 0) :
    youngTensorCharacterSum d lam=(spechtDim lam : ℂ)*youngContentProduct (d : ℂ) lam.val := by
  rw [youngContentProduct_empty _ _ lam.property.1,mul_one]
  unfold youngTensorCharacterSum
  have he : ∀ g : Equiv.Perm (Fin 0),g=1:=fun g=>Subsingleton.elim _ _
  simp only [he,tensorPermutation_one,map_one,Submonoid.coe_one,Matrix.trace_one,
    Fintype.card_fun,Fintype.card_fin,pow_zero,Nat.cast_one,one_mul,Finset.sum_const,
    Finset.card_univ,Fintype.card_perm,Nat.factorial_zero,one_nsmul]

lemma youngTensorCharacterSum_product (d : ℕ) :
    ∀ n : ℕ,∀ lam : Shape n,youngTensorCharacterSum d lam=(spechtDim lam : ℂ)*youngContentProduct (d : ℂ) lam.val := by
  intro n
  induction n with
  | zero=>exact youngTensorCharacterSum_zero d
  | succ n ih=>
    intro lam
    rw [youngTensorCharacterSum_branch]
    have he (mu : YoungPredecessor n lam.val) :
        ((d : ℂ)+(boxContent (youngEdgeCorner mu.property):ℂ))*youngTensorCharacterSum d mu.val=
          (spechtDim mu.val : ℂ)*youngContentProduct (d : ℂ) lam.val := by
      rw [ih,youngContentProduct_edge (d : ℂ) mu.property]
      ring
    simp only [he]
    rw [← Finset.sum_mul,← Nat.cast_sum,spechtDim_sum_predecessors]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTensorCharacterProduct
-- END Solutions.YoungTensorCharacterProduct

-- BEGIN Solutions.CharacterUnitaryIntertwiner
section p2mFlat_Solutions_CharacterUnitaryIntertwiner

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma intertwinerMultiplicity_self_pos {G : Type} [Group G] {d : ℕ}
    (r : G →* Matrix.unitaryGroup (Fin d) ℂ) (hd : 0 < d) :
    0 < intertwinerMultiplicity r r := by
  let x : intertwinerVectors r r:=⟨(vectorMatrixEquiv d d).symm (1 : Op (Fin d)),by
    intro g
    rw [LinearEquiv.apply_symm_apply,Matrix.one_mul,Matrix.mul_one]⟩
  have hx : x≠0 := by
    intro hh
    have hm:=congrArg (fun z : intertwinerVectors r r=>vectorMatrixEquiv d d z.val) hh
    have hm' : (1 : Op (Fin d))=0:=by simpa only [x,LinearEquiv.apply_symm_apply,Submodule.coe_zero,map_zero] using hm
    have hv:=congrArg (fun M : Op (Fin d)=>M ⟨0,hd⟩ ⟨0,hd⟩) hm'
    simpa only [Matrix.one_apply_eq,Matrix.zero_apply,one_ne_zero] using hv
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x,hx⟩

/-  Equal characters provide a unitary intertwiner between unitary models
when the source is irreducible. -/
lemma exists_unitaryIntertwiner_of_character {G : Type} [Group G] [Fintype G] {d : ℕ}
    (r s : G →* Matrix.unitaryGroup (Fin d) ℂ) (hr : Irreducible r)
    (hchar : ∀ g : G,(s g : Op (Fin d)).trace=(r g : Op (Fin d)).trace) :
    ∃ E : Matrix.unitaryGroup (Fin d) ℂ,∀ g : G,
      (E : Op (Fin d))*(r g : Op (Fin d))*(E : Op (Fin d))ᴴ=(s g : Op (Fin d)) := by
  have hm : intertwinerMultiplicity r s=intertwinerMultiplicity r r := by
    have hs:=intertwinerMultiplicity_character r s
    have hr:=intertwinerMultiplicity_character r r
    simp only [hchar] at hs
    exact_mod_cast hs.trans hr.symm
  have hp : 0 < intertwinerMultiplicity r s:=hm ▸ intertwinerMultiplicity_self_pos r hr.1
  let j : Fin (intertwinerMultiplicity r s):=⟨0,hp⟩
  let M:=intertwinerBasisMatrix r s j
  have hM : Mᴴ*M=1:=by simpa only [M,if_pos rfl,if_true] using intertwinerBasisMatrix_gram r s hr j j
  let E : Matrix.unitaryGroup (Fin d) ℂ:=⟨M,Matrix.mem_unitaryGroup_iff'.mpr hM⟩
  refine ⟨E,?_⟩
  intro g
  change M*(r g : Op (Fin d))*Mᴴ=(s g : Op (Fin d))
  rw [intertwinerBasisMatrix_intertwines,Matrix.mul_assoc,show M*Mᴴ=1 from mul_eq_one_comm.mp hM,Matrix.mul_one]

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_CharacterUnitaryIntertwiner
-- END Solutions.CharacterUnitaryIntertwiner

-- BEGIN Solutions.YoungLabelledSpechtModel
section p2mFlat_Solutions_YoungLabelledSpechtModel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngFiniteUnitary_labelled {n : ℕ} (lam : Shape n) :
    ∃ E : Matrix.unitaryGroup (Fin (spechtDim lam)) ℂ,∀ g,
      (E : Op (Fin (spechtDim lam)))*(youngFiniteUnitary lam g : Op (Fin (spechtDim lam)))*(E : Op (Fin (spechtDim lam)))ᴴ=
        standardSpecht lam g := by
  obtain ⟨E,hE⟩:=exists_unitaryIntertwiner_of_character ((canonicalSpechtModel n).action lam) (youngFiniteUnitary lam)
    (SpechtModel_irreducible (canonicalSpechtModel n) lam) (by
      intro g
      rw [youngFiniteUnitary_trace,SpechtModel_trace])
  refine ⟨star E,?_⟩
  intro g
  simp only [Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]
  rw [←hE g]
  have hunit : (E : Op (Fin (spechtDim lam)))ᴴ*(E : Op (Fin (spechtDim lam)))=1:=
    Matrix.mem_unitaryGroup_iff'.mp E.property
  calc
    _ = ((E : Op (Fin (spechtDim lam)))ᴴ*(E : Op (Fin (spechtDim lam))))*
        ((canonicalSpechtModel n).action lam g : Op (Fin (spechtDim lam)))*
        ((E : Op (Fin (spechtDim lam)))ᴴ*(E : Op (Fin (spechtDim lam)))) := by simp only [Matrix.mul_assoc]
    _ = standardSpecht lam g := by rw [hunit,Matrix.one_mul,Matrix.mul_one];rfl

/-  One correctly labelled Young orthogonal Specht model, shared by all
physical dimensions in the efficient construction. -/
def youngSpechtModel (n : ℕ) : SpechtModel n where
  action:=youngFiniteUnitary
  labelled:=youngFiniteUnitary_labelled

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungLabelledSpechtModel
-- END Solutions.YoungLabelledSpechtModel

-- BEGIN Solutions.YoungTensorCharacterMultiplicity
section p2mFlat_Solutions_YoungTensorCharacterMultiplicity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

lemma youngTensorCharacterSum_eq_factorial_multiplicity {n : ℕ} (d : ℕ) (lam : Shape n) :
    youngTensorCharacterSum d lam=(n.factorial : ℂ)*
      (intertwinerMultiplicity (youngFiniteUnitary lam) (finiteTensorPermutationRep n d) : ℂ) := by
  have hh:=intertwinerMultiplicity_character (youngFiniteUnitary lam) (finiteTensorPermutationRep n d)
  simp only [Fintype.card_perm,Fintype.card_fin,finiteTensor_trace] at hh
  have hs : (∑ g : Equiv.Perm (Fin n),(QAlgorithms.Schur.tensorPermutation d n g).trace*
      (youngFiniteUnitary lam g⁻¹ : Op (Fin (spechtDim lam))).trace)=youngTensorCharacterSum d lam := by
    have he:=Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun g=>(QAlgorithms.Schur.tensorPermutation d n g).trace*
      (youngFiniteUnitary lam g⁻¹ : Op (Fin (spechtDim lam))).trace)
    simp only [Equiv.inv_apply,inv_inv,tensorPermutation_trace_inv] at he
    exact he.symm
  rw [hs] at hh
  rw [hh,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),one_mul]

lemma spechtDim_mul_naturalHookProduct {n : ℕ} (lam : Shape n) : spechtDim lam*naturalHookProduct lam.val=n.factorial := by
  have hh:=spechtDim_hookLengthFormula lam
  rw [hookProduct_eq_natural] at hh
  have hn : (naturalHookProduct lam.val : ℚ)≠0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt (naturalHookProduct_pos lam.val))
  have hm:=(eq_div_iff hn).mp hh
  exact_mod_cast hm

/-  Stanley's hook-content cardinality identity, for nonempty shapes, in
an algebraic form that also allows absent-height blocks. -/
lemma boundedSemistandard_mul_hook_eq_content {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) (lam : Shape n) :
    (Fintype.card (BoundedSemistandard lam.val d) : ℂ)*(naturalHookProduct lam.val : ℂ)=
      youngContentProduct (d : ℂ) lam.val := by
  have hm:=tensorMultiplicity_eq_weylDim hn hd (youngSpechtModel n) lam
  rw [weylDim_eq_card_boundedSemistandard] at hm
  change intertwinerMultiplicity (youngFiniteUnitary lam) (finiteTensorPermutationRep n d)=_ at hm
  have hh:=youngTensorCharacterSum_eq_factorial_multiplicity d lam
  rw [hm,youngTensorCharacterSum_product d n lam] at hh
  have hhook : (spechtDim lam : ℂ)*(naturalHookProduct lam.val : ℂ)=(n.factorial : ℂ):=by exact_mod_cast spechtDim_mul_naturalHookProduct lam
  have hdim : (spechtDim lam : ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt (spechtDim_pos_of_model hn (youngSpechtModel n) lam))
  apply mul_left_cancel₀ hdim
  rw [mul_comm (Fintype.card (BoundedSemistandard lam.val d) : ℂ),← mul_assoc,hhook]
  exact hh.symm

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_YoungTensorCharacterMultiplicity
-- END Solutions.YoungTensorCharacterMultiplicity

-- BEGIN Solutions.FiniteUniformProductBijection
section p2mFlat_Solutions_FiniteUniformProductBijection

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel

/-  A uniform input mapped bijectively to a product has a uniform first
marginal. This is the sampling consequence of hook-content bijections. -/
lemma uniform_first_marginal_of_equiv {C T H : Type} [Fintype C] [Fintype T] [Fintype H]
    [Nonempty C] (e : C ≃ T×H) (f : T → ℂ) :
    (Fintype.card C : ℂ)⁻¹*(∑ c : C,f (e c).1)=
      (Fintype.card T : ℂ)⁻¹*(∑ t : T,f t) := by
  have hnon : Nonempty (T×H):=Nonempty.map e inferInstance
  letI : Nonempty T:=Nonempty.map Prod.fst hnon
  letI : Nonempty H:=Nonempty.map Prod.snd hnon
  have hc : Fintype.card C=Fintype.card T*Fintype.card H:=by
    simpa only [Fintype.card_prod] using Fintype.card_congr e
  have hs : (∑ c : C,f (e c).1)=(Fintype.card H : ℂ)*(∑ t : T,f t) := by
    rw [e.sum_comp (fun p : T×H=>f p.1),Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [Finset.mul_sum]
  rw [hc,hs,Nat.cast_mul]
  have hT : (Fintype.card T : ℂ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH : (Fintype.card H : ℂ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

end RandomDimReduction.Channel
end
end p2mFlat_Solutions_FiniteUniformProductBijection
-- END Solutions.FiniteUniformProductBijection

-- BEGIN Solutions.HookContentBijection
section p2mFlat_Solutions_HookContentBijection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma contentTabloid_card_eq_product (nu : YoungDiagram) (b : ℕ) (hb : 1 ≤ b) (hheight : nu.colLen 0 ≤ b)
    (hn : 0 < nu.cells.card) :
    Fintype.card (ContentTabloid nu b)=Fintype.card (BoundedSemistandard nu b × HookTabloid nu) := by
  let lam : Shape nu.cells.card:=⟨nu,rfl,diagram_colLen_le_card nu 0⟩
  have hc:=boundedSemistandard_mul_hook_eq_content hn hb lam
  change (Fintype.card (BoundedSemistandard nu b) : ℂ)*(naturalHookProduct nu : ℂ)=youngContentProduct (b : ℂ) nu at hc
  have he : (Fintype.card (ContentTabloid nu b) : ℂ)=(Fintype.card (BoundedSemistandard nu b × HookTabloid nu) : ℂ):=by
    rw [contentTabloid_card_cast nu b hheight,Fintype.card_prod,Nat.cast_mul,hookTabloid_card]
    exact hc.symm
  exact_mod_cast he

/-  Algorithm HC is a bijection. The inverse is the actual source HC*
algorithm, and equality of the finite cardinalities follows independently
from the hook-content character identity. -/
def hookContentEquiv {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B)
    (hb : 1 ≤ b) (hheight : nu.colLen 0 ≤ b) (hn : 0 < nu.cells.card) :
    ContentTabloid nu b ≃ BoundedSemistandard nu b × HookTabloid nu :=
  Equiv.ofBijective (forward hB) ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨forward_surjective hB,contentTabloid_card_eq_product nu b hb hheight hn⟩)

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentBijection
-- END Solutions.HookContentBijection

-- BEGIN Solutions.HookContentUniform
section p2mFlat_Solutions_HookContentUniform

set_option autoImplicit false
noncomputable section
namespace RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

lemma contentTabloid_nonempty (nu : YoungDiagram) (b : ℕ) (hb : nu.colLen 0 ≤ b) : Nonempty (ContentTabloid nu b) := by
  refine ⟨fun c=>⟨(b : ℤ),?_,le_rfl⟩⟩
  have hc0 : (c.val.1,0)∈nu:=nu.up_left_mem le_rfl (Nat.zero_le _) c.property
  have hr:=YoungDiagram.mem_iff_lt_colLen.mp hc0
  omega

/-  Independent uniform content entries, passed through the actual forward
HC algorithm and with the hook array discarded, yield a uniform bounded
semistandard tableau. -/
lemma hookContent_uniform {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B)
    (hb : 1 ≤ b) (hheight : nu.colLen 0 ≤ b) (hn : 0 < nu.cells.card)
    (f : BoundedSemistandard nu b → ℂ) :
    (Fintype.card (ContentTabloid nu b) : ℂ)⁻¹*(∑ C : ContentTabloid nu b,f (forward hB C).1)=
      (Fintype.card (BoundedSemistandard nu b) : ℂ)⁻¹*(∑ T : BoundedSemistandard nu b,f T) := by
  letI : Nonempty (ContentTabloid nu b):=contentTabloid_nonempty nu b hheight
  exact uniform_first_marginal_of_equiv (hookContentEquiv hB hb hheight hn) f

end RandomDimReduction.Channel.HookContent
end
end p2mFlat_Solutions_HookContentUniform
-- END Solutions.HookContentUniform

-- BEGIN Solutions.Sol_HookContentUniform
section p2mFlat_Solutions_Sol_HookContentUniform
set_option autoImplicit false
noncomputable section
open RandomDimReduction.Channel RandomDimReduction.Channel.HookContent
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B)
    (hb : 1 ≤ b) (hheight : nu.colLen 0 ≤ b) (hn : 0 < nu.cells.card)
    (f : BoundedSemistandard nu b → ℂ) :
    (Fintype.card (ContentTabloid nu b) : ℂ)⁻¹*(∑ C : ContentTabloid nu b,f (forward hB C).1)=
      (Fintype.card (BoundedSemistandard nu b) : ℂ)⁻¹*(∑ T : BoundedSemistandard nu b,f T) :=
  hookContent_uniform hB hb hheight hn f
end
end p2mFlat_Solutions_Sol_HookContentUniform
-- END Solutions.Sol_HookContentUniform
