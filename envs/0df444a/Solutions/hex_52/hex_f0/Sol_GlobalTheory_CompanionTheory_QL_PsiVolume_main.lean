-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QL.PsiVolume.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:24:20.920228+00:00
-- url     : https://prove2.me/submissions/80842620-c48f-49c5-970d-6a28e1189506

import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_22.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BlockMatrixMulBlocks
import Definitions.hex_bc.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicElementBlocks
import Definitions.hex_ce.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldUniformizerNormProperties
import Definitions.hex_07.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldTopologyNormBallsStatement
import Definitions.hex_7a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixAdditiveHaarNormalizedStatement
import Definitions.hex_3d.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasureInvertibleIntegralMatricesStatement
import Definitions.hex_76.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_WeilIntegralUnipotentLeviFormula
import Theorems.hex_c3.hex_df.Thm_GlobalTheory_CompanionTheory_QL_PsiVolume_phi_mul_conj
import Theorems.hex_69.hex_92.Thm_GlobalTheory_CompanionTheory_QL_PsiVolume_det_pEl_one
import Theorems.hex_20.hex_49.Thm_GlobalTheory_CompanionTheory_QL_PsiVolume_measurableSet_psiSet
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk



set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open scoped ComplexConjugate ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QL GlobalTheory.CompanionTheory.QL.PsiVolume
namespace GlobalTheory.CompanionTheory.QL.PsiVolume
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {q : ℕ}, LF O ϖ nrm q → ∀ (δ η : Fˣ →* ℂˣ), Del nrm δ → Nu nrm η → ∀ r d c : ℕ, ∀ (dx : Measure (Matrix (Fin (r + d)) (Fin (r + c)) F)), dx.IsAddLeftInvariant → dx (intMat O (r + d) (r + c)) = 1 → ∀ (B : Matrix (Fin r) (Fin c) F) (m : GL (Fin c) F), MeasurableSet {x : Matrix (Fin (r + d)) (Fin (r + c)) F | bAA x ∈ Jset (GLint O r) ∧ bDA x ∈ IIset O ϖ ∧ bAD x ∈ intMat O r c ∧ bDD x ∈ intMat O d c ∧ bAA x * B + bAD x * (m : Matrix (Fin c) (Fin c) F) ∈ intMat O r c ∧ bDA x * B + bDD x * (m : Matrix (Fin c) (Fin c) F) ∈ intMat O d c} ∧ weilIP dx (omegaS (η * δ) nrm (pEl 1 B m) (phiQ O ϖ δ r d c)) (phiQ O ϖ δ r d c) = (((η * δ) (Matrix.GeneralLinearGroup.det m) : ℂˣ) : ℂ) * ((nrm (m : Matrix (Fin c) (Fin c) F).det ^ (((r + d : ℕ) : ℝ) / 2) : ℝ) : ℂ) * (((dx {x : Matrix (Fin (r + d)) (Fin (r + c)) F | bAA x ∈ Jset (GLint O r) ∧ bDA x ∈ IIset O ϖ ∧ bAD x ∈ intMat O r c ∧ bDD x ∈ intMat O d c ∧ bAA x * B + bAD x * (m : Matrix (Fin c) (Fin c) F) ∈ intMat O r c ∧ bDA x * B + bDD x * (m : Matrix (Fin c) (Fin c) F) ∈ intMat O d c}).toReal : ℝ) : ℂ) := by
  intro F _ _ _ _ _ _ O ϖ nrm q hLF δ η hδ hη r d c dx hdx hdx1 B m
  have hS : MeasurableSet (psiSet O ϖ B m : Set (Matrix (Fin (r + d)) (Fin (r + c)) F)) :=
    measurableSet_psiSet hLF B m
  refine ⟨hS, ?_⟩
  have hint : weilIP dx (omegaS (η * δ) nrm (pEl 1 B m) (phiQ O ϖ δ r d c)) (phiQ O ϖ δ r d c) =
      ∫ x, ((((η * δ) (Matrix.GeneralLinearGroup.det m) : ℂˣ) : ℂ) *
        ((nrm (m : Matrix (Fin c) (Fin c) F).det ^ (((r + d : ℕ) : ℝ) / 2) : ℝ) : ℂ)) *
        (psiSet O ϖ B m : Set (Matrix (Fin (r + d)) (Fin (r + c)) F)).indicator (fun _ => (1 : ℂ)) x ∂dx := by
    unfold weilIP
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hp := phi_mul_conj O ϖ hδ.unitary B m x
    simp only [omegaS, det_pEl_one, Fintype.card_fin, Matrix.GeneralLinearGroup.val_det_apply]
    rw [mul_assoc _ (phiQ O ϖ δ r d c _), hp]
  rw [hint, integral_const_mul, integral_indicator_const _ hS]
  simp [Measure.real]
end GlobalTheory.CompanionTheory.QL.PsiVolume
