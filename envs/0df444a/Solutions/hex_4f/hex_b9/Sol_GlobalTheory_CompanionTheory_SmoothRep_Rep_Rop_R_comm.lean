-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmoothRep.Rep.Rop_R_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:48:14.267491+00:00
-- url     : https://prove2.me/submissions/0aeeff76-4420-43bc-9439-57991f7667ee

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousSetIntegralConstTermOn
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_48.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsTestZero
import Definitions.hex_03.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterEnvelopingCommutesLieStatement
import Definitions.hex_fc.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslationLieConjugateStatement
import Definitions.hex_46.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryExponentialPathExistsStatement
import Definitions.hex_9d.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionContinuousCompactSupportStatement
import Definitions.hex_13.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionDerivativeIsTestStatement
import Definitions.hex_d4.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterCommutesOneParameterFlowStatement
import Definitions.hex_3e.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvolutionRightInvariantOpenCompactStatement
import Definitions.hex_d1.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvolutionMaximalCompactEquivariantStatement
import Definitions.hex_df.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionSplitCentreInvariantStatement
import Definitions.hex_c1.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteIrreducibleFixedVectorsStatement
import Definitions.hex_04.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvolutionSmoothLieDerivativeStatement
import Definitions.hex_99.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTestFunctionFixedSubspaceStatement
import Definitions.hex_58.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteL2SmoothRepresentative
import Theorems.hex_67.hex_d3.Thm_GlobalTheory_CompanionTheory_SmoothRep_Rep_lift_Rop_tst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothRep GlobalTheory.CompanionTheory.SmoothRep.Rep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (μ : Measure (GA E a)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable {μ}
variable {U : Subgroup (GL (Fin a) (Af E))}
namespace GlobalTheory.CompanionTheory.SmoothRep.Rep
theorem _root_.solution (hUo : IsOpen (U : Set (GL (Fin a) (Af E)))) (hUc : IsCompact (U : Set (GL (Fin a) (Af E))))
    {β : Lie E a → ℂ} (hβ : IsTest β) (g : GA E a)
    (hK : ∀ (G : L2 (latticeGL E a) μ) (x : GA E a),
      convR μ (tst U β) (lift (latticeGL E a) (R (latticeGL E a) μ g G)) x =
        convR μ (tst U β) (lift (latticeGL E a) G) (x * g)) (G : L2 (latticeGL E a) μ) :
    Rop (latticeGL E a) μ (tst U β) (R (latticeGL E a) μ g G) =
      R (latticeGL E a) μ g (Rop (latticeGL E a) μ (tst U β) G) := by
  refine l2DiscreteQuotient_ext_iff_lift_ae_eq.2 ?_
  have h := lift_Rop_tst hUo hUc hβ G
  filter_upwards [lift_R g (Rop (latticeGL E a) μ (tst U β) G),
    (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae h,
    lift_Rop_tst hUo hUc hβ (R (latticeGL E a) μ g G)] with x e1 e2 e3
  rw [e1, e2, e3, hK]
end GlobalTheory.CompanionTheory.SmoothRep.Rep
