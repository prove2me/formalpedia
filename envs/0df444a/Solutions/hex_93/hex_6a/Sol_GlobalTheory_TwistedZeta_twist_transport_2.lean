-- Prove2me | solution 2 for GlobalTheory.TwistedZeta.twist_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:44:11.443755+00:00
-- url     : https://prove2.me/submissions/e2677a62-cebb-43f8-ac16-803b23b6e8f9

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCompactParahoric
import Definitions.hex_fd.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasSumBilateral
import Definitions.hex_a4.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerBlockCoefficientIsSphericalHeckeEigenStatement
import Definitions.hex_b5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiInvariantEigenfunctionEqMulZonalSphericalStatement
import Definitions.hex_c6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistedPlaceDoubleCosetVolumeAndDisjointStatement
import Definitions.hex_92.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralBiInvariantHasSumDoubleCoset
import Definitions.hex_6a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepChainStepMatrixCoefficientTwistedStatement
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupportParahoricBiTransformingDoubleCosets
import Definitions.hex_fc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupportParahoricBiTransformingDoubleCosetsStatement
import Definitions.hex_db.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingSumGLConvergentLValueStatement
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsUnramifiedHeightFunctionLowerBlockStatement
import Definitions.hex_ed.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricHeckeGenericEigenvalueMapMulStatement
import Definitions.hex_fe.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedTwistSphericalFunctionReindexStatement
import Definitions.hex_31.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedDoublingIntegralTwistedPlaceEigenvecto
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_f9.hex_b3.Thm_GlobalTheory_T_unramifiedTwist_sphericalFunction_reindex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.TwistedZeta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.TwistedZeta
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (D : Type) [Fintype D] [DecidableEq D] (N : ℕ) (ε : Fin N ≃ D) (ϖ : kˣ),
    valuation k (ϖ : k) = uniformizer k → ∀ (μ₀ : kˣ →* ℂˣ), IsUnram μ₀ → ∀ (β : Multiset ℂˣ) (f : GL D k → ℂ),
    (∀ κ ∈ KO k D, ∀ m, f (κ * m) = f m ∧ f (m * κ) = f m) →
    (∀ (s : Finset D) R, IsRepsK (torusElt k D ϖ (indic s)) R → ∀ m,
      ∑ g ∈ R, f (m * g) = genVal (resCard k) 0 (Fintype.card D) β s.card * f m) →
    ∀ f₂ : GL (Fin N) k → ℂ, (∀ m, f₂ m = (((μ₀ (GeneralLinearGroup.det m))⁻¹ : ℂˣ) : ℂ) *
      f (GlobalTheory.ChainStepSupp.reGL k ε m)) →
    (∀ κ ∈ KO k (Fin N), ∀ m, f₂ (κ * m) = f₂ m ∧ f₂ (m * κ) = f₂ m) ∧
    ∀ (s : Finset (Fin N)) R, IsRepsK (torusElt k (Fin N) ϖ (indic s)) R → ∀ m,
      ∑ g ∈ R, f₂ (m * g) = (((μ₀ ϖ)⁻¹ : ℂˣ) : ℂ) ^ s.card * genVal (resCard k) 0 N β s.card * f₂ m :=
  GlobalTheory.T.unramifiedTwist_sphericalFunction_reindex
end GlobalTheory.TwistedZeta
