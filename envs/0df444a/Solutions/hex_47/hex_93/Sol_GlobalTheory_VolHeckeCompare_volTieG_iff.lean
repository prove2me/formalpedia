-- Prove2me | solution 1 for GlobalTheory.VolHeckeCompare.volTieG_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:07:42.327864+00:00
-- url     : https://prove2.me/submissions/6133492e-f29c-4b94-aa0a-6d4c8f5cbbc4

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnitaryVolumePairs
import Definitions.hex_42.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroupStatement
import Definitions.hex_26.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariantStatement
import Definitions.hex_e6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHyperbolicCompletionStatement
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FinrankAddTwoMulOfHyperbolicPairsStatement
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebraStatement
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOneStatement
import Definitions.hex_02.hex_51.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIdeleNotMulNormStatement
import Definitions.hex_e1.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsInfEmbUnique
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Theorems.hex_f2.hex_6d.Thm_GlobalTheory_VolHeckeCompare_volumeTie_iff_at
import Theorems.hex_31.hex_2a.Thm_GlobalTheory_VolHeckeCompare_volumeTie_of_volTieG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.VolHeckeCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolHeckeCompare
theorem _root_.solution (D : D7) : VolTieG D ↔
    UnitaryVolumePairs.VolumeTie D ∧ ∀ W : HSp D, W.SigOK → (¬ ∃ s, ∀ τ, W.sig τ = s) → VolTieAt D W := by
  refine ⟨fun h => ⟨volumeTie_of_volTieG D h, fun W hW _ => h W hW⟩, fun ⟨h1, h2⟩ W hW => ?_⟩
  by_cases hs : ∃ s, ∀ τ, W.sig τ = s
  · exact (volumeTie_iff_at D).2 h1 W hW hs
  · exact h2 W hW hs
end GlobalTheory.VolHeckeCompare
