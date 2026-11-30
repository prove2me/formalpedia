-- Prove2me | solution 1 for GlobalTheory.VolHeckeCompare.isVolMeasG_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:54:51.626376+00:00
-- url     : https://prove2.me/submissions/9b319060-1aff-4d2b-8bee-7a5258456e8f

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
import Theorems.hex_7e.hex_75.Thm_GlobalTheory_VolHeckeCompare_allSome_infFam_iff
import Theorems.hex_86.hex_96.Thm_GlobalTheory_VolHeckeCompare_volBox_eq
import Theorems.hex_1e.hex_53.Thm_GlobalTheory_VolHeckeCompare_isProductForm_change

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
theorem _root_.solution {D : D7} (V : HSp D) (P Q : ℕ) (μ : Measure (GA D V)) :
    P + Q = V.rank ∧ IsVolMeasG D V (fun _ => P) (fun _ => Q) μ ↔ UnitaryVolumePairs.IsVolMeasure V P Q μ := by
  unfold IsVolMeasG UnitaryVolumePairs.IsVolMeasure
  rw [allSome_infFam_iff]
  constructor
  · rintro ⟨hr, hμ, θ, hθ, ⟨A, hA⟩, h⟩
    refine ⟨hμ, θ, hθ, A, ⟨hr, hA⟩, fun B hB => ?_⟩
    rw [volBox_eq]
    exact h A hA B hB
  · rintro ⟨hμ, θ, hθ, A, hA, h⟩
    refine ⟨hA.1, hμ, θ, hθ, ⟨A, hA.2⟩, fun A' hA' B hB => ?_⟩
    have h1 := isProductForm_change θ V hA ⟨hA.1, hA'⟩ h B hB
    rw [volBox_eq] at h1
    exact h1
end GlobalTheory.VolHeckeCompare
