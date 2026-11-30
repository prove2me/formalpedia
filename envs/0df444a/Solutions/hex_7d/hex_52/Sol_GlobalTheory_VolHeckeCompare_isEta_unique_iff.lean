-- Prove2me | solution 1 for GlobalTheory.VolHeckeCompare.isEta_unique_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:47:09.276844+00:00
-- url     : https://prove2.me/submissions/3d4ec016-bc03-4f50-9881-8e04e2cd93b8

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
import Theorems.hex_78.hex_79.Thm_GlobalTheory_VolHeckeCompare_isEta_iff_normGroup
import Theorems.hex_d6.hex_c8.Thm_GlobalTheory_VolHeckeCompare_exists_isEta_ne_one
import Theorems.hex_3d.hex_24.Thm_GlobalTheory_VolHeckeCompare_exists_isEta
import Theorems.hex_f6.hex_20.Thm_GlobalTheory_VolHeckeCompare_coe_eq_eta_iff
import Theorems.hex_cc.hex_6b.Thm_GlobalTheory_VolHeckeCompare_eq_of_coe_eq_eta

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
theorem _root_.solution (D : D7) (η : (AF D.host.F)ˣ →* Circle) :
    (IsEta D η ∧ ∀ η', IsEta D η' → η' = η) ↔ ∀ a, (η a : ℂ) = UnitaryVolumePairs.eta D a := by
  constructor
  · rintro ⟨h, hu⟩
    refine (coe_eq_eta_iff h).2 (le_antisymm (fun a ha => ?_) ((isEta_iff_normGroup D η).1 h).1)
    by_contra hn
    obtain ⟨η', h', h1⟩ := exists_isEta_ne_one D hn
    exact h1 (hu η' h' ▸ ha)
  · intro e
    obtain ⟨η₀, h₀⟩ := exists_isEta D
    exact ⟨eq_of_coe_eq_eta e h₀ ▸ h₀, fun η' h' => eq_of_coe_eq_eta e h'⟩
end GlobalTheory.VolHeckeCompare
