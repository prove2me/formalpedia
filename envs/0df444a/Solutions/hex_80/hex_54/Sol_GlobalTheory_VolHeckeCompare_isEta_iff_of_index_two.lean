-- Prove2me | solution 1 for GlobalTheory.VolHeckeCompare.isEta_iff_of_index_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:58:05.002124+00:00
-- url     : https://prove2.me/submissions/cbf4d022-12fa-46e1-abce-c646f6aa9568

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
import Theorems.hex_f6.hex_20.Thm_GlobalTheory_VolHeckeCompare_coe_eq_eta_iff
import Theorems.hex_7d.hex_52.Thm_GlobalTheory_VolHeckeCompare_isEta_unique_iff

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
theorem _root_.solution (D : D7) (h2 : (UnitaryVolumePairs.normGroup D).index = 2) (η : (AF D.host.F)ˣ →* Circle) :
    IsEta D η ↔ ∀ a, (η a : ℂ) = UnitaryVolumePairs.eta D a := by
  refine ⟨fun h => (coe_eq_eta_iff h).2 ?_, fun e => ((isEta_unique_iff D η).2 e).1⟩
  obtain ⟨h1, h3⟩ := (isEta_iff_normGroup D η).1 h
  refine le_antisymm (fun a ha => ?_) h1
  by_contra hn
  refine h3 (MonoidHom.ext fun b => ?_)
  by_cases hb : b ∈ UnitaryVolumePairs.normGroup D
  · exact h1 hb
  · have hab : a * b ∈ UnitaryVolumePairs.normGroup D := (Subgroup.mul_mem_iff_of_index_two h2).2 (iff_of_false hn hb)
    have h4 : η a * η b = 1 := by rw [← map_mul]; exact h1 hab
    rwa [show η a = 1 from ha, one_mul] at h4
end GlobalTheory.VolHeckeCompare
