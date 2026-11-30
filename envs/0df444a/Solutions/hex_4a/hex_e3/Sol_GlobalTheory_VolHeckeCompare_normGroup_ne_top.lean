-- Prove2me | solution 1 for GlobalTheory.VolHeckeCompare.normGroup_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:46:56.756156+00:00
-- url     : https://prove2.me/submissions/62808da2-28f4-430d-a023-4366d47820e3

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
import Theorems.hex_cc.hex_5a.Thm_GlobalTheory_VolHeckeCompare_exists_form
import Theorems.hex_42.hex_bb.Thm_GlobalTheory_VolHeckeCompare_normGroup_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_44.hex_10.Thm_GlobalTheory_T_exists_idele_ne_algebraMap_mul_norm_of_not_isSquare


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
theorem _root_.solution (D : D7) : UnitaryVolumePairs.normGroup D ≠ ⊤ := by
  obtain ⟨δ, hδ, -, h⟩ := exists_form D
  obtain ⟨a, ha⟩ := GlobalTheory.T.exists_idele_ne_algebraMap_mul_norm_of_not_isSquare D.host.F δ hδ
  intro e
  have hm : a ∈ UnitaryVolumePairs.normGroup D := e ▸ Subgroup.mem_top a
  rw [normGroup_eq] at hm
  obtain ⟨_, ⟨t, rfl⟩, n, hn, rfl⟩ := Subgroup.mem_sup.1 hm
  obtain ⟨x, y, e⟩ := (h n).1 hn
  exact ha t x y (by rw [Units.val_mul, e]; rfl)
end GlobalTheory.VolHeckeCompare
