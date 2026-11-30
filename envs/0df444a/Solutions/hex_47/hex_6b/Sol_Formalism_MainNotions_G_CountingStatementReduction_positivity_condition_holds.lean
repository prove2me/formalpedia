-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.positivity_condition_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:07:12.091632+00:00
-- url     : https://prove2.me/submissions/83993f2d-b705-4740-9588-3d1b5923c9d3

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_b7.hex_82.Thm_Formalism_MainNotions_G_CountingStatementReduction_chOps_eq
import Theorems.hex_30.hex_7c.Thm_P2M_Formalism_MainNotions_G_CountingStatementReduction_chOps__eq_ae23bcd23ab7
import Theorems.hex_4c.hex_6a.Thm_Formalism_MainNotions_G_CountingStatementReduction_subOps_rep
import Theorems.hex_62.hex_5e.Thm_Formalism_MainNotions_G_CountingStatementReduction_chOps_comm3
import Theorems.hex_b9.hex_ce.Thm_Formalism_MainNotions_G_CountingStatementReduction_kap_num
import Theorems.hex_e3.hex_10.Thm_Formalism_MainNotions_G_CountingStatementReduction_r_ge
import Theorems.hex_17.hex_a0.Thm_Formalism_MainNotions_G_CountingStatementReduction_p_prime
import Theorems.hex_80.hex_1b.Thm_Formalism_MainNotions_G_CountingStatementReduction_ptool_sub
import Theorems.hex_dd.hex_77.Thm_Formalism_InvariantFactorPaths_MC_kap_num
import Theorems.hex_5a.hex_00.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_char_zero
import Theorems.hex_1c.hex_0d.Thm_Formalism_MainNotions_flipOneThree_Inst_instance_ring_standard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) (hCYb : 1 ≤ CYb) (hCE1 : 0 ≤ CE1)
    (hCE2 : 0 ≤ CE2) (X : flipOneThree.Inst) : adm1 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X := by
  intro hH LL hLL
  have hr := r_ge C0 CYb Cde Ck CD Cb Cc X hH
  have : CharZero (KK X.O) := dvr_fraction_field_char_zero (p_prime X) X.setting
  refine ⟨fun j _ => ⟨?_, ?_⟩, fun j j' hjj _ => ?_⟩
  · rw [chOps_eq]
    exact ptool_sub D X.p X.L.n' X.O X.setting X.instance_ring_standard _ X.r X.r (by omega) LL _ id Function.injective_id _
      (kap_num C0 CYb Cde Ck CD Cb CE1 CE2 Cc X hCYb hCE1 hCE2 hH LL hLL X.r le_rfl _)
  · rw [chOps'_eq]
    exact ptool_sub D X.p X.L.n' X.O X.setting X.instance_ring_standard _ X.r (X.r - 1) (by omega) LL _ _
      (Fin.castLE_injective _) _
      (kap_num C0 CYb Cde Ck CD Cb CE1 CE2 Cc X hCYb hCE1 hCE2 hH LL hLL (X.r - 1) (Nat.sub_le _ _) _)
  · exact chOps_comm3 D LL
      (fun j => subOps_rep (K := KK X.O) (⟨LL.vec⟩ : Letters (Fin (2 * X.s + 1))) _ id Function.injective_id)
      (fun j => subOps_rep (K := KK X.O) (⟨LL.vec⟩ : Letters (Fin (2 * X.s + 1))) _ _ (Fin.castLE_injective _)) j j' hjj
end Formalism.MainNotions.G.CountingStatementReduction
