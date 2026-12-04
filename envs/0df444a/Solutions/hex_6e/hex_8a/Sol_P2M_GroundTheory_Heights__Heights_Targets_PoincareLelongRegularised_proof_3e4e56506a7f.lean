-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_PoincareLelongRegularised_proof_3e4e56506a7f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:39:07.29258+00:00
-- url     : https://prove2.me/submissions/9bfe88a5-f44e-459f-a539-d6f54b69968d

import Mathlib
import Definitions.hex_4b.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PoincareLelongRegularised
import Definitions.hex_5e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPtsRegLimit
import Definitions.hex_3d.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPtsAbsIntegrable
import Definitions.hex_e9.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PotFinCons
import Theorems.hex_b2.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Targets_pot_fin_cons_31ce65ad0242
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_ae.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagR_proof_441a1a0d7a6f
import Theorems.hex_aa.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Inter_PtsAbsIntegrable_proof_1497b9b57235
import Theorems.hex_91.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Inter_PtsRegLimit_proof_1628a7ac80ca
import Theorems.hex_5a.hex_24.Thm_P2M_GroundTheory_Heights__Heights_Inter_RPositionAdd_proof_13dc38e435bf
import Theorems.hex_ef.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemiPosTwist_proof_9e1542759b69
import Theorems.hex_71.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Inter_SheetHessPSD_proof_1d484ef0894d
import Theorems.hex_b9.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvLevi_proof_7fb2d2bd56ad
import Theorems.hex_a1.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Inter_log_regLine_h_743c8a7df0e2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
namespace GroundTheory.Heights₂.Heights.Targets
namespace PoincareLelongRegularised
theorem _root_.solution (hInt : PtsIntegrableStatement)
    (hMeas : GroundTheory.Heights₂.Heights.Inter.PtsAbsMeasurable.Statement) : PoincareLelongRegularised.Statement := by
  intro K _ ι _ P n L A B s hP hL hA hB _ hs
  obtain ⟨a, ha, hsa, hsP⟩ := id hs
  have hM : ∀ j, IsSmoothHerm ((Fin.cons B L : Fin (n + 1) → HermLine ι) j) := fun j =>
    Fin.cases (by simpa using hB) (fun i => by simpa using hL i) j
  have hlim := GroundTheory.Heights₂.Heights.Inter.PtsRegLimit.proof hInt
    (GroundTheory.Heights₂.Heights.Inter.PtsAbsIntegrable.proof hInt hMeas) K ι P (n + 1) (Fin.cons B L) A s
    ⟨a, ha, hsa⟩ hP hM hA hsP
  rw [pot_fin_cons] at hlim
  have hg : ∀ ε, (fun z => Real.log ((GroundTheory.Heights₂.Heights.Inter.regLine A s ⟨a, ha, hsa⟩ ε).h z)) =
      regLog A s ε := by
    intro ε
    funext z
    rw [GroundTheory.Heights₂.Heights.Inter.log_regLine_h]
    rfl
  simpa only [hg] using hlim
end PoincareLelongRegularised
end GroundTheory.Heights₂.Heights.Targets
