-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.nuG_leftInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:01:21.500429+00:00
-- url     : https://prove2.me/submissions/e35d5da8-307e-4284-8ec6-797a0fc89354

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_90.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensG
import Theorems.hex_6e.hex_10.Thm_Formalism_MainNotions_S_Gauge_nuG_eq
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Filter Topology Set Function
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
variable {ε : Fin n → Bool}
variable {s : ℝ} {xs : ℕ → Formalism.REAL.UJ ε} {D : ℕ → Set (Formalism.REAL.UJ ε)} {V : Set (Formalism.REAL.UJ ε)}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (hL : LocInv ε s) (hVW : V ⊆ expC ε '' Metric.ball 0 s)
    (hD : ∀ i, MeasurableSet (D i)) (hdisj : Pairwise (Disjoint on D)) (hcov : ⋃ i, D i = univ)
    (hDV : ∀ i, D i ⊆ (fun h => xs i * h) '' V) (g : Formalism.REAL.UJ ε) :
    (nuG ε s xs D).map (fun h => g * h) = nuG ε s xs D := by
  ext A hA
  rw [Measure.map_apply (measurable_const_mul g) hA]
  set B := (fun h => g * h) ⁻¹' A with hBdef
  have hB : MeasurableSet B := hA.preimage (measurable_const_mul g)
  have hmB : ∀ i, MeasurableSet (B ∩ D i) := fun i => hB.inter (hD i)
  have hUB : ⋃ i, B ∩ D i = B := by rw [← inter_iUnion, hcov, inter_univ]
  have hUA : ⋃ i, (fun h => g⁻¹ * h) ⁻¹' (B ∩ D i) = A := by
    rw [← preimage_iUnion, hUB, hBdef, ← preimage_comp]
    ext h; simp
  have hWsub : ∀ i, B ∩ D i ⊆ (fun h => xs i * h) '' (expC ε '' Metric.ball 0 s) := fun i =>
    (inter_subset_right.trans (hDV i)).trans (image_mono hVW)
  have e : ∀ i, nuG ε s xs D ((fun h => g⁻¹ * h) ⁻¹' (B ∩ D i)) = nuG ε s xs D (B ∩ D i) := by
    intro i
    have hm : MeasurableSet ((fun h => g⁻¹ * h) ⁻¹' (B ∩ D i)) := (hmB i).preimage (measurable_const_mul _)
    have hsub : (fun h => g⁻¹ * h) ⁻¹' (B ∩ D i) ⊆ (fun h => (g * xs i) * h) '' (expC ε '' Metric.ball 0 s) := by
      intro h hh
      obtain ⟨w, hw, hwe⟩ := hWsub i hh
      refine ⟨w, hw, ?_⟩
      show g * xs i * w = h
      have hwe' : xs i * w = g⁻¹ * h := hwe
      rw [mul_assoc, hwe']; simp
    rw [nuG_eq hL hVW hD hdisj hcov hDV (g * xs i) hm hsub, nuG_eq hL hVW hD hdisj hcov hDV (xs i) (hmB i) (hWsub i),
      Measure.map_apply (measurable_const_mul _) hm, Measure.map_apply (measurable_const_mul _) (hmB i), ← preimage_comp]
    congr 1
    ext h; simp [mul_assoc]
  calc nuG ε s xs D B = nuG ε s xs D (⋃ i, B ∩ D i) := by rw [hUB]
    _ = ∑' i, nuG ε s xs D (B ∩ D i) :=
        measure_iUnion (fun i j hij => (hdisj hij).mono inter_subset_right inter_subset_right) hmB
    _ = ∑' i, nuG ε s xs D ((fun h => g⁻¹ * h) ⁻¹' (B ∩ D i)) := (tsum_congr e).symm
    _ = nuG ε s xs D (⋃ i, (fun h => g⁻¹ * h) ⁻¹' (B ∩ D i)) :=
        (measure_iUnion (fun i j hij => ((hdisj hij).mono inter_subset_right inter_subset_right).preimage _)
          (fun i => (hmB i).preimage (measurable_const_mul _))).symm
    _ = nuG ε s xs D A := by rw [hUA]
end Formalism.MainNotions.S.Gauge
