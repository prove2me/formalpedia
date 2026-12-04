-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.gvPair_of_orbitDerivCont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:05:44.84353+00:00
-- url     : https://prove2.me/submissions/84c3fd02-4db4-4a9d-ada9-d17990652419

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Theorems.hex_92.hex_9c.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_sv_of_mem
import Theorems.hex_97.hex_24.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_sv_sigma
import Theorems.hex_b0.hex_a9.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_sob_rep
import Theorems.hex_66.hex_46.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_foldr_gvT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f2.hex_f4.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gvT_smooth
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_45.hex_6e.Thm_PI_KFinSmoothW_Gard_umat_closedEmb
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution (hK : OrbitDerivCont) : GvPair := by
  unfold GvPair
  intro D V S M τ Φ hΦ hΦc ℓ hℓ w hw
  have : CompleteSpace (M.H τ) := (M.ds τ).1
  have hsw : SmoothVec (lieAt V τ) (M.rep τ) w := gp_sv_of_mem hw
  obtain ⟨L, hL, g, hg⟩ := gp_sob_rep M τ hℓ
  have hum : Continuous (PI.UpqRep.umat : PI.UpqRep.UJ (M.ε τ) → Matrix (Fin V.rank) (Fin V.rank) ℂ) :=
    (PI.KFinSmoothW.Gard.umat_closedEmb (M.ε τ)).continuous
  have hΦu : Continuous (fun h : PI.UpqRep.UJ (M.ε τ) => Φ (PI.UpqRep.umat h)) := hΦ.continuous.comp hum
  have hΦuc : HasCompactSupport (fun h : PI.UpqRep.UJ (M.ε τ) => Φ (PI.UpqRep.umat h)) :=
    hΦc.comp_isClosedEmbedding (PI.KFinSmoothW.Gard.umat_closedEmb (M.ε τ))
  set T : M.H τ → (Fin L.length → M.H τ) := fun v i => (L.get i).foldr (dRep (M.rep τ)) v with hT
  have hTc : Continuous fun h : PI.UpqRep.UJ (M.ε τ) => T (M.σ τ (PI.UpqRep.umat h) w) :=
    continuous_pi fun i => hK M τ w hsw (L.get i) (hL _ (List.get_mem L i))
  have hint : Integrable (fun h => Φ (PI.UpqRep.umat h) • T (M.σ τ (PI.UpqRep.umat h) w))
      (PI.UpqRep.muG (M.ε τ)) :=
    (hΦu.smul hTc).integrable_of_hasCompactSupport
      (hΦuc.smul_right (f' := fun h => T (M.σ τ (PI.UpqRep.umat h) w)))
  have e1 : T (gvT M τ Φ w) =
      ∫ h, Φ (PI.UpqRep.umat h) • T (M.σ τ (PI.UpqRep.umat h) w) ∂(PI.UpqRep.muG (M.ε τ)) := by
    funext i
    have h1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin L.length => M.H τ) i).integral_comp_comm hint
    rw [hT]
    simp only
    rw [gp_foldr_gvT hK M τ hΦ.continuous hΦc hsw (L.get i) (hL _ (List.get_mem L i))]
    exact h1
  rw [hg _ (gvT_smooth M τ hΦ hΦc w)]
  show g (T (gvT M τ Φ w)) = _
  rw [e1, ← g.integral_comp_comm hint]
  congr 1
  funext h
  rw [map_smul, smul_eq_mul, hg _ (gp_sv_sigma M τ h hsw)]
end Formalism.IndefR.SchurOrthogonalityAlt
