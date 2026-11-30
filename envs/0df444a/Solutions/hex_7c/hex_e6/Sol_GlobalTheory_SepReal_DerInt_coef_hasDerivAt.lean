-- Prove2me | solution 1 for GlobalTheory.SepReal.DerInt.coef_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:51.191134+00:00
-- url     : https://prove2.me/submissions/e4c3add1-d0d8-4d3e-b92a-923940627286

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport
import Definitions.hex_41.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientDerivativeIntegralBoundsOfLa
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d2.hex_83.Thm_GlobalTheory_SmLinSub_exp_mem
import Theorems.hex_e5.hex_d7.Thm_GlobalTheory_SmLinSub_hasDerivAt_dR
import Theorems.hex_6d.hex_96.Thm_GlobalTheory_SmLinSub_rep_mul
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.DerInt
namespace GlobalTheory.SepReal.DerInt
theorem _root_.solution {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : Mat m → (H →L[ℂ] H)} (hπ : IsURepOn (UJset ε) π) {Y : Mat m} (hY : Y ∈ lieOf (Jm ε)) {u : H}
    (hu : SmV (lieOf (Jm ε)) π u) (w : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪π (NormedSpace.exp (s • Y)) u, w⟫_ℂ) ⟪π (NormedSpace.exp (t • Y)) (dR π Y u), w⟫_ℂ t := by
  have hU' : IsURepOn (Formalism.QuantumDeterminants.UH (Jm ε)) π := hπ
  have h0 := GlobalTheory.SmLinSub.hasDerivAt_dR hu hY
  have h1 : HasDerivAt (fun s : ℝ => π (NormedSpace.exp (t • Y)) (π (NormedSpace.exp (s • Y)) u))
      (π (NormedSpace.exp (t • Y)) (dR π Y u)) 0 :=
    ((π (NormedSpace.exp (t • Y))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0
  have e : ∀ s : ℝ, π (NormedSpace.exp (t • Y)) (π (NormedSpace.exp (s • Y)) u) = π (NormedSpace.exp ((s + t) • Y)) u := by
    intro s
    rw [← GlobalTheory.SmLinSub.rep_mul hU' (GlobalTheory.SmLinSub.exp_mem hY t) (GlobalTheory.SmLinSub.exp_mem hY s),
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl Y).smul_left t).smul_right s), add_smul, add_comm (s • Y)]
  have h2 : HasDerivAt (fun s : ℝ => π (NormedSpace.exp ((s + t) • Y)) u) (π (NormedSpace.exp (t • Y)) (dR π Y u)) 0 := by
    simpa only [e] using h1
  have h3 : HasDerivAt (fun s : ℝ => π (NormedSpace.exp (s • Y)) u) (π (NormedSpace.exp (t • Y)) (dR π Y u)) t := by
    have := HasDerivAt.comp_sub_const (x := t) (a := t) (by rwa [sub_self])
    simpa using this
  have h4 := ((innerSL ℂ w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h3
  have h5 : HasDerivAt (fun s : ℝ => star ⟪w, π (NormedSpace.exp (s • Y)) u⟫_ℂ)
      (star ⟪w, π (NormedSpace.exp (t • Y)) (dR π Y u)⟫_ℂ) t := h4.star
  have e2 : ∀ a : H, star ⟪w, a⟫_ℂ = ⟪a, w⟫_ℂ := fun a => by rw [← starRingEnd_apply, inner_conj_symm]
  simpa only [e2] using h5
end GlobalTheory.SepReal.DerInt
