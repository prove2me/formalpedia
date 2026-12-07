-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.Hyp.moves_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:11:10.034405+00:00
-- url     : https://prove2.me/submissions/6b2ccfc0-c2ff-41ce-8e56-140fa5d47a6c

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
import Theorems.hex_3d.hex_61.Thm_GlobalTheory_KFormsCmp_disj
import Theorems.hex_bd.hex_7b.Thm_GlobalTheory_KFormsCmp_inLev_iff
import Theorems.hex_45.hex_67.Thm_GlobalTheory_KFormsCmp_Hyp_disj
import Theorems.hex_87.hex_e8.Thm_GlobalTheory_KFormsCmp_sb_cases
import Theorems.hex_c9.hex_12.Thm_GlobalTheory_KFormsCmp_glint_of
import Theorems.hex_11.hex_e5.Thm_GlobalTheory_KFormsCmp_act_iff
import Theorems.hex_9e.hex_c8.Thm_GlobalTheory_KFormsCmp_mov_iff_loc
import Theorems.hex_65.hex_24.Thm_GlobalTheory_KFormsCmp_Hyp_locG
import Theorems.hex_d8.hex_5b.Thm_GlobalTheory_KFormsCmp_Hyp_locQ
import Theorems.hex_6e.hex_ba.Thm_GlobalTheory_KFormsCmp_Hyp_prod_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d4.hex_91.Thm_GlobalTheory_T_integral_gl_reduction_mod_prime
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
  (abelian₂ : HeightOneSpectrum (𝓞 T.X.E) → Submodule (𝓞 T.X.E) (Sp T.X.E (AmbientLatticeAvoidance.rkTop D.R)))
  (dep : HeightOneSpectrum (𝓞 T.X.E) → ℕ)
variable {T abelian₂ dep}
namespace GlobalTheory.KFormsCmp
namespace Hyp
theorem _root_.solution (H : Hyp T) (hS : TopSame T abelian₂ dep) {i : ℕ} {a a' : APt T i} {p p' : T.Lab i}
    (h : Over T i a p) (h' : Over T i a' p') (hb : a.2.1 = none → i = D.R.m) (γ : UF T.X.E (D.R.N i)) (α : ℂ) :
    T.Moves i p p' γ α ↔ ∃ z, AmbientLatticeAvoidance.Mov T.Ch T.sel T.xi T.cst T.L abelian₂ dep γ a a' z ∧ α = T.s.σ₀ z := by
  classical
  have hc : p'.2.2 = (fun v => γ.1 v) '' p.2.2 ↔ a'.2.2 = (fun v => γ.1 v) '' a.2.2 := by
    by_cases hm : i + 1 = D.R.m
    · rw [h.cos hm, h'.cos hm]
    · rw [(h.cos' hm).1, (h.cos' hm).2, (h'.cos' hm).1, (h'.cos' hm).2, Set.image_empty, Set.image_univ,
        γ.1.surjective.range_eq]
      exact iff_of_true rfl rfl
  simp only [mov_iff_loc]
  unfold ChainData.Moves
  rw [hc, h.idx, h'.idx]
  constructor
  · rintro ⟨h1, h2, h3, κ, h4, h5⟩
    obtain ⟨v, hv, rfl⟩ := (inLev_iff T i _ κ α).1 h4
    have hN : p'.2.1.deco.1.N = gmap γ.1 p.2.1.deco.1.N := by rw [h2]; rfl
    have hκ : ∀ P, κ P ∈ GLint T.X.E (D.R.N i) P.1 := fun P => glint_of hN (h5 P)
    choose g hg using fun w : T.Pr.vGs => GlobalTheory.T.integral_gl_reduction_mod_prime _ _ w.1 (κ (inG T w))⁻¹ (inv_mem (hκ (inG T w)))
    have hg' : ∀ w : T.Pr.vGs, ∀ x ∈ stdAt T.X.E (D.R.N i) w.1,
        redV w.1 x = (g w).1.mulVec (redV w.1 (κ (inG T w) x)) := fun w x hx => by
      rw [← hg w _ ((hκ (inG T w) x).2 hx), show (κ (inG T w))⁻¹ (κ (inG T w) x) = x from LinearEquiv.symm_apply_apply _ x]
    let c : GLQ T.X.E (D.R.N i) (QE T.sel (T.xi : Chr T.X.F T.X.E T.X.K)) := fun P => (⟨κ (inQ T P), hκ (inQ T P)⟩)⁻¹
    have hcq : ∀ P, κ (inQ T P) = ((c P)⁻¹).1 := fun P => by simp only [c, inv_inv]
    choose zG hz1 hz2 using fun w => (H.locG hS hb w (g w) (hκ (inG T w)) (hg' w)).2 _ (hv (inG T w))
    choose zQ hz3 hz4 using fun P => (H.locQ hS hb P (c P)).2 (v (inQ T P)) (hcq P ▸ hv (inQ T P))
    exact ⟨_, ⟨h1, h3, g, c, (act_iff h h' γ g c κ h5).2 ⟨h2, hg', hcq⟩, zG, zQ, hz1, hz3, rfl⟩, H.prod_eq hz2 hz4⟩
  · rintro ⟨z, ⟨h1, h3, g, c, h2, zG, zQ, hz1, hz3, rfl⟩, rfl⟩
    let κ : T.SB → T.AutX i := fun P => (γ.1 * p.2.1.fr P)⁻¹ * p'.2.1.fr P
    have h5 : ∀ P, p'.2.1.fr P = γ.1 * p.2.1.fr P * κ P := fun P => by simp only [κ, mul_inv_cancel_left]
    obtain ⟨e, hG, hQ⟩ := (act_iff h h' γ g c κ h5).1 h2
    have hN : p'.2.1.deco.1.N = gmap γ.1 p.2.1.deco.1.N := by rw [e]; rfl
    have hκ : ∀ P, κ P ∈ GLint T.X.E (D.R.N i) P.1 := fun P => glint_of hN (h5 P)
    choose vG hv1 hv2 using fun w => (H.locG hS hb w (g w) (hκ (inG T w)) (hG w)).1 _ (hz1 w)
    choose vQ hv3 hv4 using fun P => (H.locQ hS hb P (c P)).1 _ (hz3 P)
    let v : T.SB → T.X.K := fun P => if hw : P.1 ∈ T.Pr.vGs then vG ⟨P.1, hw⟩
      else vQ ⟨P.1, (Finset.mem_union.mp P.2).resolve_left hw⟩
    have e1 : ∀ w, v (inG T w) = vG w := fun w => dif_pos w.2
    have e2 : ∀ P, v (inQ T P) = vQ P := fun P => dif_neg (H.disj P)
    refine ⟨h1, e, h3, κ, (inLev_iff T i _ κ _).2 ⟨v, fun P => ?_,
      (H.prod_eq (fun w => by rw [e1, hv2]) fun P => by rw [e2, hv4]).symm⟩, h5⟩
    rcases sb_cases P with ⟨w, rfl⟩ | ⟨Q, rfl⟩
    · rw [e1]
      exact hv1 w
    · rw [e2, hQ]
      exact hv3 Q
end Hyp
end GlobalTheory.KFormsCmp
