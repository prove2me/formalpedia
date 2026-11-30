-- Prove2me | solution 1 for GlobalTheory.ThetaSpan.theta_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:20:45.068136+00:00
-- url     : https://prove2.me/submissions/dc6fcb23-f42d-4990-8ce8-82eac11e1ea6

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_06.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExist
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Theorems.hex_3e.hex_9c.Thm_GlobalTheory_ThetaSpan_mem_span_translates
import Theorems.hex_44.hex_5e.Thm_GlobalTheory_ThetaSpan_wd_differentiable
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_NormSum_exists_lattice_of_adelic_point
import Theorems.hex_05.hex_dd.Thm_GlobalTheory_ThetaInter_embV_smul
import Theorems.hex_db.hex_ea.Thm_GlobalTheory_ThetaInter_finite_quot
import Theorems.hex_65.hex_bf.Thm_GlobalTheory_ThetaInter_klat_rat
import Theorems.hex_85.hex_5c.Thm_GlobalTheory_ThetaLine_embV_smul
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_ThetaLine_theta_line
import Theorems.hex_57.hex_2b.Thm_GlobalTheory_ThetaTranslSpan_mem_span_translates
import Theorems.hex_f0.hex_27.Thm_GlobalTheory_TripleIntertwiner_im_int_of_comm
import Theorems.hex_f9.hex_f6.Thm_GlobalTheory_TripleIntertwiner_wLin_heis
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_88.hex_ea.Thm_PI_PrimeLogOverPWork_l5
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaSpan
open GlobalTheory.TripleIntertwiner
namespace GlobalTheory.ThetaSpan
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ (N N' : ℕ), ∀ e0 ∈ Th D (tor0 D cc δ) (stdL D N) (stdL D N'), e0 ≠ 0 → ∀ F ∈ TT D (tor0 D cc δ) N N', ∃ (k : ℕ) (r : Fin k → ℂ) (z : Fin k → Matrix (Fin N') (Fin N) D.host.E), F = ∑ i, r i • Wd D (tor0 D cc δ) (pt D (tor0 D cc δ) δ (z i)) e0 := by
  intro D cc δ hc N N' e0 he he0 F hF
  obtain ⟨hFd, m, hm, hF⟩ := hF
  have hSD : ∀ n, SD D (stdL D n) := fun n => by
    obtain ⟨Lt, h1, h2, -⟩ := exists_lattice_of_adelic_point D n
    rw [← h2]; exact (h1 _).2
  have k : KLat D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') := Or.inr ⟨_, _, hSD N, hSD N', rfl⟩
  have hg := (GlobalTheory.InducedType.induced_type D).1
  obtain ⟨l1, l2, -, l4, l5, -, -⟩ := GlobalTheory.ThetaLine.theta_line D hg cc δ hc N N' _ k
  have hrat := fun x hx => GlobalTheory.ThetaInter.klat_rat hg.1 k (x := x) hx
  change e0 ∈ ThSp D _ (La0 D (tor0 D cc δ) N N') at he
  set A := La0 D (tor0 D cc δ) N N'
  haveI : Finite (A ⧸ (subLa m A).addSubgroupOf A) :=
    GlobalTheory.ThetaInter.finite_quot l5 fun x hx => ⟨m, hm, x, hx, rfl⟩
  letI : Fintype (A ⧸ (subLa m A).addSubgroupOf A) := Fintype.ofFinite _
  have H := wLin_heis D (tor0 D cc δ) (N := N) (N' := N')
  have fix : ∀ x ∈ A, wLin D (tor0 D cc δ) x e0 = e0 := fun x hx => by
    show Wd D _ x e0 = e0
    rw [l2 x hx]
    exact funext (he.2 x hx)
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let P : Submodule ℂ (VC D N N' → ℂ) :=
    { carrier := {G | Differentiable ℂ G}
      add_mem' := fun ha hb => Differentiable.add ha hb
      zero_mem' := differentiable_const _
      smul_mem' := fun a _ h => Differentiable.const_smul h a }
  have key := mem_span_translates (c := fun x y => Complex.exp (cocExp D (tor0 D cc δ) x y)) H
    (fun f => wd_zero D _ f) (A := A) m (DistribSMul.toAddMonoidHom _ (m : ℂ)⁻¹)
    (fun v => by simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hm'])
    (fun v => by simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hm'])
    (fun x hx y hy => by
      have := H.1 x y e0
      rw [fix y hy, fix x hx, fix _ (A.add_mem hx hy)] at this
      exact smul_left_injective ℂ he0 (this.symm.trans (one_smul ℂ e0).symm))
    (fun v hv => l4 v fun y hy => im_int_of_comm D _ y v (hv y hy))
    P (fun x f hf => wd_differentiable D _ x hf) e0
    (fun g hg hfix => l1 g ⟨hg, fun x hx z => by
      have := hfix x hx
      change Wd D _ x g = g at this
      rw [l2 x hx] at this
      exact congrFun this z⟩ e0 he he0)
    F hFd hF
  obtain ⟨n, r, g, hsum⟩ := Submodule.mem_span_set'.1 key
  have : ∀ i, ∃ z, (g i : VC D N N' → ℂ) = Wd D (tor0 D cc δ) (pt D (tor0 D cc δ) δ z) e0 := by
    intro i
    obtain ⟨a, ha, h⟩ := (g i).2
    obtain ⟨B, rfl⟩ := hrat a ha
    refine ⟨((m : D.host.K)⁻¹) • B, h.trans ?_⟩
    unfold pt
    rw [GlobalTheory.ThetaInter.embV_smul hg.1, smul_comm δ]
    simp [wLin]
  choose z hz using this
  exact ⟨n, r, z, by rw [← hsum]; simp only [hz]⟩
end GlobalTheory.ThetaSpan
