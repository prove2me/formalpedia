-- Prove2me | solution 1 for GlobalTheory.RatDuality.perfectRight_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:19:50.387564+00:00
-- url     : https://prove2.me/submissions/7f974f77-a487-4bc7-83b0-045cddd56270

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOfLocalCohomologyShape
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatFiniteFree
import Definitions.hex_55.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinIsoDualLatticeOfLocalTateDualityStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLocalDualityOfLocalTateDualityStatement
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvIsoOfLocalTateDualityStatement
import Definitions.hex_57.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLocalDualityOfLocalTateDuality
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_a3.Thm_GlobalTheory_LocDualInt_mk_qlift
import Theorems.hex_e1.hex_1c.Thm_GlobalTheory_LocDualInt_quotRep_mk
import Theorems.hex_47.hex_a5.Thm_GlobalTheory_LocDualInt_toZModRep_apply
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_TateTop_Gen_congr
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
attribute [local simp] GlobalTheory.LocDualInt.mk_qlift
attribute [local simp] GlobalTheory.LocDualInt.quotRep_mk
attribute [local simp] GlobalTheory.LocDualInt.toZModRep_apply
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
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
noncomputable section
open GlobalTheory GlobalTheory.RatDuality
namespace GlobalTheory.RatDuality
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {V V' : Type} [AddCommGroup V] [Module O V] [Module (FractionRing O) V]
    [IsScalarTower O (FractionRing O) V] [AddCommGroup V'] [Module O V']
    [Module (FractionRing O) V'] [IsScalarTower O (FractionRing O) V']
    (b : V →ₗ[O] V' →ₗ[O] FractionRing O) (T : Submodule O V) (hT : IsLatticeIn T)
    (hb : PerfectRight b) : PerfectRight b.flip := by
  classical
  obtain ⟨⟨s, hs⟩, hspan⟩ := hT
  haveI : FiniteDimensional (FractionRing O) V := ⟨⟨s, by
    rw [← Submodule.span_span_of_tower O (FractionRing O) (s : Set V), hs, hspan]⟩⟩
  let e : V' →ₗ[FractionRing O] Module.Dual (FractionRing O) V := (fracBilinear b).flip
  have he : ∀ f x, e f x = b x f := fun _ _ => rfl
  have hsurj : Function.Surjective e := fun ψ => by
    obtain ⟨f, hf, -⟩ := hb ψ
    exact ⟨f, LinearMap.ext fun x => (he f x).trans (hf x)⟩
  have hinj : Function.Injective e := fun f₁ f₂ h => by
    obtain ⟨f, -, hu⟩ := hb (e f₁)
    have h1 := hu f₁ (fun x => (he f₁ x).symm)
    have h2 := hu f₂ (fun x => by rw [← he, ← h])
    exact h1.trans h2.symm
  let E := LinearEquiv.ofBijective e ⟨hinj, hsurj⟩
  intro φ
  let x := (Module.evalEquiv (FractionRing O) V).symm (φ ∘ₗ E.symm.toLinearMap)
  have hx : ∀ ψ : Module.Dual (FractionRing O) V, ψ x = φ (E.symm ψ) := fun ψ => by
    have := LinearMap.congr_fun
      ((Module.evalEquiv (FractionRing O) V).apply_symm_apply (φ ∘ₗ E.symm.toLinearMap)) ψ
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.comp_apply] at this
    exact this
  refine ⟨x, fun f => ?_, fun x' hx' => ?_⟩
  · rw [LinearMap.flip_apply, ← he, hx]
    congr 1
    exact E.symm_apply_apply f
  · rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (FractionRing O)]
    intro ψ
    obtain ⟨f, rfl⟩ := hsurj ψ
    rw [map_sub, he, he, sub_eq_zero]
    have h1 := hx' f
    rw [LinearMap.flip_apply] at h1
    rw [h1, ← he, hx]
    congr 1
    exact (E.symm_apply_apply f).symm
end GlobalTheory.RatDuality
