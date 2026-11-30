-- Prove2me | solution 1 for GlobalTheory.AdmFinite.mem_range_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:41:34.391346+00:00
-- url     : https://prove2.me/submissions/b4e8cb2b-e4cb-4e8f-a19b-1737ee81b08a

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_aa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToAmbCoefH1EqCoefAmbToAmb
import Theorems.hex_47.hex_6e.Thm_GlobalTheory_AdmFinite_eq_zero_of_res
import Theorems.hex_7c.hex_48.Thm_GlobalTheory_AdmFinite_indep_cons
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
noncomputable section
open GlobalTheory GlobalTheory.AdmFinite
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open scoped LaurentSeries PowerSeries
open ReciprocityTheory.Def (Z1 B1 H1)
variable {O : Type} [CommRing O]
namespace GlobalTheory.AdmFinite
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] {lam : O} (hl : Irreducible lam)
    {H : Type} [AddCommGroup H] [Module O H] [Module.Free O H] [Module.Finite O H] {F C : Submodule O H}
    (h : IsCompl F C) (A : ∀ (X : Type) [AddCommGroup X] [Module O X], Set (H ⊗[O] X))
    (hmap : ∀ (X X' : Type) [AddCommGroup X] [Module O X] [Finite X] [AddCommGroup X'] [Module O X'] [Finite X']
      (f : X →ₗ[O] X') (c : H ⊗[O] X), (c ∈ A X → f.lTensor H c ∈ A X') ∧
        (Function.Injective f → f.lTensor H c ∈ A X' → c ∈ A X))
    (hsub : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], ∀ c ∈ A X, ∀ c' ∈ A X, c - c' ∈ A X)
    (hF : ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X] (y : F ⊗[O] X), F.subtype.rTensor X y ∈ A X)
    (hk : Finite (O ⧸ Ideal.span {lam}) → ∀ (s : ℕ) (c : Fin s → H ⊗[O] (O ⧸ Ideal.span {lam})),
      (∀ a, c a ∈ A _) → IndepMod lam c → s ≤ Module.finrank O F)
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] (c : H ⊗[O] X) (hc : c ∈ A X) :
    ∃ y : F ⊗[O] X, F.subtype.rTensor X y = c := by
  have hm : Ideal.span {lam} = IsLocalRing.maximalIdeal O := hl.maximalIdeal_eq.symm
  have key := eq_zero_of_res hm (C := C) (fun X _ _ => {y | C.subtype.rTensor X y ∈ A X})
    (fun X X' _ _ _ _ _ _ f y => by
      have e : C.subtype.rTensor X' (f.lTensor C y) = f.lTensor H (C.subtype.rTensor X y) := by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
          LinearMap.lTensor_comp_rTensor]
      simp only [Set.mem_setOf_eq, e]
      exact hmap X X' f _)
    (fun hfin y hy => by
      by_contra hne
      have h1 := hk hfin _ _ (Fin.cases hy fun a => hF _ (Module.finBasis O F a ⊗ₜ[O] 1))
        (indep_cons hm h (Module.finBasis O F) y hne)
      omega)
  have hdec : c - F.subtype.rTensor X ((F.projectionOnto C h).rTensor X c) =
      C.subtype.rTensor X ((C.projectionOnto F h.symm).rTensor X c) := by
    rw [sub_eq_iff_eq_add', ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, ← LinearMap.add_apply, ← LinearMap.rTensor_add]
    have : F.subtype ∘ₗ F.projectionOnto C h + C.subtype ∘ₗ C.projectionOnto F h.symm = LinearMap.id := by
      ext x
      exact Submodule.projection_add_projection_eq_self h x
    rw [this]; simp
  have h0 := key _ X rfl ((C.projectionOnto F h.symm).rTensor X c) (by
    change _ ∈ A X
    rw [← hdec]
    exact hsub X _ hc _ (hF X _))
  rw [h0, map_zero, sub_eq_zero] at hdec
  exact ⟨_, hdec.symm⟩
end GlobalTheory.AdmFinite
