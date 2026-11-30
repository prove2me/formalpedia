-- Prove2me | solution 1 for GlobalTheory.DualPairFormula.perp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:48:04.436203+00:00
-- url     : https://prove2.me/submissions/8d2f74f9-408f-4f6a-a8f0-c3c07617aabe

import Mathlib
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GreenbergWilesTotallyComplex
import Definitions.hex_4b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelAllEquivSel
import Definitions.hex_1c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFieldExistsTraceFormDualBasesPowOne
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDualityFiniteDiscreteModules
import Theorems.hex_36.hex_3d.Thm_GlobalTheory_DualPairFormula_form_val_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_81.hex_7d.Thm_GlobalTheory_ResDual_IsFCoc_continuous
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.ResDual
open GlobalTheory GlobalTheory.DualPairFormula
namespace GlobalTheory.DualPairFormula
theorem _root_.solution {n : ℕ} [NeZero n] {k : Type} [Field k] (ι : ZMod n →+* k)
    {M : Type} [AddCommGroup M] [Module k M] [Module (ZMod n) M] [TopologicalSpace M]
    [DiscreteTopology M] {M' : Type} [AddCommGroup M'] [Module k M'] [TopologicalSpace M']
    [DiscreteTopology M'] {D Γ : Type} [Group D] [TopologicalSpace D] [Group Γ]
    (ρ : Representation k D M) (ρ' : Representation k D M') (P : M →ₗ[k] M' →ₗ[k] k)
    (μ : Γ →* (ZMod n)ˣ) (ρS : Representation (ZMod n) Γ M) (φ : D →* Γ)
    (hρ : ∀ g m, ρ g m = ρS (φ g) m) (hc : ContAction (ρS.comp φ)) (χ : D → k)
    (hχ : ∀ g, χ g = (((μ (φ g) : (ZMod n)ˣ) : ZMod n).val : k))
    (hP : ∀ g x y, P (ρ g x) (ρ' g y) = χ g * P x y)
    (t : k →+ ZMod n) {m : ℕ} (a b : Fin m → k) (hab : ∀ z, z = ∑ j, ((t (a j * z)).val : k) * b j)
    (L : Submodule k (H1 ρ)) (LS : Submodule (ZMod n) (H1 (ρS.comp φ)))
    (hL : ∀ (z : Z1 ρ) (z' : Z1 (ρS.comp φ)), (∀ g, z'.1 g = z.1 g) →
      (Submodule.Quotient.mk z ∈ L ↔ Submodule.Quotient.mk z' ∈ LS))
    (y : Z1 ρ') (y' : Z1 ((twDual μ ρS).comp φ)) (hy : ∀ g x, y'.1 g x = t (P x (y.1 g))) :
    (∀ x ∈ LS, cupH1H1TwistedDual μ ρS φ hc (Submodule.Quotient.mk y') x = 0) ↔
      ∀ x : Z1 ρ, Submodule.Quotient.mk x ∈ L → CupCob χ ρ' P x.1 y.1 := by
  have hι : ∀ c : ZMod n, ι c = (c.val : k) := fun c => by
    conv_lhs => rw [← ZMod.natCast_zmod_val c, map_natCast]
  have ht : ∀ g z, t (χ g * z) = ((μ (φ g) : (ZMod n)ˣ) : ZMod n) * t z := fun g z => by
    rw [hχ, form_val_mul]
  let E := cocycleEquiv ρ (ρS.comp φ) (AddEquiv.refl M) hρ
  have hE : ∀ x g, (E x).1 g = x.1 g := fun _ _ => rfl
  have key : ∀ (x : Z1 ρ) g h, t (P (x.1 (g * h)) (y.1 (g * h))) = t (P (x.1 g) (y.1 g)) +
      t (P (x.1 g) (ρ' g (y.1 h))) + t (P (ρ g (x.1 h)) (y.1 g)) +
      ((μ (φ g) : (ZMod n)ˣ) : ZMod n) * t (P (x.1 h) (y.1 h)) := fun x g h => by
    rw [x.2.2, y.2.2, ← ht, ← hP]
    simp only [map_add, LinearMap.add_apply]
    ring
  have cb : ∀ x : Z1 ρ, Continuous fun g => t (P (x.1 g) (y.1 g)) := fun x =>
    (continuous_of_discreteTopology (f := fun p : M × M' => t (P p.1 p.2))).comp
      (x.2.1.prodMk y.2.1)
  have hcup : ∀ x : Z1 ρ, cupH1H1TwistedDual μ ρS φ hc (Submodule.Quotient.mk y') (Submodule.Quotient.mk (E x)) = 0 ↔
      ∃ c : D → ZMod n, Continuous c ∧ ∀ g h, t (P (x.1 g) (ρ' g (y.1 h))) =
        ((μ (φ g) : (ZMod n)ˣ) : ZMod n) * c h - c (g * h) + c g := fun x => by
    have e0 : cupH1H1TwistedDual μ ρS φ hc (Submodule.Quotient.mk y') (Submodule.Quotient.mk (E x)) = 0 ↔
      ∃ c : D → ZMod n, Continuous c ∧ ∀ g h,
        ((μ (φ g) : (ZMod n)ˣ) : ZMod n) * c h - c (g * h) + c g = t (P (ρ g (x.1 h)) (y.1 g)) := by
      refine (Submodule.Quotient.mk_eq_zero _).trans ((separated_dvr_second_cohomology_mem _ _).trans ?_)
      refine exists_congr fun c => and_congr_right fun _ => ?_
      rw [funext_iff, Prod.forall]
      refine forall_congr' fun g => forall_congr' fun h => ?_
      rw [← hy, hρ]
      exact Iff.rfl
    rw [e0]
    constructor
    · rintro ⟨c, hc1, hc2⟩
      refine ⟨fun g => -c g - t (P (x.1 g) (y.1 g)), hc1.neg.sub (cb x), fun g h => ?_⟩
      linear_combination hc2 g h - key x g h
    · rintro ⟨c, hc1, hc2⟩
      refine ⟨fun g => -c g - t (P (x.1 g) (y.1 g)), hc1.neg.sub (cb x), fun g h => ?_⟩
      linear_combination hc2 g h + key x g h
  constructor
  · intro H x hx
    have H2 := fun j => (hcup (a j • x)).1 (H _ ((hL _ _ (hE _)).1 (by
      rw [Submodule.Quotient.mk_smul]; exact L.smul_mem _ hx)))
    choose c hc1 hc2 using H2
    refine ⟨fun g => ∑ j, ι (c j g) * b j, ?_, fun g h => ?_⟩
    · exact ((IsLocallyConstant.iff_continuous _).2 (continuous_pi hc1)).comp
        (fun w : Fin m → ZMod n => ∑ j, ι (w j) * b j)
    · rw [hab (P (x.1 g) (ρ' g (y.1 h))), Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 := hc2 j g h
      have e2 : P ((a j • x).1 g) (ρ' g (y.1 h)) = a j * P (x.1 g) (ρ' g (y.1 h)) := by
        change P (a j • x.1 g) _ = _
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [e2] at e1
      rw [e1, hχ, ← hι, ← hι, map_add, map_sub, map_mul]
      ring
  · intro H x hx
    induction x using Submodule.Quotient.induction_on with | H x =>
    obtain ⟨x, rfl⟩ := E.surjective x
    obtain ⟨f, hf1, hf2⟩ := H x ((hL _ _ (hE _)).2 hx)
    refine (hcup x).2 ⟨fun g => t (f g), (hf1.comp t).continuous, fun g h => ?_⟩
    rw [hf2, map_add, map_sub, ht]
end GlobalTheory.DualPairFormula
