-- Prove2me | solution 1 for GlobalTheory.FontaineFullyFaithful.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:04:54.958911+00:00
-- url     : https://prove2.me/submissions/ad33debe-e2c4-42c0-9e39-140d4f685c15

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_74.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorFullyFaithful
import Theorems.hex_5e.hex_eb.Thm_GlobalTheory_FontaineFullyFaithful_map_algHom_smul
import Theorems.hex_a2.hex_ac.Thm_P2M_GlobalTheory_FontaineFullyFaithful_exists_fixed_lift__d37297d641f7
import Theorems.hex_b3.hex_cf.Thm_GlobalTheory_FontaineFullyFaithful_tensor_map_eq
import Theorems.hex_01.hex_50.Thm_GlobalTheory_FontaineFullyFaithful_uniq_of_span
import Theorems.hex_50.hex_cc.Thm_GlobalTheory_FontaineFullyFaithful_exists_latHom
import Theorems.hex_34.hex_e6.Thm_GlobalTheory_FontaineFullyFaithful_isFractionRing_OL
import Theorems.hex_0f.hex_aa.Thm_GlobalTheory_FontaineFullyFaithful_exists_extension_tie
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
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


section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.FontaineFullyFaithful
end GlobalTheory.FontaineFullyFaithful
set_option maxHeartbeats 1000000 in
private theorem GlobalTheory.FontaineFullyFaithful.main_tie {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA R : Type} [CommRing RA] [CommRing R] [Algebra O RA]
    [Algebra O R] {inclR : RA →ₐ[O] R} {φR : R →ₐ[O] R} {gR : G → (R →ₐ[O] R)} {πA : RA}
    (E : EtTie W RA R inclR φR gR πA) (T T' : LocLat G Qp LL O) (f : W.DD T →ₗ[W.EE] W.DD T')
    [IsFractionRing O LL]
    (hφ : ∀ x, f (W.φD T x) = W.φD T' (f x)) (hγ : ∀ g x, f (W.γD T g x) = W.γD T' g (f x))
    (hfix : ∀ y : TW R T', TWmap φR T' y = y → ∃ t' : ↥T'.L.T, y = (1 : R) ⊗ₜ[O] t')
    (hinj' : Function.Injective (fun n : ↥T'.L.T => (1 : R) ⊗ₜ[O] n)) :
    ∃! F : LatHom T.L T'.L, ∀ x, W.map F x = f x := by
  obtain ⟨ft, hft'⟩ := GlobalTheory.FontaineFullyFaithful.exists_extension_tie E T T' f
  have comm : ∀ (σ : R →ₐ[O] R) (A : TW R T →ₗ[O] TW R T)
      (A' : TW R T' →ₗ[O] TW R T'), (∀ (r : R) (y : TW R T), A (r • y) = σ r • A y) →
      (∀ (r : R) (y : TW R T'), A' (r • y) = σ r • A' y) → (∀ x, ft (A (E.jD T x)) = A' (ft (E.jD T x))) →
      ∀ y, ft (A y) = A' (ft y) := by
    intro σ A A' hA hA' hx y
    have hy : y ∈ Submodule.span R (Set.range (E.jD T)) := by rw [E.jD_span T]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨x, rfl⟩ := hy; exact hx x
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | smul r y _ hy => rw [hA, map_smul, hy, map_smul, hA']
  have hφt : ∀ y, ft (TWmap φR T y) = TWmap φR T' (ft y) :=
    comm φR (TWmap φR T) (TWmap φR T')
      (fun r y => GlobalTheory.FontaineFullyFaithful.map_algHom_smul φR LinearMap.id r y)
      (fun r y => GlobalTheory.FontaineFullyFaithful.map_algHom_smul φR LinearMap.id r y)
      (fun x => (congrArg ft (E.jD_φ T x)).symm.trans ((hft' _).trans ((congrArg (E.jD T') (hφ x)).trans
        ((E.jD_φ T' (f x)).trans (congrArg (TWmap φR T') (hft' x).symm)))))
  have hgt : ∀ (g : G) y, ft (TWact (gR g) T g y) =
      TWact (gR g) T' g (ft y) := fun g =>
    comm (gR g) (TWact (gR g) T g)
      (TWact (gR g) T' g)
      (fun r y => GlobalTheory.FontaineFullyFaithful.map_algHom_smul (gR g) (T.actT g) r y)
      (fun r y => GlobalTheory.FontaineFullyFaithful.map_algHom_smul (gR g) (T'.actT g) r y)
      (fun x => by
        have h1 := E.jD_act T g x
        have h2 := E.jD_act T' g (f x)
        exact (congrArg ft h1).symm.trans ((hft' _).trans ((congrArg (E.jD T') (hγ _ x)).trans
          (h2.trans (congrArg (TWact (gR g) T' g) (hft' x).symm)))))
  have hφ1 : ∀ (T₀ : LocLat G Qp LL O) (t₀ : ↥T₀.L.T),
      TWmap φR T₀ ((1 : R) ⊗ₜ[O] t₀) = (1 : R) ⊗ₜ[O] t₀ := by
    intro T₀ t₀
    simp only [TWmap, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply]
  have hg0 : ∀ t : ↥T.L.T, ∃ t' : ↥T'.L.T, ft ((1 : R) ⊗ₜ[O] t) = (1 : R) ⊗ₜ[O] t' := by
    intro t
    have hb : TWmap φR T' (ft ((1 : R) ⊗ₜ[O] t)) = ft ((1 : R) ⊗ₜ[O] t) := by
      rw [← hφt, hφ1]
    exact hfix _ hb
  obtain ⟨F0, hF0⟩ := GlobalTheory.FontaineFullyFaithful.exists_fixed_lift' ft hinj' hg0
  have hact1 : ∀ (T₀ : LocLat G Qp LL O) (g : G) (t₀ : ↥T₀.L.T),
      TWact (gR g) T₀ g ((1 : R) ⊗ₜ[O] t₀) =
        (1 : R) ⊗ₜ[O] (T₀.actT g t₀) := by
    intro T₀ g t₀
    simp only [TWact, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one]
  have heq : ∀ g t, F0 (T.actT g t) = T'.actT g (F0 t) := by
    intro g t
    exact hinj' ((hF0 _).trans ((congrArg ft (hact1 T g t).symm).trans ((hgt g _).trans
      ((congrArg (TWact (gR g) T' g) (hF0 t).symm).trans (hact1 T' g (F0 t))))))
  obtain ⟨Fl, hFl⟩ := GlobalTheory.FontaineFullyFaithful.exists_latHom T T' F0 heq
  have hFlmap : ∀ x, W.map Fl x = f x := by
    intro x
    apply E.jD_inj T'
    refine (E.jD_map Fl x).trans ?_
    refine (GlobalTheory.FontaineFullyFaithful.tensor_map_eq _ F0 ft hF0 (fun t => ?_) _).trans (hft' x)
    exact Subtype.ext (hFl t)
  refine ⟨Fl, hFlmap, ?_⟩
  intro F' hF'
  have hgg := GlobalTheory.FontaineFullyFaithful.uniq_of_span (E.jD T) (E.jD_span T) _ _ hinj' (fun x =>
    (E.jD_map F' x).symm.trans ((congrArg (E.jD T') ((hF' x).trans (hFlmap x).symm)).trans (E.jD_map Fl x)))
  have hv : ∀ t : ↥T.L.T, F'.f (t : T.V) = Fl.f (t : T.V) := fun t => congrArg Subtype.val (hgg t)
  have hff : F'.f = Fl.f := LinearMap.ext_on T.L.span (fun v hv' => hv ⟨v, hv'⟩)
  cases F'; cases Fl
  simp only at hff
  subst hff
  rfl
end

set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
namespace GlobalTheory.FontaineFullyFaithful
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ (T T' : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (f : W.DD T →ₗ[W.EE] W.DD T'), (∀ x, f (W.φD T x) = W.φD T' (f x)) → (∀ g x, f (W.γD T g x) = W.γD T' g (f x)) → ∃! F : LatHom T.L T'.L, ∀ x, W.map F x = f x := by
  intro D HW F l _ K s LL h W T T' f hφ hγ
  haveI := GlobalTheory.FontaineFullyFaithful.isFractionRing_OL l LL
  exact GlobalTheory.FontaineFullyFaithful.main_tie ((F l).E K s LL h).tie T T' f hφ hγ
    (fun y hy => ((GlobalTheory.WittTensorFixed.main l K LL T').2.1 y).1 hy) (GlobalTheory.WittTensorFixed.main l K LL T').2.2
end GlobalTheory.FontaineFullyFaithful
