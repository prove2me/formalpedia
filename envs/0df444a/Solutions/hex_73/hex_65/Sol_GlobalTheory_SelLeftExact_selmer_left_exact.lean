-- Prove2me | solution 1 for GlobalTheory.SelLeftExact.selmer_left_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:24:13.064233+00:00
-- url     : https://prove2.me/submissions/bd3d5f38-a48d-4dbe-af00-a20476d4ca03

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Theorems.hex_f7.hex_cf.Thm_GlobalTheory_SelLeftExact_mapH1_injective
import Theorems.hex_f5.hex_93.Thm_GlobalTheory_SelLeftExact_exists_lift
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_SelLeftExact_mem_H1ur_of_h1Loc
import Theorems.hex_8e.hex_d7.Thm_GlobalTheory_SelLeftExact_res_h1Map
import Theorems.hex_9c.hex_9c.Thm_GlobalTheory_SelLeftExact_mem_selAll_bkCond
import Theorems.hex_43.hex_d4.Thm_GlobalTheory_SelLeftExact_contAction_of_tors
import Theorems.hex_1a.hex_2c.Thm_GlobalTheory_SelLeftExact_continuous_Tgl
import Theorems.hex_39.hex_cf.Thm_GlobalTheory_SelLeftExact_inertia_trivial
import Theorems.hex_87.hex_c5.Thm_GlobalTheory_SelLeftExact_map_eq_zero
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelLeftExact
namespace GlobalTheory.SelLeftExact
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X) (i : X.Tw) (s : X.Sig i) (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Algebra (X.O0 i) Λ] (κ : GE N →* Λˣ) (Q : Finset (PlE D.host)), Setup bkP i s κ Q → NoInv i s κ → LocSat bkP i s κ → SelLeft bkP i s κ Q := by
  intro D N X bkP i s Λ _ _ _ κ Q hS hN hL B' B B'' _ _ _ _ _ _ _ _ _ _ _ _ hB hB'' f g hf hfg
  haveI := hS.2.1
  have hinj : Function.Injective (f.compLeft (Fin D.R.r)) := fun x y h => funext fun a => hf (congrFun h a)
  have hex : ∀ m, g.compLeft (Fin D.R.r) m = 0 → ∃ m', f.compLeft (Fin D.R.r) m' = m := fun m hm => by
    choose m' hm' using fun a => (hfg (m a)).1 (congrFun hm a)
    exact ⟨m', funext hm'⟩
  refine ⟨mapH1_injective _ _ _ _ hinj fun m hm => ?_, fun y hy hy0 => ?_⟩
  · obtain ⟨m', hm'⟩ := hex m (funext (map_eq_zero i s κ hN hB'' g m fun σ a => by
      obtain ⟨m', hm'⟩ := hm σ
      rw [hm']
      exact hfg.apply_apply_eq_zero _))
    exact ⟨m', hm'.symm⟩
  · have hT : Tors Λ (B'' ⧸ LinearMap.range g) := fun c => by
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨n, hn⟩ := hB'' b
      exact ⟨n, fun x hx => by rw [← Submodule.Quotient.mk_smul, hn x hx, Submodule.Quotient.mk_zero]⟩
    obtain ⟨x, hx⟩ := exists_lift _ _ _ _ (repOn_map (Tgl i s) κ f) hinj _ (repOn_map (Tgl i s) κ g) hex
      (contAction_of_tors (X.twistBaseCoefficientRing_isAdic i) _ (continuous_Tgl i s) κ hS.2.2.2.1 hB) (fun m hm => by
        have h1 := map_eq_zero i s κ hN hT (LinearMap.range g).mkQ m fun σ a => by
          obtain ⟨m', hm'⟩ := hm σ
          rw [hm', Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨m' a, rfl⟩
        choose m' hm' using fun a => (Submodule.Quotient.mk_eq_zero _).1 (h1 a)
        exact ⟨m', funext fun a => (hm' a).symm⟩) y hy0
    refine ⟨x, ?_, hx⟩
    replace hx : h1Map (Tgl i s) κ f x = y := hx
    subst hx
    obtain ⟨h1, h2⟩ := (mem_selAll_bkCond _ _ _ _ _ _).1 hy
    refine (mem_selAll_bkCond _ _ _ _ _ _).2 ⟨fun v hv => hL v hv B' B hB f hf _ ?_, fun v hv hv' =>
      mem_H1ur_of_h1Loc (Tgl i s) κ (DecV N v) (Ine (F := D.host.E) (N.plOm.1 v)) f hf
        (inertia_trivial bkP i s κ Q hS B v hv hv') _ ?_⟩
    · rw [← res_h1Map]
      exact h1 v hv
    · rw [← res_h1Map]
      exact h2 v hv hv'
end GlobalTheory.SelLeftExact
