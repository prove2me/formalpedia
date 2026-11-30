-- Prove2me | solution 1 for LateralTheory.E.GenPf.rel_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:07:50.062053+00:00
-- url     : https://prove2.me/submissions/30ff80a2-2266-48e2-9f84-5be8ba566b62

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
import Theorems.hex_81.hex_9c.Thm_LateralTheory_E_GenPf_Good_uniq
import Theorems.hex_e9.hex_d8.Thm_LateralTheory_E_GenPf_locSieve_mem
import Theorems.hex_af.hex_f8.Thm_LateralTheory_E_MulPf_sep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf
namespace LateralTheory.E.GenPf
theorem _root_.solution (hR : RootPow) {q : ℕ} {j k l : ℤ} (h : j + k = l) {X : Scheme.{0}} (y : Sec (tw q k) X) (x : Sec (tw q j) X) :
    ∃ z : Sec (tw q l) X, Rel y x z := by
  have hS := locSieve_mem hR l y x x
  have hsh := (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose Scheme.etaleTopology (forget _)).obj (tw q l)).2 _ hS
  have hz : ∀ ⦃Y : Scheme.{0}⦄ (f : Y ⟶ X), locSieve l y x x f → ∃ z : Sec (tw q l) Y, Good (Sec.res f y) (Sec.res f x) z :=
    fun Y f hf => hf.imp fun _ hz => hz.choose_spec.1
  choose z hz using hz
  obtain ⟨t, ht, -⟩ := hsh z (fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e => by
    have a1 := (hz f₁ h₁).res g₁
    have a2 := (hz f₂ h₂).res g₂
    rw [← res_comp, ← res_comp] at a1 a2
    rw [e] at a1
    exact a1.uniq hR h a2)
  refine ⟨t, fun Y f s hs => ?_⟩
  refine sep _ (Scheme.etaleTopology.pullback_stable f hS) _ _ (fun Z g hg => ?_)
  have e : Sec.res (F := tw q l) (g ≫ f) t = z (g ≫ f) hg := ht (g ≫ f) hg
  refine (res_comp g f t).symm.trans (e.trans ?_)
  have a1 := hs.res g
  rw [← res_comp, ← res_comp] at a1
  exact (hz _ hg).uniq hR h a1
end LateralTheory.E.GenPf
