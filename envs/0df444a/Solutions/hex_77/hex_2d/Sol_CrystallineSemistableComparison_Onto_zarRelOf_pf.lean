-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.zarRelOf_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:13:52.26116+00:00
-- url     : https://prove2.me/submissions/64d41578-ce83-47a4-bc97-0ae0251bd17a

import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_c6.hex_ea.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarRelOf
import Theorems.hex_31.hex_d8.Thm_CrystallineSemistableComparison_Onto_ZariskiRelativeForms_rc_bij
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open ZariskiRelativeForms
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : ZarRelOf := by
  intro hSite hOn hZar K _ W Z q i _ hQ ι V U hV h a n
  refine rc_bij (G q a) hQ h (fun n => hZar K Z q ι V U hV h a n) (fun n => ?_) n
  have hS := hSite K W Z W q i i
  have hOnW : ∀ T, On q i ((smS i rfl).G.obj T) := by
    intro T
    refine (hS.2.2.2.2.2 T).1 ?_
    obtain ⟨w, hw⟩ : ∃ w, w = pt (γ := dividedPowersBot K) (p := 0) (q := i ≫ q) (κ := Ideal.Quotient.mk ⊥) T := ⟨_, rfl⟩
    exact ⟨pullback.lift w w rfl, by rw [pullback.lift_snd, hw]⟩
  let UW : ObjectProperty (Thick (smFun W (i ≫ q))) := fun T => ∃ α, inU (i ≫ q) (i ⁻¹ᵁ U α) T
  have hW : UW ≤ inU (i ≫ q) (i ⁻¹ᵁ V) := fun T hT => by
    obtain ⟨α, hα⟩ := hT
    exact (hS.2.2.2.2.1 V T).2 (h _ ⟨α, (hS.2.2.2.2.1 (U α) T).1 hα⟩)
  have h1 : ∀ T, inU (i ≫ q) (i ⁻¹ᵁ V) T → (inU q V ⊓ On q i) ((smS i rfl).G.obj T) :=
    fun T hT => And.intro ((hS.2.2.2.2.1 V T).1 hT) (hOnW T)
  have h2 : ∀ T, UW T → ((fun T => ∃ α, inU q (U α) T) ⊓ On q i) ((smS i rfl).G.obj T) := by
    intro T hT
    obtain ⟨α, hα⟩ := hT
    exact And.intro ⟨α, (hS.2.2.2.2.1 (U α) T).1 hα⟩ (hOnW T)
  have hm1 := hOn K W Z q i (inU q V) (inU (i ≫ q) (i ⁻¹ᵁ V)) h1 (fun T hT => (hS.2.2.2.2.1 V T).2 hT) a n
  have hm2 := hOn K W Z q i (fun T => ∃ α, inU q (U α) T) UW h2 (fun T hT => by
    obtain ⟨α, hα⟩ := hT
    exact ⟨α, (hS.2.2.2.2.1 (U α) T).2 hα⟩) a n
  have hpre : (⨆ α, i ⁻¹ᵁ U α) = i ⁻¹ᵁ V := by
    rw [← hV, Scheme.Hom.preimage_iSup]
  have hB := hZar K W (i ≫ q) ι (i ⁻¹ᵁ V) (fun α => i ⁻¹ᵁ U α) hpre hW a n
  have hcc : (fun T => ∃ α, inU q (U α) T) ⊓ On q i ≤ inU q V ⊓ On q i :=
    fun T hT => And.intro (h T (And.left hT)) (And.right hT)
  have hcomm : ∀ x, (morV i rfl a h2).pull n ((resU (G q a) hcc).pull n x) =
      (resU (G (i ≫ q) a) hW).pull n ((morV i rfl a h1).pull n x) := by
    intro x
    obtain ⟨z, hz, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj _ n).1 x
    rfl
  have key : (morV i rfl a h2).pull n ∘ (resU (G q a) hcc).pull n =
      (resU (G (i ≫ q) a) hW).pull n ∘ (morV i rfl a h1).pull n := funext hcomm
  exact (Function.Bijective.of_comp_iff' hm2 _).1 (key ▸ hB.comp hm1)
end CrystallineSemistableComparison.Onto
