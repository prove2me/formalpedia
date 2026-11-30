-- Prove2me | solution 1 for GlobalTheory.QuasiPeriodicExp.quot_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:35:44.825366+00:00
-- url     : https://prove2.me/submissions/790a33bd-c338-4bca-a9cc-b9e3e565ee22

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalForm
import Theorems.hex_a7.hex_6e.Thm_GlobalTheory_QuasiPeriodicExp_continuous_per
import Theorems.hex_64.hex_95.Thm_GlobalTheory_FundDom_fund_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.QuasiPeriodicExp
namespace GlobalTheory.QuasiPeriodicExp
theorem _root_.solution {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ} (hA : (A.map Complex.im).det ≠ 0)
    {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (hf0 : ∀ z, f z ≠ 0)
    (hper : ∀ l ∈ stdLat g, ∃ c : ℂ, ∀ z, f (z + per A l) = c * f z) (w z : Fin g → ℂ) :
    f (z + w) / f z = f w / f 0 := by
  set h : (Fin g → ℂ) → ℂ := fun z => f (z + w) / f z with hh
  have hd : Differentiable ℂ h := by
    have e : h = fun x => f (x + w) * (f x)⁻¹ := by
      funext x; simp [hh, div_eq_mul_inv]
    rw [e]
    exact (hf.comp (differentiable_id.add_const w)).mul (hf.inv hf0)
  have hpe : ∀ l ∈ stdLat g, ∀ z, h (z + per A l) = h z := by
    intro l hl z
    obtain ⟨c, hc⟩ := hper l hl
    have hc0 : c ≠ 0 := by
      intro h0
      have := hc z
      rw [h0, zero_mul] at this
      exact hf0 _ this
    simp only [hh]
    rw [show z + per A l + w = (z + w) + per A l by abel, hc, hc, mul_div_mul_left _ _ hc0]
  have hb : Bornology.IsBounded (Set.range h) := by
    have hK : IsCompact (h '' (per A '' Set.Icc (0 : Fl g) 1)) :=
      (isCompact_Icc.image (continuous_per A)).image hd.continuous
    refine hK.isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, hx, l, hl, rfl⟩ := GlobalTheory.FundDom.fund_dom A hA z
    exact ⟨per A x, ⟨x, hx, rfl⟩, (hpe l hl _).symm⟩
  have := hd.apply_eq_apply_of_bounded hb z 0
  simpa [hh] using this
end GlobalTheory.QuasiPeriodicExp
