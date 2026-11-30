-- Prove2me | solution 1 for CrystallineSemistableComparison.D.pt_eqB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:02:13.756077+00:00
-- url     : https://prove2.me/submissions/787b2a96-7f4c-4fa8-a888-bc663da24bc0

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0f.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TensCompl
import Definitions.hex_8e.hex_ed.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PerfectoidProd
import Definitions.hex_4e.hex_72.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_CechTens
import Definitions.hex_05.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SpanMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open CrystallineSemistableComparison CrystallineSemistableComparison.D
namespace CrystallineSemistableComparison.D
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (f g : A) :
    Pt φ (eqB f g) ↔ ∃ e : B, IsIdempotentElem e ∧ e * φ f ∈ Ideal.span {φ g} ∧ (1 - e) * φ g ∈ Ideal.span {φ f} := by
  constructor
  · rintro ⟨y, hy⟩
    have h1 := hy _ (Or.inl rfl)
    have h2 := hy _ (Or.inr (Or.inl rfl))
    have h3 := hy _ (Or.inr (Or.inr rfl))
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_one, sub_eq_zero] at h1 h2 h3
    exact ⟨y 0, h1, Ideal.mem_span_singleton'.2 ⟨_, h2.symm⟩, Ideal.mem_span_singleton'.2 ⟨_, h3.symm⟩⟩
  · rintro ⟨e, h1, h2, h3⟩
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 h2
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 h3
    refine ⟨![e, u, v], ?_⟩
    rintro q (rfl | rfl | rfl) <;>
      simp [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, hu, hv, h1.eq]
end CrystallineSemistableComparison.D
