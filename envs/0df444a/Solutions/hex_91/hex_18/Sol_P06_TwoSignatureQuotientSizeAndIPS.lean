-- Prove2me | solution 1 for P06_TwoSignatureQuotientSizeAndIPS
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T19:11:25.534123+00:00
-- url     : https://prove2.me/submissions/a604e314-522e-4df6-8c13-1d4424f630f0

import Definitions.hex_1e.hex_cf.Def_P06_TwoSignatureQuotientSizeModel
import Theorems.hex_7f.hex_eb.Thm_P06_TwoSignatureQuotientCompactIPS

noncomputable section
open scoped Classical
open ExplicitSignatureQuotient

namespace ExplicitSignatureQuotient
theorem formula_length_bound {n : ℕ} (U : Fin n → Bool → Prop)
    (B : Fin n → Bool → Fin n → Bool → Prop) :
    (forbiddenFormula U B).length ≤ 2*n + 4*n*n := by
  have hu := Finset.card_filter_le (Finset.univ : Finset (Fin n × Bool))
    (fun p => U p.1 p.2)
  have hb := Finset.card_filter_le (Finset.univ : Finset (PairIndex n))
    (fun p => B p.1.1 p.1.2 p.2.1 p.2.2)
  calc
    (forbiddenFormula U B).length =
      ((Finset.univ : Finset (Fin n × Bool)).filter (fun p => U p.1 p.2)).card +
      ((Finset.univ : Finset (PairIndex n)).filter (fun p => B p.1.1 p.1.2 p.2.1 p.2.2)).card := by
        simp [forbiddenFormula]
    _ ≤ Fintype.card (Fin n × Bool) + Fintype.card (PairIndex n) := by
      exact Nat.add_le_add (by simpa using hu) (by simpa using hb)
    _ = 2*n + 4*n*n := by
      simp [PairIndex, Fintype.card_prod]
      ring

theorem quotient_formula_length_bound {V I : Type*} [Fintype I]
    (h : List (TwoSignatureReduction.Literal V × TwoSignatureReduction.Literal V))
    (wide : I → List (TwoSignatureReduction.Literal V))
    (code : I → TwoSignatureReduction.Literal V → Bool) :
    (quotientFormula h wide code).length ≤ 2*(Fintype.card I) + 4*(Fintype.card I)*(Fintype.card I) := by
  unfold quotientFormula
  exact formula_length_bound _ _

end ExplicitSignatureQuotient

theorem solution : ExplicitSignatureQuotient.SizeAndIPSStatement := by
  refine ⟨P06_TwoSignatureQuotientCompactIPS, ?_⟩
  intro V I _ h wide code
  exact ExplicitSignatureQuotient.quotient_formula_length_bound h wide code

#print axioms solution
