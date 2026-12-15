-- Prove2me | solution 1 for MayersUSQC.pf_fictive_sum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-15T14:57:03.721762+00:00
-- url     : https://prove2.me/submissions/7393105e-42a9-42cf-969a-700982c67963

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling

set_option maxHeartbeats 2000000

open scoped ComplexOrder

/- L1 skeleton: pf_fictive_sum_nonneg — 0 ≤ C.
   Route: each summand = (expectation (bb84 x bt) (A.Mh bt h)).re * B(D,e),
   B(D,e) = labellingProb-weighted sum over labellings (nonneg probabilities),
   expectation .re = measurement-effect expectation (nonneg).
   Finset.sum_nonneg on every Finset.sum. -/

open MayersUSQC

-- Helper: every labelling probability factor is nonnegative (pT > 0, 1-pT ≥ 0, 1-pT-pE = 0).
private lemma labelProb_nonneg (pT : ℝ) (hpT : 0 < pT) (hpT1 : pT ≤ 1) (q : Label) :
    0 ≤ labelProb pT (1 - pT) q := by
  cases q
  · simp [labelProb]; exact hpT.le
  · simp [labelProb]; linarith
  · simp [labelProb]

open Classical Matrix in
theorem solution (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) :
    0 ≤ ((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
      ∑ z : Fin N → Bool, ∑ h : Outcome N,
        let D := (detectedSet h).filter (fun i => z i = true)
        let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
        (expectation (bb84 x bt) (A.Mh bt h)).re *
          (if P.nOmin ≤ Fintype.card D then
            ∑ ℓ : D → Label,
              if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                 ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
              then labellingProb P.pT (1-P.pT) ℓ else 0
           else 0)) := by
  have h2 : 0 ≤ ((2 : ℝ) ^ (3*N))⁻¹ := inv_nonneg.mpr (by positivity)
  refine mul_nonneg h2 ?_
  refine Finset.sum_nonneg (fun bt _ => Finset.sum_nonneg (fun x _ =>
    Finset.sum_nonneg (fun z _ => Finset.sum_nonneg (fun h _ => ?_))))
  refine mul_nonneg ?_ ?_
  · -- (expectation (bb84 x bt) (A.Mh bt h)).re ≥ 0 since A.Mh bt h is PSD (POVM)
    have := Matrix.PosSemidef.re_dotProduct_nonneg ((A.Mh_povm bt).1 h) (bb84 x bt)
    simpa [expectation] using this
  · -- the if-term is nonnegative: labellingProb is a product of nonnegative factors
    split
    · refine Finset.sum_nonneg (fun ℓ _ => ?_)
      split
      · show 0 ≤ labellingProb P.pT (1 - P.pT) ℓ
        rw [labellingProb]
        exact Finset.prod_nonneg (fun i _ => labelProb_nonneg P.pT hpT hpT1 (ℓ i))
      · exact le_rfl
    · exact le_rfl
