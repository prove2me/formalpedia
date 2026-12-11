-- Prove2me | solution 1 for SpecialFunctionMonotonicity.chebyshev_single_crossing_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:02:10.077068+00:00
-- url     : https://prove2.me/submissions/31562971-dff2-4e94-af67-da3a7b462918

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (wStar : Int) (pts : List (Int × Int)) :
    ((∀ p ∈ pts, (p.1 ≤ 0 → wStar ≤ p.2) ∧ (0 ≤ p.1 → p.2 ≤ wStar)) →
      sumFW pts ≤ wStar * sumF pts) ∧
    ((∀ p ∈ pts, (p.1 ≤ 0 → p.2 ≤ wStar) ∧ (0 ≤ p.1 → wStar ≤ p.2)) →
      wStar * sumF pts ≤ sumFW pts) := by
  induction pts with
  | nil => simp [sumF, sumFW]
  | cons hd tl ih =>
    simp only [sumF, sumFW]
    constructor
    · intro h
      have hhd := h hd (List.mem_cons_self ..)
      have htl := ih.1 (fun p hp => h p (List.mem_cons_of_mem hd hp))
      have hstep : hd.1 * hd.2 ≤ wStar * hd.1 := by
        by_cases hsign : 0 ≤ hd.1
        · have := hhd.2 hsign
          have hnn : 0 ≤ hd.1 * (wStar - hd.2) := Int.mul_nonneg hsign (by omega)
          have hrew : hd.1 * (wStar - hd.2) = wStar * hd.1 - hd.1 * hd.2 := by grind
          omega
        · have := hhd.1 (by omega)
          have hnn : 0 ≤ (-hd.1) * (hd.2 - wStar) := Int.mul_nonneg (by omega) (by omega)
          have hrew : (-hd.1) * (hd.2 - wStar) = wStar * hd.1 - hd.1 * hd.2 := by grind
          omega
      have hdist : wStar * (hd.1 + sumF tl) = wStar * hd.1 + wStar * sumF tl := by grind
      omega
    · intro h
      have hhd := h hd (List.mem_cons_self ..)
      have htl := ih.2 (fun p hp => h p (List.mem_cons_of_mem hd hp))
      have hstep : wStar * hd.1 ≤ hd.1 * hd.2 := by
        by_cases hsign : 0 ≤ hd.1
        · have := hhd.2 hsign
          have hnn : 0 ≤ hd.1 * (hd.2 - wStar) := Int.mul_nonneg hsign (by omega)
          have hrew : hd.1 * (hd.2 - wStar) = hd.1 * hd.2 - wStar * hd.1 := by grind
          omega
        · have := hhd.1 (by omega)
          have hnn : 0 ≤ (-hd.1) * (wStar - hd.2) := Int.mul_nonneg (by omega) (by omega)
          have hrew : (-hd.1) * (wStar - hd.2) = hd.1 * hd.2 - wStar * hd.1 := by grind
          omega
      have hdist : wStar * (hd.1 + sumF tl) = wStar * hd.1 + wStar * sumF tl := by grind
      omega
