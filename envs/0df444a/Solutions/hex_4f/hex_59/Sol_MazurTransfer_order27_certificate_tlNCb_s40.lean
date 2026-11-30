-- Prove2me | solution 1 for MazurTransfer.order27_certificate_tlNCb_s40
-- status  : ACCEPTED   (prove)
-- author  : @Vas
-- created : 2026-10-06T13:23:47.113215+00:00
-- url     : https://prove2.me/submissions/5b609e4b-7fc3-403d-b1b0-871353b864e0

import Mathlib
import Definitions.hex_f0.hex_09.Def_MazurTransfer_OrderTwentySevenLegs
import Definitions.hex_06.hex_0d.Def_MazurTransfer_OrderTwentySevenTrisectionData
import Definitions.hex_0b.hex_03.Def_MazurTransfer_OrderTwentySevenPolynomialData0
import Definitions.hex_bb.hex_bf.Def_MazurTransfer_OrderTwentySevenPolynomialData1
import Definitions.hex_3d.hex_44.Def_MazurTransfer_OrderTwentySevenPolynomialData2
import Definitions.hex_54.hex_32.Def_MazurTransfer_OrderTwentySevenPolynomialData3
import Definitions.hex_b3.hex_34.Def_MazurTransfer_OrderTwentySevenPolynomialData4
import Definitions.hex_58.hex_c3.Def_MazurTransfer_OrderTwentySevenPolynomialData5

open MazurTorsion.Kubert
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

namespace MazurTorsion.Kubert

lemma tlNCb_s40 {f ξ : ℚ} (hT : (tlT0 f ξ + tlT1 f ξ) + (tlT2 f ξ + tlT3 f ξ) = 0) :
    (tlNSqP3c11 f ξ) * ((tlN0 f ξ + tlN1 f ξ) + (tlN2 f ξ + tlN3 f ξ)) =
      ((((tlNCbP40c0 f + tlNCbP40c1 f ξ) + (tlNCbP40c2 f ξ + tlNCbP40c3 f ξ)) +
        ((tlNCbP40c4 f ξ + tlNCbP40c5 f ξ) + (tlNCbP40c6 f ξ + tlNCbP40c7 f ξ))) +
        (((tlNCbP40c8 f ξ + tlNCbP40c9 f ξ) + (tlNCbP40c10 f ξ + tlNCbP40c11 f ξ)) +
        ((tlNCbP40c12 f ξ + tlNCbP40c13 f ξ) + (tlNCbP40c14 f ξ + tlNCbP40c15 f ξ)))) +
        ((tlNCbP40c16 f ξ + tlNCbP40c17 f ξ) + tlNCbP40c18 f ξ) := by
  linear_combination (norm := skip)
    (tlNCbQ40c0 f ξ) * hT + (tlNCbQ40c1 f ξ) * hT + (tlNCbQ40c2 f ξ) * hT + (tlNCbQ40c3 f ξ) * hT
      + (tlNCbQ40c4 f ξ) * hT + (tlNCbQ40c5 f ξ) * hT + (tlNCbQ40c6 f ξ) * hT
  simp only [tlN0, tlN1, tlN2, tlN3, tlNCbP40c0, tlNCbP40c1, tlNCbP40c10, tlNCbP40c11,
      tlNCbP40c12, tlNCbP40c13, tlNCbP40c14, tlNCbP40c15, tlNCbP40c16, tlNCbP40c17,
      tlNCbP40c18, tlNCbP40c2, tlNCbP40c3, tlNCbP40c4, tlNCbP40c5, tlNCbP40c6,
      tlNCbP40c7, tlNCbP40c8, tlNCbP40c9, tlNCbQ40c0, tlNCbQ40c1, tlNCbQ40c2,
      tlNCbQ40c3, tlNCbQ40c4, tlNCbQ40c5, tlNCbQ40c6, tlNSqP3c11, tlT0, tlT1, tlT2,
      tlT3]
  ring1

end MazurTorsion.Kubert

theorem MazurTransfer.order27_certificate_tlNCb_s40 :
  (∀ {f ξ : ℚ} (hT : (tlT0 f ξ + tlT1 f ξ) + (tlT2 f ξ + tlT3 f ξ) = 0),
(tlNSqP3c11 f ξ) * ((tlN0 f ξ + tlN1 f ξ) + (tlN2 f ξ + tlN3 f ξ)) =
      ((((tlNCbP40c0 f + tlNCbP40c1 f ξ) + (tlNCbP40c2 f ξ + tlNCbP40c3 f ξ)) +
        ((tlNCbP40c4 f ξ + tlNCbP40c5 f ξ) + (tlNCbP40c6 f ξ + tlNCbP40c7 f ξ))) +
        (((tlNCbP40c8 f ξ + tlNCbP40c9 f ξ) + (tlNCbP40c10 f ξ + tlNCbP40c11 f ξ)) +
        ((tlNCbP40c12 f ξ + tlNCbP40c13 f ξ) + (tlNCbP40c14 f ξ + tlNCbP40c15 f ξ)))) +
        ((tlNCbP40c16 f ξ + tlNCbP40c17 f ξ) + tlNCbP40c18 f ξ)) := by
  exact MazurTorsion.Kubert.tlNCb_s40

#print axioms MazurTransfer.order27_certificate_tlNCb_s40


theorem solution :
  (∀ {f ξ : ℚ} (hT : (tlT0 f ξ + tlT1 f ξ) + (tlT2 f ξ + tlT3 f ξ) = 0),
(tlNSqP3c11 f ξ) * ((tlN0 f ξ + tlN1 f ξ) + (tlN2 f ξ + tlN3 f ξ)) =
      ((((tlNCbP40c0 f + tlNCbP40c1 f ξ) + (tlNCbP40c2 f ξ + tlNCbP40c3 f ξ)) +
        ((tlNCbP40c4 f ξ + tlNCbP40c5 f ξ) + (tlNCbP40c6 f ξ + tlNCbP40c7 f ξ))) +
        (((tlNCbP40c8 f ξ + tlNCbP40c9 f ξ) + (tlNCbP40c10 f ξ + tlNCbP40c11 f ξ)) +
        ((tlNCbP40c12 f ξ + tlNCbP40c13 f ξ) + (tlNCbP40c14 f ξ + tlNCbP40c15 f ξ)))) +
        ((tlNCbP40c16 f ξ + tlNCbP40c17 f ξ) + tlNCbP40c18 f ξ))  := by
  exact MazurTransfer.order27_certificate_tlNCb_s40

#print axioms solution
