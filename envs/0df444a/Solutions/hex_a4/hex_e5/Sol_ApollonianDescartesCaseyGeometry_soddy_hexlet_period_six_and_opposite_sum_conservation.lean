-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.soddy_hexlet_period_six_and_opposite_sum_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:17:43.456226+00:00
-- url     : https://prove2.me/submissions/9877c3d6-3217-4a98-adc3-2782769c1c76

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution (A B C h1 h2 : Int) :
    let S := A + B + C;
    let h3 := S + h2 - h1;
    let h4 := S + h3 - h2;
    let h5 := S + h4 - h3;
    let h6 := S + h5 - h4;
    let h7 := S + h6 - h5;
    let h8 := S + h7 - h6;
    soddyQ3 A B C h2 h3 = soddyQ3 A B C h1 h2 ∧
    soddyQ3 A B C h3 h4 = soddyQ3 A B C h1 h2 ∧
    soddyQ3 A B C h4 h5 = soddyQ3 A B C h1 h2 ∧
    soddyQ3 A B C h5 h6 = soddyQ3 A B C h1 h2 ∧
    soddyQ3 A B C h6 h1 = soddyQ3 A B C h1 h2 ∧
    h7 = h1 ∧ h8 = h2 ∧
    h1 + h4 = 2 * S ∧ h2 + h5 = 2 * S ∧ h3 + h6 = 2 * S := by
  dsimp only [soddyQ3]
  refine ⟨by grind, by grind, by grind, by grind, by grind,
          by grind, by grind, by grind, by grind, by grind⟩
