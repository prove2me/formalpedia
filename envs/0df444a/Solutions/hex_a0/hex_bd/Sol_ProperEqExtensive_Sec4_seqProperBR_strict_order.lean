-- Prove2me | solution 1 for ProperEqExtensive.Sec4.seqProperBR_strict_order
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:40:49.606087+00:00
-- url     : https://prove2.me/submissions/ee17694d-85f6-4afb-92a7-db468063297d

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProperBR_strict_order' (T : TFDP) (u : Fin T.m → ℝ) (ε ε' : ℝ) (hε : ε < 1)
    (hεε' : ε ≤ ε') (x : Fin T.m → ℝ) (hx : T.IsSeqProperBR u ε x) :
    (∀ σ σ', T.ustar u σ < T.ustar u σ' → x σ < x σ') ∧ T.IsSeqProperBR u ε' x := by
  obtain ⟨hX, hpos, hord⟩ := hx
  refine ⟨fun σ σ' hlt => ?_, hX, hpos, fun σ σ' hlt => ?_⟩
  · have h1 := hord σ σ' hlt
    have h2 := hpos σ'
    nlinarith
  · calc x σ ≤ ε * x σ' := hord σ σ' hlt
      _ ≤ ε' * x σ' := mul_le_mul_of_nonneg_right hεε' (hpos σ').le

end ProperEqExtensive.Sec4

open ProperEqExtensive in
theorem solution (T : TFDP) (u : Fin T.m → ℝ) (ε ε' : ℝ) (hε : ε < 1)
    (hεε' : ε ≤ ε') (x : Fin T.m → ℝ) (hx : T.IsSeqProperBR u ε x) :
    (∀ σ σ', T.ustar u σ < T.ustar u σ' → x σ < x σ') ∧ T.IsSeqProperBR u ε' x :=
  ProperEqExtensive.Sec4.seqProperBR_strict_order' T u ε ε' hε hεε' x hx
