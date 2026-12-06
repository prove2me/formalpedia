-- Prove2me | solution 1 for GlobalTheory.Survey.CoverPinCounterexample.split_below
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:25:01.15321+00:00
-- url     : https://prove2.me/submissions/d9098cd5-de0b-4905-bda0-a5e51e475776

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatumHigherLevel
import Definitions.hex_8a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevelStatement
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FullIffBijective
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.CoverPinCounterexample
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) {n : ℕ}
variable {Xo c}
theorem solution (d : DeltaDat Xo c n) (h : d.IsLev) {P : Ideal (𝓞 E)} (hP : P ≠ ⊤) (hI : d.I ≤ P) :
    ∃ a ∈ Algebra.adjoin ℤ {H.w0}, a ∈ P ∧ H.bar a ∉ P := by
  by_contra hne
  push Not at hne
  have h1 : d.l₂.Mb ≤ P := by rw [h.2.2.2.1]; exact Ideal.mul_le_right.trans hI
  have h2 : d.l₂.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) ≤ P := by
    rw [d.l₂.fromK, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨a, ⟨ha, hk⟩, rfl⟩
    exact hne a hk (h1 ha)
  exact hP (top_le_iff.1 (d.l₂.coprime ▸ sup_le h1 h2))
