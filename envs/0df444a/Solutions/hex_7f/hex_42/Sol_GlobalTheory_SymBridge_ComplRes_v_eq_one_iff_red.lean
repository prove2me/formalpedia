-- Prove2me | solution 1 for GlobalTheory.SymBridge.ComplRes.v_eq_one_iff_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:50:25.281884+00:00
-- url     : https://prove2.me/submissions/fad77ff2-2086-4b6a-a51c-8934d0c1a925

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Theorems.hex_f4.hex_26.Thm_GlobalTheory_SymBridge_ComplRes_v_le_one
import Theorems.hex_6e.hex_3b.Thm_GlobalTheory_SymBridge_ComplRes_v_lt_one_iff_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.ComplRes
variable {E k : Type} [Field E] [NumberField E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {ι : E →+* k} {ϖ : kˣ}
namespace GlobalTheory.SymBridge.ComplRes
theorem _root_.solution (h : IsCompl P q ι ϖ) (hu : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) {a : E} (ha : IntAt P a) :
    valuation k (ι a) = 1 ↔ IsUnit (redP P a) := by
  haveI := P.isMaximal
  letI := Ideal.Quotient.field P.asIdeal
  rw [isUnit_iff_ne_zero, Ne, ← v_lt_one_iff_red h hu ha]
  have := v_le_one h ha
  constructor
  · intro e; rw [e]; exact lt_irrefl _
  · intro hn; exact le_antisymm this (not_lt.mp hn)
end GlobalTheory.SymBridge.ComplRes
