-- Prove2me | solution 1 for GlobalTheory.SymBridge.ComplRes.v_div_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:42:49.349711+00:00
-- url     : https://prove2.me/submissions/d6b65621-ad08-43ce-9ea3-2c26d5e18a97

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Theorems.hex_f4.hex_26.Thm_GlobalTheory_SymBridge_ComplRes_v_le_one
import Theorems.hex_97.hex_2a.Thm_GlobalTheory_SymBridge_ComplRes_intAt_of_v
import Theorems.hex_29.hex_a1.Thm_GlobalTheory_SymBridge_ComplRes_v_unif_ne_zero
import Theorems.hex_7e.hex_e0.Thm_GlobalTheory_SymBridge_ComplRes_q_ne_zero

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
theorem _root_.solution (h : IsCompl P q ι ϖ) (hu : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) (a : E) :
    valuation k (ι a) < 1 ↔ IntAt P (a / (q : E)) := by
  have hq := q_ne_zero h
  have hsplit : valuation k (ι a) = valuation k (ι (a / (q : E))) * valuation k (ϖ : k) := by
    rw [h.unif, ← map_mul, ← map_mul, div_mul_cancel₀ a hq]
  have h0 : (0 : ValueGroupWithZero k) < valuation k (ϖ : k) := zero_lt_iff.mpr v_unif_ne_zero
  rw [hu, hsplit]
  constructor
  · intro hle
    apply intAt_of_v h
    have : valuation k (ι (a / (q : E))) * valuation k (ϖ : k) ≤ 1 * valuation k (ϖ : k) := by rwa [one_mul]
    exact le_of_mul_le_mul_right this h0
  · intro hi
    calc _ ≤ 1 * valuation k (ϖ : k) := mul_le_mul' (v_le_one h hi) le_rfl
      _ = _ := one_mul _
end GlobalTheory.SymBridge.ComplRes
