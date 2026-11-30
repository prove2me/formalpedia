-- Prove2me | solution 1 for nCT.main_ergodic_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:29:58.133363+00:00
-- url     : https://prove2.me/submissions/bee601bf-3d6b-4dbd-872e-3d70cfe8a67a

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Definitions.hex_cc.hex_4e.Def_LeanNct_Auto_Tao
public import Definitions.hex_3a.hex_f0.Def_LeanNct_Theorems
public import Theorems.hex_3f.hex_21.Thm_Auto_aux_nCT_main_ergodic_theorem


set_option autoImplicit true
@[expose] public section
open nCT
public section
noncomputable section
open MeasureTheory Set ENNReal Filter
open scoped SchwartzMap Topology
variable {n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace nCT
theorem _root_.solution (hn : 2 ≤ n) {r : ℝ} (hr : 2 ^ (n - 1) < r ∨ (n = 2 ∧ 2 ≤ r))
    [SigmaFinite μ] {T : Fin n → X → X} (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (hT' : ∀ i j x, (T i) (T j x) = (T j) (T i x)) {f : Fin n → X → ℂ}
    (hf : ∀ i, MemLp (f i) (2 * n) μ) :
    ∀ N, MemLp (multipleErgodicAverage f T N) 2 μ ∧
    variationSeminorm (eLpNorm · 2 μ) r (multipleErgodicAverage f T)
      ≤ C_main_ergodic_theorem n r * ∏ i, eLpNorm (f i) (2 * n) μ :=
  Auto.aux_nCT_main_ergodic_theorem hn hr hT hT' hf
end nCT
