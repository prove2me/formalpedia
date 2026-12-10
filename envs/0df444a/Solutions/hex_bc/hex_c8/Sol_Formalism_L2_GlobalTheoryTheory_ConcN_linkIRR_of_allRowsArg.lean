-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.linkIRR_of_allRowsArg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:15:23.963481+00:00
-- url     : https://prove2.me/submissions/17c50633-9fb0-496f-aa44-63e0da7bc552

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_0e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_linkIRR_of_allRows
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution (eps Cs c : ℝ) (he : 0 < eps) (he1 : eps ≤ 1) (hc : 0 < c) (Fm : Formalism.MainNotions.FamP eps)
    (A : ∀ x (i : Fm.Ix x), Formalism.MainNotions.ArithmeticCylinders.AllRows (Fm.D x i))
    (h : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      Formalism.MainNotions.ArithmeticCylinders.LabelCountGoodInjective (A x i) ∧ CountAllRows (A x i) (epsC c (Fm.D x i).R.r (Fm.D x i).R.f) ∧
      WeightAllRows (A x i) ∧ SizesRec (Fm.D x i) x Fm.ez Cs) :
    Formalism.MainNotions.LinkIRR Fm := by
  obtain ⟨x0, hx0⟩ := h
  exact linkIRR_of_allRows eps Cs c he he1 hc Fm ⟨x0, fun x hx i => ⟨A x i, hx0 x hx i⟩⟩
end Formalism.L2.GlobalTheoryTheory.ConcN
