-- Prove2me | solution 1 for GlobalTheory.SectionProjectionFormula.list_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:11.450038+00:00
-- url     : https://prove2.me/submissions/653fdd48-430d-4e73-8f4b-144e1d9025de

import Mathlib
import Definitions.hex_5d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SectionProjectionFormula
variable {ι : Type} [Fintype ι] {A : Type} {B : ι → Type} {G : Type}
  [Group G] [Group A] [∀ i, Group (B i)]
namespace GlobalTheory.SectionProjectionFormula
theorem _root_.solution {X : Type} (l : List X) (φ : X → G) (R : G → ℂ)
    (h : ∀ a x, R (φ a * x) = R x) (x : G) : R ((l.map φ).prod * x) = R x := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, mul_assoc, h, ih]
end GlobalTheory.SectionProjectionFormula
