-- Prove2me | solution 1 for GlobalTheory.SectionProjectionFormula.list_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:13.462002+00:00
-- url     : https://prove2.me/submissions/f3945de1-7a84-44aa-b128-5409cb7e3655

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
theorem _root_.solution {X M : Type} [Monoid M] [DecidableEq X] (l : List X) (hl : l.Nodup) (j : X) (c : M) :
    (l.map (fun i => if i = j then c else 1)).prod = if j ∈ l then c else 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2]
    by_cases ha : a = j
    · subst ha; simp [hl.1]
    · simp [ha, Ne.symm ha]
end GlobalTheory.SectionProjectionFormula
