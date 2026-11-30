-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.nhds_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:21.878193+00:00
-- url     : https://prove2.me/submissions/a752b69f-d780-4ff2-a184-23b8790a525d

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.BallA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}
namespace PositivityTheory.Rg.Ming.BallA
theorem _root_.solution (x₀ : Matrix (Fin n) (Fin r) k) {U : Set (Matrix (Fin n) (Fin r) k)} (hU : U ∈ nhds x₀) :
    ∃ t : Fin n → Fin r → Set k, (∀ i l, t i l ∈ nhds (x₀ i l)) ∧
      ∀ x : Matrix (Fin n) (Fin r) k, (∀ i l, x i l ∈ t i l) → x ∈ U := by
  have h1 : U ∈ Filter.pi (fun i => nhds (x₀ i)) := (nhds_pi (a := (x₀ : Fin n → Fin r → k))).ge hU
  obtain ⟨I, -, t, ht, hsub⟩ := Filter.mem_pi.mp h1
  have h2 : ∀ i, ∃ s : Fin r → Set k, (∀ l, s l ∈ nhds (x₀ i l)) ∧
      ∀ y : Fin r → k, (∀ l, y l ∈ s l) → y ∈ t i := by
    intro i
    have h3 : t i ∈ Filter.pi (fun l => nhds (x₀ i l)) := (nhds_pi (a := x₀ i)).ge (ht i)
    obtain ⟨J, -, s, hs, hsub'⟩ := Filter.mem_pi.mp h3
    exact ⟨s, hs, fun y hy => hsub' (fun l _ => hy l)⟩
  choose s hs hsub2 using h2
  exact ⟨s, hs, fun x hx => hsub (fun i _ => hsub2 i (x i) (hx i))⟩
end PositivityTheory.Rg.Ming.BallA
