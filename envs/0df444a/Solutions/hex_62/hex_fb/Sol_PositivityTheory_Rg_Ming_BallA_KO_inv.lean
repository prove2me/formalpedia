-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.KO_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:40:10.16829+00:00
-- url     : https://prove2.me/submissions/ab7811c0-661e-4df8-b917-fa9a4cbd2dff

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_f7.hex_06.Thm_PositivityTheory_Rg_Ming_BallA_KO_fwd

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
theorem _root_.solution {c : kˣ} {h : GL (Fin n) k} (hh : h ∈ KO k (Fin n)) {g : GL (Fin r) k} (hg : g ∈ KO k (Fin r))
    {x x₀ : Matrix (Fin n) (Fin r) k} :
    h.val * x * g.val ∈ ballM c (h.val * x₀ * g.val) ↔ x ∈ ballM c x₀ := by
  refine ⟨fun hx => ?_, KO_fwd hh hg⟩
  have := KO_fwd (inv_mem hh) (inv_mem hg) hx
  have e : ∀ y : Matrix (Fin n) (Fin r) k, (h⁻¹).val * (h.val * y * g.val) * (g⁻¹).val = y := by
    intro y
    simp [Matrix.mul_assoc]
  rwa [e, e] at this
end PositivityTheory.Rg.Ming.BallA
