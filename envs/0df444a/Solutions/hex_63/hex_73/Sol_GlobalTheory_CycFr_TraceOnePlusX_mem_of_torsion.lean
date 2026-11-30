-- Prove2me | solution 1 for GlobalTheory.CycFr.TraceOnePlusX.mem_of_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:06:45.699787+00:00
-- url     : https://prove2.me/submissions/4a03b921-f5fd-493a-8809-19acb9d70a82

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Theorems.hex_87.hex_11.Thm_GlobalTheory_CycFr_TraceOnePlusX_toZMod_unit_ne_zero
import Theorems.hex_ba.hex_58.Thm_GlobalTheory_CycFr_TraceOnePlusX_torsion_inj
import Theorems.hex_dc.hex_5a.Thm_GlobalTheory_CycFr_TraceOnePlusX_image_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.TraceOnePlusX
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CycFr.TraceOnePlusX
theorem _root_.solution (D : Finset ℤ_[l]ˣ) (hl : l ≠ 2) (hc : D.card = l - 1)
    (hD : ∀ δ ∈ D, IsOfFinOrder δ) (u : ℤ_[l]ˣ) (hu : IsOfFinOrder u) : u ∈ D := by
  have : PadicInt.toZMod (u : ℤ_[l]) ∈
      D.image (fun δ : ℤ_[l]ˣ => PadicInt.toZMod (δ : ℤ_[l])) := by
    rw [image_eq D hl hc hD]; simp [toZMod_unit_ne_zero]
  obtain ⟨δ, hδ, h⟩ := Finset.mem_image.1 this
  rwa [← torsion_inj hl δ u (hD δ hδ) hu h]
end GlobalTheory.CycFr.TraceOnePlusX
