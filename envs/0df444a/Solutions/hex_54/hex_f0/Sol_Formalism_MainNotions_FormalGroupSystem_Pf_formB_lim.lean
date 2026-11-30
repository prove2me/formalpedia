-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.formB_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:56:15.709135+00:00
-- url     : https://prove2.me/submissions/7d03fbb8-5940-4a7c-8a87-9501c45208c0

import Definitions.hex_09.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RelativePresentationOfD7
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Definitions.hex_a6.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RamifiedLatticeOfChainEstimates
import Theorems.hex_08.hex_ce.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vsc_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
variable {X Y}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hF : FormB X Y) (j : ℕ) (hj : j < X.mm) (i0 : X.Pl → ℕ) (vs : List X.Pl) (g : ℝ) (hnd : vs.Nodup)
    (hr : ∀ v, i0 v ≤ X.G.P.r) (h0 : ∀ v, v ∉ vs → i0 v = 0) (hB : ∀ g' < g, EntB X Y j i0 g')
    (G : X.Fm j) (hG : G ∈ X.Int j) : X.vGe (j + 1) (TtL X (j + 1) i0 vs (X.Kz j G)) (g - X.dG j) := by
  have he0 : (0 : ℝ) ≤ (X.eO : ℝ) := Nat.cast_nonneg _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (g - X.dG j) * (X.eO : ℝ) := ⟨_, rfl⟩
  have hc1 : (⌈x⌉ : ℝ) < x + 1 := Int.ceil_lt_add_one x
  have hc2 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (x - ⌈x⌉ + 1) / ((X.eO : ℝ) + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos (by linarith) (by linarith)
  have hδe : δ * (X.eO : ℝ) < x - ⌈x⌉ + 1 := by
    have h1 : δ * ((X.eO : ℝ) + 1) = x - ⌈x⌉ + 1 := by
      rw [hδ]; exact div_mul_cancel₀ _ (by linarith)
    nlinarith
  have hlin : (g - δ - X.dG j) * (X.eO : ℝ) = x - δ * (X.eO : ℝ) := by rw [hx]; ring
  have hceil : ⌈(g - δ - X.dG j) * (X.eO : ℝ)⌉ = ⌈(g - X.dG j) * (X.eO : ℝ)⌉ := by
    rw [← hx, Int.ceil_eq_iff, hlin]
    constructor
    · linarith
    · nlinarith
  have h := hF j hj i0 vs (g - δ) hnd hr h0 (hB _ (by linarith)) G hG
  have hv : X.vsc (g - δ - X.dG j) = X.vsc (g - X.dG j) := by rw [vsc_def, vsc_def, hceil]
  unfold Sys.vGe at h ⊢
  rw [hv] at h
  exact h
end Formalism.MainNotions.FormalGroupSystem.Pf
