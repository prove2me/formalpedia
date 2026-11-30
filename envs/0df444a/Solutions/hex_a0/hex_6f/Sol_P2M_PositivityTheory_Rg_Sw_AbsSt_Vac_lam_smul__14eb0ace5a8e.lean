-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_AbsSt_Vac_lam_smul__14eb0ace5a8e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:17:09.165138+00:00
-- url     : https://prove2.me/submissions/d78fcc7d-fe6d-4edb-aa22-f7b9971cc67a

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BanachHol
import Definitions.hex_58.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacCore
import Theorems.hex_eb.hex_71.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_Vac_lam_zero__8fb2043f9aa2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Vac
variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (hDS : DslopeFam) (Γ : Subgroup G)
  (Λ : Set ((G → ℂ) → ℂ)) (T : (G → ℂ) → G → ℂ) (I1 : G → ℂ) (s₀ : ℂ) (B : Set ℂ) (hB : IsOpen B) (hs : s₀ ∈ B)
  (E : ℂ → G → ℂ) (cz : ℂ → ℂ) (k₀ : ℕ) (d1 : ℂ → ℂ)
namespace PositivityTheory.Rg.Sw.AbsSt.Vac
theorem _root_.solution {l : (G → ℂ) → ℂ}
    (hlin : ∀ (a : ℂ) (F F' : G → ℂ), Continuous F → Continuous F' → (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) →
      (∀ γ ∈ Γ, ∀ g, F' (γ * g) = F' g) → l (a • F + F') = a * l F + l F') (a : ℂ) (F : G → ℂ) (hF : Continuous F)
    (hi : ∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) : l (fun g => a * F g) = a * l F := by
  have h := hlin a F 0 hF continuous_zero hi (fun _ _ _ => rfl)
  rw [lam_zero' Γ hlin, add_zero, add_zero] at h
  rw [← h]
  congr 1
end PositivityTheory.Rg.Sw.AbsSt.Vac
