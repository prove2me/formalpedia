-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.profileDerivatives
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T22:45:23.855297+00:00
-- url     : https://prove2.me/submissions/6b77cfdd-1662-4541-959d-2e77674bafeb

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_08.hex_0b.Thm_Noba2018_Periodic_Bridges_profileJetAway
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic
open Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (W V : ℝ → ℝ) (r d b : ℝ) (hb : 0 < b)
    (hV0 : ∀ t < 0, V t = 0) (hVpos : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hVc : ContinuousOn V (Ici 0)) (hVmon : MonotoneOn V (Ici 0))
    (hVs : ∀ t > 0, DifferentiableAt ℝ V t)
    (hWd : ∀ j : ℕ, j ≤ 2 → ∀ t > 0,
      HasDerivAt (iteratedDeriv j W) (iteratedDeriv (j+1) W t) t)
    (hWc : ∀ j : ℕ, j ≤ 3 → ContinuousOn (iteratedDeriv j W) (Ioi 0)) :
    let F := fun x => r*(W x+r*convolution W V b x-r*W b*Wbar V (x-b))/d-r*Wdouble V (x-b)
    ∀ x > 0, x ≠ b →
      deriv F x = r*(deriv W x+r*convolution (deriv W) V b x)/d-r*Wbar V (x-b) ∧
      iteratedDeriv 2 F x = r*(iteratedDeriv 2 W x+r*V (x-b)*deriv W b+
          r*convolution (iteratedDeriv 2 W) V b x)/d-r*V (x-b) ∧
      iteratedDeriv 3 F x = r*(iteratedDeriv 3 W x+r*deriv V (x-b)*deriv W b+
          r*V (x-b)*iteratedDeriv 2 W b+r*convolution (iteratedDeriv 3 W) V b x)/d-r*deriv V (x-b) := by
  intro F x hx hxne
  have hjet : ∀ y : ℝ, 0 < y → y ≠ b →
      HasDerivAt F (r*(deriv W y+r*convolution (deriv W) V b y)/d-r*Wbar V (y-b)) y ∧
      HasDerivAt (fun y => r*(deriv W y+r*convolution (deriv W) V b y)/d-r*Wbar V (y-b))
        (r*(iteratedDeriv 2 W y+r*V (y-b)*deriv W b+
          r*convolution (iteratedDeriv 2 W) V b y)/d-r*V (y-b)) y ∧
      HasDerivAt (fun y => r*(iteratedDeriv 2 W y+r*V (y-b)*deriv W b+
          r*convolution (iteratedDeriv 2 W) V b y)/d-r*V (y-b))
        (r*(iteratedDeriv 3 W y+r*deriv V (y-b)*deriv W b+
          r*V (y-b)*iteratedDeriv 2 W b+r*convolution (iteratedDeriv 3 W) V b y)/d-r*deriv V (y-b)) y := by
    intro y hy hyb
    exact Noba2018.Periodic.Bridges.profileJetAway W V r d b hb hV0 hVpos hVc hVmon hVs hWd hWc y hy hyb
  have hev : ∀ y : ℝ, 0 < y → y ≠ b → ∀ᶠ z in 𝓝 y, 0 < z ∧ z ≠ b := by
    intro y hy hyb
    have h1 : ∀ᶠ z in 𝓝 y, z ∈ Set.Ioi (0 : ℝ) := Ioi_mem_nhds hy
    have h2 : ∀ᶠ z in 𝓝 y, z ∈ ({b}ᶜ : Set ℝ) :=
      isOpen_compl_singleton.eventually_mem (by simpa using hyb)
    exact (h1.and h2).mono fun z hz => ⟨by simpa using hz.1, by simpa using hz.2⟩
  have hD : ∀ y : ℝ, 0 < y → y ≠ b →
      deriv F =ᶠ[𝓝 y] (fun y => r*(deriv W y+r*convolution (deriv W) V b y)/d-r*Wbar V (y-b)) := by
    intro y hy hyb
    exact (hev y hy hyb).mono fun z hz => (hjet z hz.1 hz.2).1.deriv
  have hE : ∀ y : ℝ, 0 < y → y ≠ b →
      deriv (deriv F) =ᶠ[𝓝 y]
        (fun y => r*(iteratedDeriv 2 W y+r*V (y-b)*deriv W b+
          r*convolution (iteratedDeriv 2 W) V b y)/d-r*V (y-b)) := by
    intro y hy hyb
    exact (hev y hy hyb).mono fun z hz => by
      rw [(hD z hz.1 hz.2).deriv_eq]
      exact (hjet z hz.1 hz.2).2.1.deriv
  obtain ⟨h1, h2, h3⟩ := hjet x hx hxne
  refine ⟨h1.deriv, ?_, ?_⟩
  · have h2fun : iteratedDeriv 2 F = deriv (deriv F) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2fun, (hD x hx hxne).deriv_eq]
    exact h2.deriv
  · have h2fun : iteratedDeriv 2 F = deriv (deriv F) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have h3fun : iteratedDeriv 3 F = deriv (iteratedDeriv 2 F) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
    rw [h3fun, h2fun, (hE x hx hxne).deriv_eq]
    exact h3.deriv
