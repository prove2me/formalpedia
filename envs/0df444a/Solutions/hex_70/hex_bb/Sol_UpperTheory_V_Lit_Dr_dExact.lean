-- Prove2me | solution 1 for UpperTheory.V.Lit.Dr.dExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:55:41.006002+00:00
-- url     : https://prove2.me/submissions/dbd8d888-8d00-4ae3-b61f-a9f8f54a1d5a

import Definitions.hex_42.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_IntegralityGoodReduction
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_Poincare
import Definitions.hex_9b.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DExact
import Theorems.hex_ab.hex_ca.Thm_UpperTheory_V_Lit_Dr_poincare


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Dr
namespace UpperTheory.V.Lit.Dr
theorem _root_.solution :
    DExact := by
  intro Γ V S _ _ _ _ d G hconv q y
  classical
  have hsm : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top
  have hmemy : ∀ s, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      ((y : S → V → V [⋀^Fin (q + 1)]→L[ℝ] (Fin d → ℂ)) s) G.Y ∧
      ∀ p ∉ G.Y, (y : S → V → V [⋀^Fin (q + 1)]→L[ℝ] (Fin d → ℂ)) s p = 0 := y.2
  constructor
  · intro hy
    have hcl : ∀ s, ∀ p ∈ G.Y,
        extDeriv ((y : S → V → V [⋀^Fin (q + 1)]→L[ℝ] (Fin d → ℂ)) s) p = 0 := by
      intro s p hp
      have h1 : G.Y.indicator (extDeriv ((y : S → V → V [⋀^Fin (q + 1)]→L[ℝ] (Fin d → ℂ)) s)) p = 0 :=
        congrArg (fun z : G.Om (q + 1 + 1) =>
          (z : S → V → V [⋀^Fin (q + 1 + 1)]→L[ℝ] (Fin d → ℂ)) s p) hy
      rwa [Set.indicator_of_mem hp] at h1
    choose η hηs hηd using fun s =>
      poincare V (Fin d → ℂ) G.Y G.isOpen hconv q
        ((y : S → V → V [⋀^Fin (q + 1)]→L[ℝ] (Fin d → ℂ)) s) (hmemy s).1 (hcl s)
    let x : S → V → V [⋀^Fin q]→L[ℝ] (Fin d → ℂ) := fun s => G.Y.indicator (η s)
    have hx : x ∈ G.Om q := by
      show ∀ s, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (x s) G.Y ∧ ∀ p ∉ G.Y, x s p = 0
      intro s
      refine ⟨(hηs s).congr fun p hp => ?_, fun p hp => ?_⟩
      · simp only [x, Set.indicator_of_mem hp]
      · simp only [x, Set.indicator_of_notMem hp]
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    funext s p
    show G.Y.indicator (extDeriv (x s)) p = (y : S → V → V [⋀^Fin (q + 1)]→L[ℝ] (Fin d → ℂ)) s p
    by_cases hp : p ∈ G.Y
    · rw [Set.indicator_of_mem hp]
      have hev : x s =ᶠ[nhds p] η s := by
        filter_upwards [G.isOpen.mem_nhds hp] with z hz
        simp only [x, Set.indicator_of_mem hz]
      rw [hev.extDeriv_eq, hηd s p hp]
    · rw [Set.indicator_of_notMem hp, (hmemy s).2 p hp]
  · rintro ⟨x, rfl⟩
    have hmemx : ∀ s, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        ((x : S → V → V [⋀^Fin q]→L[ℝ] (Fin d → ℂ)) s) G.Y ∧
        ∀ p ∉ G.Y, (x : S → V → V [⋀^Fin q]→L[ℝ] (Fin d → ℂ)) s p = 0 := x.2
    apply Subtype.ext
    funext s p
    show G.Y.indicator (extDeriv (G.Y.indicator
      (extDeriv ((x : S → V → V [⋀^Fin q]→L[ℝ] (Fin d → ℂ)) s)))) p = 0
    by_cases hp : p ∈ G.Y
    · rw [Set.indicator_of_mem hp]
      have hev : G.Y.indicator (extDeriv ((x : S → V → V [⋀^Fin q]→L[ℝ] (Fin d → ℂ)) s)) =ᶠ[nhds p]
          extDeriv ((x : S → V → V [⋀^Fin q]→L[ℝ] (Fin d → ℂ)) s) := by
        filter_upwards [G.isOpen.mem_nhds hp] with z hz
        rw [Set.indicator_of_mem hz]
      rw [hev.extDeriv_eq]
      exact extDeriv_extDeriv_apply ((hmemx s).1.contDiffAt (G.isOpen.mem_nhds hp)) hsm
    · rw [Set.indicator_of_notMem hp]
end UpperTheory.V.Lit.Dr
