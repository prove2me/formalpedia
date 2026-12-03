-- Prove2me | solution 1 for Gp91.GlobalTheory.TensOrth.raw_scale
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:19:26.477486+00:00
-- url     : https://prove2.me/submissions/7d843707-f03d-4488-954c-399768c4c6c1

import Mathlib
import Definitions.hex_b6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPrAlt

open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
set_option autoImplicit false

theorem solution {k r : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {ρ : Mx k r → Matrix ι ι ℂ} {R : Rep k r} {RI : κ → Rep k r}
    {io : ∀ I, ι → (RI I).H → R.H} {pr : ∀ I, ι → R.H → (RI I).H}
    (h : TensRaw ρ R RI io pr) (a : κ → ℂ) (ha : ∀ I, a I ≠ 0)
    (h1 : ∀ I c, SmMap (RI I) R (fun v => a I • io I c v))
    (h2 : ∀ I c, SmMap R (RI I) (fun v => (a I)⁻¹ • pr I c v)) :
    TensRaw ρ R RI (fun I c v => a I • io I c v)
      (fun I c v => (a I)⁻¹ • pr I c v) := by
  classical
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩
  · intro I g hg y hy
    funext c
    have he := congrFun (h.io_eq I g hg y hy) c
    change io I c ((RI I).σ g y) =
      ∑ j, ρ g c j • R.σ g (io I j y) at he
    change a I • io I c ((RI I).σ g y) =
      ∑ j, ρ g c j • R.σ g (a I • io I j y)
    rw [he]
    simp only [Finset.smul_sum, map_smul, smul_smul, mul_comm]
  · intro I g hg x hx
    simpa only [Finset.smul_sum, map_sum, map_smul] using
      congrArg (fun v => (a I)⁻¹ • v) (h.pr_eq I g hg x hx)
  · intro x hx c
    have hm (I : κ) : (∑ d, pr I d (x d)) ∈ (RI I).sm := by
      exact (RI I).smSub.sum_mem
        (fun d _ => (h.pr_sm I d).mem (x d) (hx d))
    calc
      _ = ∑ I, io I c (∑ d, pr I d (x d)) := by
        apply Finset.sum_congr rfl
        intro I hI
        rw [← Finset.smul_sum, (h.io_sm I c).smul ((a I)⁻¹) _ (hm I)]
        simp [smul_smul, ha I]
      _ = x c := h.sum_io_pr x hx c
  · intro I y hy
    calc
      _ = ∑ c, pr I c (io I c y) := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [(h.pr_sm I c).smul (a I) _ ((h.io_sm I c).mem y hy)]
        simp [smul_smul, ha I]
      _ = y := h.pr_io I y hy
  · intro I J hIJ y hy
    calc
      _ = ((a I)⁻¹ * a J) • (∑ c, pr I c (io J c y)) := by
        simp only [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro c hc
        rw [(h.pr_sm I c).smul (a J) _ ((h.io_sm J c).mem y hy)]
        simp only [smul_smul]
      _ = 0 := by rw [h.pr_io_ne I J hIJ y hy, smul_zero]
