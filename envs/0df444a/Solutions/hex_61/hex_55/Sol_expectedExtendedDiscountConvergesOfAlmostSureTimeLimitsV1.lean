-- Prove2me | solution 1 for expectedExtendedDiscountConvergesOfAlmostSureTimeLimitsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:37:48.324973+00:00
-- url     : https://prove2.me/submissions/dd757dfd-7102-4802-87c6-ce5cd88b7530

import Mathlib
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℕ → Ω → WithTop NNReal) (U : Ω → WithTop NNReal)
    (hT : ∀ n, Measurable (T n))
    (hL : ∀ᵐ w ∂P, Tendsto (fun n => T n w) atTop (𝓝 (U w))) :
    let k := fun t : WithTop NNReal => if t = ⊤ then (0:ℝ≥0∞)
      else ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal):ℝ)))
    Tendsto (fun n => ∫⁻ w, k (T n w) ∂P) atTop (𝓝 (∫⁻ w, k (U w) ∂P)) := by
  have extendedNonnegativeRateOneDiscountContinuousV1 :
      Continuous (fun t : WithTop NNReal => if t = ⊤ then (0:ℝ≥0∞)
        else ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal) : ℝ)))) := by
    classical
    let k (t : WithTop NNReal) := if t = ⊤ then (0:ℝ≥0∞) else
      ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal):ℝ)))
    let g (s : NNReal) := ENNReal.ofReal (Real.exp (-(s:ℝ)))
    have hg : Continuous g := by
      exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg)
    have hk (s : WithTop NNReal) (hs : s ≠ ⊤) : k s = g (s.untopD 0) := if_neg hs
    apply continuous_iff_continuousAt.mpr
    intro t
    change Tendsto k (𝓝 t) (𝓝 (k t))
    by_cases ht : t = ⊤
    · subst t
      rw [show k ⊤ = 0 from if_pos rfl]
      apply tendsto_order.mpr
      constructor
      · intro y hy
        exact (not_lt_zero hy).elim
      · intro y hy
        have hReal : Tendsto (fun s : ℝ => ENNReal.ofReal (Real.exp (-s))) atTop (𝓝 0) := by
          change Tendsto (ENNReal.ofReal ∘ fun x : ℝ => Real.exp (-x)) atTop (𝓝 0)
          simpa only [ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
        obtain ⟨b,hb⟩ := eventually_atTop.mp ((tendsto_order.mp hReal).2 y hy)
        let c : NNReal := b.toNNReal
        filter_upwards [((WithTop.tendsto_nhds_top_iff (fun z : WithTop NNReal => z)).mp
          (tendsto_id (x := 𝓝 (⊤ : WithTop NNReal)))) c] with s hs
        by_cases htop : s = ⊤
        · simpa only [k,if_pos htop] using hy
        · rw [hk _ htop]
          obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp htop
          have hc : c < u := WithTop.coe_lt_coe.mp (hu ▸ hs)
          have hcu : (c:ℝ) < (u:ℝ) := hc
          rw [← hu,WithTop.untopD_coe]
          exact hb _ ((Real.le_coe_toNNReal b).trans hcu.le)
    · rw [hk _ ht]
      have he : ∀ᶠ s in 𝓝 t, s ∈ ({⊤} : Set (WithTop NNReal))ᶜ :=
        isClosed_singleton.isOpen_compl.mem_nhds (by exact ht)
      have hl : Tendsto (g ∘ WithTop.untopD (0:NNReal)) (𝓝 t) (𝓝 (g (t.untopD 0))) :=
        (hg.tendsto (t.untopD 0)).comp (WithTop.tendsto_untopD (0:NNReal) ht)
      exact hl.congr' (he.mono (fun s hs => (hk _ hs).symm))


  dsimp only
  let k := fun t : WithTop NNReal => if t = ⊤ then (0:ℝ≥0∞)
    else ENNReal.ofReal (Real.exp (-((t.untopD 0 : NNReal):ℝ)))
  have hk : Continuous k := extendedNonnegativeRateOneDiscountContinuousV1
  apply tendsto_lintegral_filter_of_dominated_convergence (bound := fun _ => 1)
  · exact Eventually.of_forall (fun n => hk.measurable.comp (hT n))
  · exact Eventually.of_forall (fun n => Eventually.of_forall (fun w => by
      change k (T n w) ≤ 1
      by_cases ht : T n w = ⊤
      · simp [k,ht]
      · simpa only [k,if_neg ht,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _)))))
  · simp
  · exact hL.mono (fun w hw => (hk.tendsto _).comp hw)
