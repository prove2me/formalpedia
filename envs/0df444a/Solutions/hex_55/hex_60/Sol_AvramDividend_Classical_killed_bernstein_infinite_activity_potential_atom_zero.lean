-- Prove2me | solution 1 for AvramDividend.Classical.killed_bernstein_infinite_activity_potential_atom_zero
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:47:54.693386+00:00
-- url     : https://prove2.me/submissions/06524506-1c4c-4ec6-837b-870bdfe39966

import Mathlib
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem solution (κ : Measure ℝ) [SFinite κ]
    (hκsupp : κ (Iic (0 : ℝ)) = 0)
    (k : ℝ) (hk : 0 < k)
    (hFin : ∀ s : ℝ, 0 < s →
      (∫⁻ t : ℝ, ENNReal.ofReal (1 - Real.exp (-(s * t))) ∂κ) ≠ ⊤)
    (U : Measure ℝ)
    (hUsupp : U (Iio (0 : ℝ)) = 0)
    (hUmass : U Set.univ = ENNReal.ofReal (k⁻¹))
    (hULap : ∀ s : ℝ, 0 < s →
      (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(s * y))) ∂U) =
        (ENNReal.ofReal k +
          (∫⁻ t : ℝ,
            ENNReal.ofReal (1 - Real.exp (-(s * t))) ∂κ))⁻¹)
    (hκinf : κ (Ioc (0 : ℝ) 1) = ⊤) :
    U {(0 : ℝ)} = 0 := by
  set I : ℕ → ℝ≥0∞ := fun n => ∫⁻ t : ℝ, ENNReal.ofReal (1 - Real.exp (-(((n : ℝ) + 1) * t))) ∂κ
    with hI
  -- the atom is bounded by every Laplace value
  have hatom : ∀ n : ℕ, U {(0 : ℝ)} ≤ (I n)⁻¹ := by
    intro n
    have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc U {(0 : ℝ)} = ∫⁻ y in {(0 : ℝ)}, ENNReal.ofReal (Real.exp (-(((n : ℝ) + 1) * y))) ∂U := by
          rw [setLIntegral_congr_fun (measurableSet_singleton 0)
            (g := fun _ => (1 : ℝ≥0∞)) (fun y hy => by
              rw [mem_singleton_iff] at hy; simp [hy])]
          simp
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-(((n : ℝ) + 1) * y))) ∂U := setLIntegral_le_lintegral _ _
      _ = (ENNReal.ofReal k + I n)⁻¹ := hULap _ hs
      _ ≤ (I n)⁻¹ := ENNReal.inv_le_inv.mpr le_add_self
  -- the Laplace exponent blows up
  have hsup : ⨆ n : ℕ, I n = ⊤ := by
    have hmeas : ∀ n : ℕ, Measurable (fun t : ℝ => ENNReal.ofReal (1 - Real.exp (-(((n : ℝ) + 1) * t)))) :=
      fun n => by fun_prop
    have hmono : ∀ᵐ t ∂(κ.restrict (Ioc (0 : ℝ) 1)),
        Monotone (fun n : ℕ => ENNReal.ofReal (1 - Real.exp (-(((n : ℝ) + 1) * t)))) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
      intro n m hnm
      apply ENNReal.ofReal_le_ofReal
      have : -(((m : ℝ) + 1) * t) ≤ -(((n : ℝ) + 1) * t) := by
        have : ((n : ℝ) + 1) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
        nlinarith [ht.1]
      linarith [Real.exp_le_exp.mpr this]
    have hlim : ∀ t ∈ Ioc (0 : ℝ) 1,
        (⨆ n : ℕ, ENNReal.ofReal (1 - Real.exp (-(((n : ℝ) + 1) * t)))) = 1 := by
      intro t ht
      apply le_antisymm
      · refine iSup_le fun n => ?_
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        linarith [Real.exp_pos (-(((n : ℝ) + 1) * t))]
      · have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - Real.exp (-(((n : ℝ) + 1) * t))))
            atTop (𝓝 (ENNReal.ofReal (1 - 0))) := by
          apply ENNReal.tendsto_ofReal
          apply tendsto_const_nhds.sub
          apply Real.tendsto_exp_atBot.comp
          apply tendsto_neg_atTop_atBot.comp
          apply Tendsto.atTop_mul_const ht.1
          exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        rw [sub_zero, ENNReal.ofReal_one] at htend
        exact le_of_tendsto' htend (fun n => le_iSup (fun n : ℕ =>
          ENNReal.ofReal (1 - Real.exp (-(((n : ℝ) + 1) * t)))) n)
    have hrestrict : ⨆ n : ℕ, (∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (1 - Real.exp (-(((n : ℝ) + 1) * t))) ∂κ) = ⊤ := by
      rw [← lintegral_iSup' (fun n => (hmeas n).aemeasurable) hmono,
        setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 : ℝ≥0∞)) hlim]
      simp [hκinf]
    refine top_le_iff.mp (hrestrict ▸ iSup_mono fun n => setLIntegral_le_lintegral _ _)
  have : U {(0 : ℝ)} ≤ ⨅ n : ℕ, (I n)⁻¹ := le_iInf hatom
  rw [← ENNReal.inv_iSup, hsup, ENNReal.inv_top] at this
  exact le_antisymm this bot_le
