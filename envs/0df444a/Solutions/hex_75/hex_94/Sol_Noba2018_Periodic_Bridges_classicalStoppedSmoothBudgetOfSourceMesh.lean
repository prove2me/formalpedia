-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalStoppedSmoothBudgetOfSourceMesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T21:04:25.93731+00:00
-- url     : https://prove2.me/submissions/b418b905-b6c3-4e55-b2f5-ca2ae49b7afe

import Theorems.hex_47.hex_1b.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCapV2
import Theorems.hex_9c.hex_84.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMeasurable
import Theorems.hex_7e.hex_8c.Thm_Noba2018_Periodic_Bridges_classicalFrozenCashMeshTendsto
import Theorems.hex_2e.hex_b8.Thm_Noba2018_Periodic_Bridges_classicalFrozenTerminalMeshTendsto
import Theorems.hex_49.hex_7d.Thm_Noba2018_Periodic_Bridges_classicalFrozenMeshLossBudget
import Theorems.hex_52.hex_32.Thm_Noba2018_Periodic_Bridges_classicalExpectedBudgetFromMeshLimits
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter Topology AvramDividend.Classical Noba2018.Periodic.Bridges
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Actual no-Standing terminal and Stieltjes cash budget from the
true-source rows. The only stochastic premise is the integrable source
row limit with nonpositive mean (supplied by the discounted increment
expansion); the payout and terminal are handled exactly at the given clock. -/
theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x δ R q M : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hD : IsAdmissible X x D) (θ : Ω → ℝ≥0) (hθm : Measurable θ)
    (hθ : ∀ ω, (θ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hR : ∀ ω t, t ≤ θ ω → x + X.X t ω ≤ R)
    (w : ℝ → ℝ) (hw : Differentiable ℝ w) (hMono : Monotone w)
    (hw' : ∀ z ∈ Icc 0 (R+δ), 1 ≤ deriv w z) (hM : ∀ z, ‖w z‖ ≤ M)
    (u : ℕ → ℕ → ℝ≥0) (k : ℕ → Ω → ℕ) (Δ : ℕ → ℝ≥0) (hΔ : Tendsto Δ atTop (𝓝 0))
    (hkm : ∀ m, Measurable (k m)) (hu : ∀ m, Monotone (u m)) (hu0 : ∀ m, u m 0 = 0)
    (hCover : ∀ m ω, θ ω ≤ u m (k m ω))
    (hAct : ∀ m ω i, i < k m ω → u m i < θ ω)
    (hW : ∀ m i, u m (i+1) ≤ u m i + Δ m)
    (hSource :
      let E := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
      let U := fun t ω => x + δ + X.X t ω - rightLimit D t ω
      let S := fun m ω => ∑ i ∈ Finset.range (k m ω),
        (E (u m (i+1)) * w (x + δ + X.X (u m (i+1)) ω - rightLimit D (u m i) ω) -
          E (u m i)*w (U (u m i) ω))
      (∀ m, Integrable (S m) P) ∧ ∃ c ≤ 0,
        Tendsto (fun m => ∫ ω, S m ω ∂P) atTop (𝓝 c)) :
    let A := fun t ω => classicalFrozenPaid X D x ω (θ ω) t
    let T := fun ω => Real.exp (-q * (θ ω : ℝ)) * w (x + δ + X.X (θ ω) ω - A (θ ω) ω)
    let C := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-q*t)) ∂(dividendMeasure D ω)).toReal
    Integrable T P ∧ Integrable C P ∧ (∫ ω, T ω + C ω ∂P) ≤ w (x+δ) := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  let A := fun t ω => classicalFrozenPaid X D x ω (θ ω) t
  let a := fun m ω => u m (k m ω-1)
  let b := fun m ω => u m (k m ω)
  let E := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
  let Z := fun t ω => x + δ + X.X t ω - A t ω
  let T := fun m ω => E (b m ω) * w (Z (b m ω) ω)
  let J := fun m ω => if k m ω = 0 then 0 else max 0
    (E (b m ω) * (A (b m ω) ω - A (a m ω) ω +
      (w (Z (b m ω) ω) - w (x + δ + X.X (b m ω) ω - A (a m ω) ω))))
  let C := fun m ω => A 0 ω + ∑ i ∈ Finset.range (k m ω),
    E (u m (i+1))*(A (u m (i+1)) ω - A (u m i) ω)
  let term := fun ω => E (θ ω) * w (Z (θ ω) ω)
  let cash := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
    ENNReal.ofReal (Real.exp (-q*t)) ∂(dividendMeasure D ω)).toReal
  let S := fun m ω => ∑ i ∈ Finset.range (k m ω),
    (E (u m (i+1)) * w (x + δ + X.X (u m (i+1)) ω - rightLimit D (u m i) ω) -
      E (u m i)*w (x + δ + X.X (u m i) ω - rightLimit D (u m i) ω))
  change (∀ m, Integrable (S m) P) ∧ ∃ c ≤ 0,
    Tendsto (fun m => ∫ ω, S m ω ∂P) atTop (𝓝 c) at hSource
  obtain ⟨hSi,c,hc,hSl⟩ := hSource
  change Integrable term P ∧ Integrable cash P ∧ (∫ ω, term ω + cash ω ∂P) ≤ w (x+δ)
  have hXJ := rightContinuous_measurable_sections_joint_evaluation X.X
    (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hAJ := classicalFrozenPaidMeasurable X D x hD.1 θ hθm (ruinTime_measurable X x D hD.1)
  have hAE {t : Ω → ℝ≥0} (ht : Measurable t) : Measurable (fun ω => A (t ω) ω) :=
    hAJ.comp (ht.prodMk measurable_id)
  have hXE {t : Ω → ℝ≥0} (ht : Measurable t) : Measurable (fun ω => X.X (t ω) ω) :=
    hXJ.comp (ht.prodMk measurable_id)
  have hZE {t : Ω → ℝ≥0} (ht : Measurable t) : Measurable (fun ω => Z (t ω) ω) :=
    (measurable_const.add (hXE ht)).sub (hAE ht)
  have hwM := hw.continuous.measurable
  have hEM : Measurable E := by unfold E; fun_prop
  have haM (m : ℕ) : Measurable (a m) :=
    (measurable_of_countable (fun i : ℕ => u m (i-1))).comp (hkm m)
  have hbM (m : ℕ) : Measurable (b m) := (measurable_of_countable (u m)).comp (hkm m)
  have hTM (m : ℕ) : AEStronglyMeasurable (T m) P :=
    ((hEM.comp (hbM m)).mul (hwM.comp (hZE (hbM m)))).aestronglyMeasurable
  have hJM (m : ℕ) : AEStronglyMeasurable (J m) P := by
    refine (measurable_const.ite (measurableSet_eq_fun (hkm m) measurable_const) ?_).aestronglyMeasurable
    exact measurable_const.max ((hEM.comp (hbM m)).mul
      (((hAE (hbM m)).sub (hAE (haM m))).add ((hwM.comp (hZE (hbM m))).sub
        (hwM.comp ((measurable_const.add (hXE (hbM m))).sub (hAE (haM m)))))))
  have hCM (m : ℕ) : AEStronglyMeasurable (C m) P := by
    let v := fun j ω => E (u m (j+1)) * (A (u m (j+1)) ω - A (u m j) ω)
    have hv (j : ℕ) : Measurable (v j) :=
      measurable_const.mul ((hAE measurable_const).sub (hAE measurable_const))
    have hsum (n : ℕ) : Measurable (fun ω => ∑ j ∈ Finset.range n, v j ω) :=
      Finset.measurable_sum _ fun j _ => hv j
    have H : Measurable (fun p : Ω × ℕ => ∑ j ∈ Finset.range p.2, v j p.1) :=
      measurable_from_prod_countable_left hsum
    exact ((hAE measurable_const).add (H.comp (measurable_id.prodMk (hkm m)))).aestronglyMeasurable
  have hPath (ω : Ω) : (∀ m, ‖T m ω‖ ≤ M ∧ ‖C m ω‖ ≤ R ∧ ‖J m ω‖ ≤ R) ∧
      Tendsto (fun m => T m ω) atTop (𝓝 (term ω)) ∧
      Tendsto (fun m => C m ω) atTop (𝓝 (cash ω)) ∧
      Tendsto (fun m => J m ω) atTop (𝓝 0) := by
    have hCash := classicalFrozenCashMeshTendsto X D x q R hq hD ω (θ ω) (hθ ω) (hR ω)
      u (fun m => k m ω) Δ hΔ hu hu0 (fun m => hCover m ω) hW
    have hTJ := classicalFrozenTerminalMeshTendsto X D x δ R q M hq hδ hD ω (θ ω) (hθ ω)
      (hR ω) w hw hMono hw' hM u (fun m => k m ω) Δ hΔ hu0 (fun m => hCover m ω)
      (fun m hm => hAct m ω _ (by omega)) hW
    exact ⟨fun m => ⟨(hTJ.1 m).1,hCash.1 m,(hTJ.1 m).2⟩,hTJ.2.1,hCash.2,hTJ.2.2⟩
  have hRow (m : ℕ) (ω : Ω) : T m ω + C m ω ≤ w (x+δ) + S m ω + J m ω := by
    have HP := classicalFrozenMeshLossBudget X D x δ (R+δ) q hD ω (θ ω) hδ (hθ ω)
      (fun t ht => by linarith [hR ω t ht]) w hw hw' (u m) (hu m) (hu0 m) (k m ω) (hAct m ω)
    dsimp only at HP
    have hS : (∑ i ∈ Finset.range (k m ω),
        (E (u m (i+1)) * w (x + δ + X.X (u m (i+1)) ω - A (u m i) ω) -
          E (u m i)*w (Z (u m i) ω))) = S m ω := by
      unfold S
      apply Finset.sum_congr rfl
      intro i hi
      have hh := hAct m ω i (Finset.mem_range.mp hi)
      simp [Z,A,classicalFrozenPaid,hh]
    have hJ : J m ω = if k m ω = 0 then 0 else max 0
        (E (b m ω) * (A (b m ω) ω - A (a m ω) ω) +
          E (b m ω) * (w (Z (b m ω) ω) - w (x + δ + X.X (b m ω) ω - A (a m ω) ω))) := by
      simp only [J,mul_add]
    by_cases h0 : k m ω = 0
    · simpa only [T,C,S,J,a,b,E,Z,A,h0,Finset.range_zero,Finset.sum_empty,if_pos,add_zero,neg_mul] using HP
    · have hidx : k m ω-1+1 = k m ω := by omega
      rw [hJ, if_neg h0]
      rw [← hS]
      simpa only [T,C,a,b,E,Z,A,hidx,h0,if_false,neg_mul] using HP
  exact classicalExpectedBudgetFromMeshLimits P T C S J term cash (w (x+δ)) c M R hc
    hTM hCM hJM (fun m => ae_of_all _ fun ω => ((hPath ω).1 m).1)
    (fun m => ae_of_all _ fun ω => ((hPath ω).1 m).2.1)
    (fun m => ae_of_all _ fun ω => ((hPath ω).1 m).2.2)
    (ae_of_all _ fun ω => (hPath ω).2.1) (ae_of_all _ fun ω => (hPath ω).2.2.1)
    (ae_of_all _ fun ω => (hPath ω).2.2.2) hSi hSl (fun m => ae_of_all _ (hRow m))
