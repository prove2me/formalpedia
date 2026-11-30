-- Prove2me | solution 1 for WeightedMajority.Shifting.Supplement.theorem_6_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:52.257419+00:00
-- url     : https://prove2.me/submissions/b80a1c21-fee1-44b3-8904-69672310127b

import Definitions.hex_52.hex_0b.Def_WeightedMajority_Shifting_Supplement_StrongIndependence

open MeasureTheory

open WeightedMajority
open WeightedMajority.Shifting
open WeightedMajority.Shifting.Supplement

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (t : ℕ) (β : ℝ) (w1 : Fin n → ℝ)
    (F : ℕ → Fin n → ℝ → ℝ → ℝ) (x : ℕ → Fin n → Ω → ℝ)
    (ρ lam : ℕ → Ω → ℝ)
    (hrun : WeightedMajority.Randomized.IsWMRModel t β w1 F x ρ lam)
    (hpositive : ∀ j < t, ∀ᵐ ω ∂P,
      0 < WeightedMajority.Randomized.totalWeight w1 F x ρ j ω)
    (hind : StrongIndependence P t w1 F x ρ lam)
    (a b : Ω → ℝ) (ha : Measurable[external t x ρ] a)
    (hb : Measurable[external t x ρ] b)
    (ha_range : ∀ᵐ ω ∂P, 0 < a ω ∧ a ω ≤ 1)
    (hmean : ∀ᵐ ω ∂P, P[WeightedMajority.Randomized.mistakes t lam ρ | external t x ρ] ω ≤ b ω) :
    ∀ᵐ ω ∂P,
      P[(fun z => if WeightedMajority.Randomized.mistakes t lam ρ z > (1 + a z) * b z
        then (1 : ℝ) else 0) | external t x ρ] ω ≤ Real.exp (-(a ω) ^ 2 * b ω / 3) := by
          obtain ⟨hβ0, hβ1, hw1, hFm, hxm, hxr, hρm, hρb, hlamm, hlamb, hFb⟩ := hrun
          have hφ : Measurable[external t x ρ]
              (fun ω => fun j : Fin t => ((fun i => x j.val i ω), ρ j.val ω)) :=
            Measurable.of_comap_le le_rfl
          have hxG : ∀ j < t, ∀ i, Measurable[external t x ρ] (x j i) := by
            intro j hj i
            have : (x j i) = (fun g : Fin t → (Fin n → ℝ) × ℝ => (g ⟨j, hj⟩).1 i) ∘
                (fun ω => fun j : Fin t => ((fun i => x j.val i ω), ρ j.val ω)) := rfl
            rw [this]
            exact Measurable.comp (by fun_prop) hφ
          have hρG : ∀ j < t, Measurable[external t x ρ] (ρ j) := by
            intro j hj
            have : (ρ j) = (fun g : Fin t → (Fin n → ℝ) × ℝ => (g ⟨j, hj⟩).2) ∘
                (fun ω => fun j : Fin t => ((fun i => x j.val i ω), ρ j.val ω)) := rfl
            rw [this]
            exact Measurable.comp (by fun_prop) hφ
          have hGle : external t x ρ ≤ ‹MeasurableSpace Ω› := by
            apply Measurable.comap_le
            exact measurable_pi_lambda _ (fun j => (measurable_pi_lambda _
              (fun i => hxm j.val j.isLt i)).prodMk (hρm j.val j.isLt))
          have hPle : ∀ j ≤ t, pastPredictions j lam ≤ ‹MeasurableSpace Ω› := by
            intro j hj
            apply Measurable.comap_le
            exact measurable_pi_lambda _ (fun k => hlamm k.val (by omega))
          have hHle : ∀ j ≤ t, external t x ρ ⊔ pastPredictions j lam ≤ ‹MeasurableSpace Ω› :=
            fun j hj => sup_le hGle (hPle j hj)
          have hlamP : ∀ j k, k < j → Measurable[pastPredictions j lam] (lam k) := by
            intro j k hk
            have h : Measurable[pastPredictions j lam] (fun ω => fun k : Fin j => lam k.val ω) :=
              Measurable.of_comap_le le_rfl
            have h2 : Measurable (fun f : Fin j → ℝ => f ⟨k, hk⟩) := measurable_pi_apply _
            exact h2.comp h
          -- weights
          have hwG : ∀ j ≤ t, ∀ i, Measurable[external t x ρ]
              (WeightedMajority.Randomized.weight w1 F x ρ j i) := by
            intro j
            induction j with
            | zero => intro _ i; exact measurable_const
            | succ k ih =>
              intro hk i
              have h1 : Measurable[external t x ρ] (fun ω => F k i (x k i ω) (ρ k ω)) :=
                (hFm k (by omega) i).comp ((hxG k (by omega) i).prodMk (hρG k (by omega)))
              exact h1.mul (ih (by omega) i)
          have hw0 : ∀ j ≤ t, ∀ i ω, 0 ≤ WeightedMajority.Randomized.weight w1 F x ρ j i ω := by
            intro j
            induction j with
            | zero => intro _ i ω; exact (hw1 i).le
            | succ k ih =>
              intro hk i ω
              have h1 : 0 ≤ F k i (x k i ω) (ρ k ω) :=
                le_trans (Real.rpow_nonneg hβ0 _) (hFb k (by omega) i ω).1
              exact mul_nonneg h1 (ih (by omega) i ω)
          have hgG : ∀ j < t, Measurable[external t x ρ] (WeightedMajority.Randomized.gamma w1 F x ρ j) := by
            intro j hj
            unfold WeightedMajority.Randomized.gamma WeightedMajority.Randomized.totalWeight
            refine Measurable.div ?_ ?_
            · exact Finset.measurable_sum _ (fun i _ => (hwG j hj.le i).mul (hxG j hj i))
            · exact Finset.measurable_sum _ (fun i _ => (hwG j hj.le i))
          have hg01 : ∀ j < t, ∀ ω, 0 ≤ WeightedMajority.Randomized.gamma w1 F x ρ j ω ∧
              WeightedMajority.Randomized.gamma w1 F x ρ j ω ≤ 1 := by
            intro j hj ω
            unfold WeightedMajority.Randomized.gamma WeightedMajority.Randomized.totalWeight
            have hs0 : 0 ≤ ∑ i : Fin n, WeightedMajority.Randomized.weight w1 F x ρ j i ω :=
              Finset.sum_nonneg (fun i _ => hw0 j hj.le i ω)
            constructor
            · exact div_nonneg (Finset.sum_nonneg (fun i _ =>
                mul_nonneg (hw0 j hj.le i ω) (hxr j hj i ω).1)) hs0
            · apply div_le_one_of_le₀ _ hs0
              exact Finset.sum_le_sum (fun i _ =>
                mul_le_of_le_one_right (hw0 j hj.le i ω) (hxr j hj i ω).2)
          obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ → Ω → ℝ, Y = fun j ω => |lam j ω - ρ j ω| := ⟨_, rfl⟩
          obtain ⟨p, hpdef⟩ : ∃ p : ℕ → Ω → ℝ, p = fun j ω => ρ j ω + (1 - 2 * ρ j ω) *
              WeightedMajority.Randomized.gamma w1 F x ρ j ω := ⟨_, rfl⟩
          obtain ⟨A, hAdef⟩ : ∃ A : Ω → ℝ, A = fun ω => max (min (a ω) 1) 0 := ⟨_, rfl⟩
          have hY01 : ∀ j < t, ∀ ω, (Y j ω = 0 ∨ Y j ω = 1) := by
            intro j hj ω; subst hYdef
            rcases hlamb j hj ω with h | h <;> rcases hρb j hj ω with h' | h' <;> simp [h, h']
          have hYeq : ∀ j < t, Y j = ρ j + (fun ω => 1 - 2 * ρ j ω) * lam j := by
            intro j hj; funext ω; subst hYdef
            simp only [Pi.add_apply, Pi.mul_apply]
            rcases hlamb j hj ω with h | h <;> rcases hρb j hj ω with h' | h' <;> simp [h, h'] <;> norm_num
          have hp01 : ∀ j < t, ∀ ω, 0 ≤ p j ω ∧ p j ω ≤ 1 := by
            intro j hj ω; subst hpdef
            have := hg01 j hj ω
            rcases hρb j hj ω with h' | h' <;> simp [h'] <;> constructor <;> linarith [this.1, this.2]
          have hpG : ∀ j < t, Measurable[external t x ρ] (p j) := by
            intro j hj; subst hpdef
            exact (hρG j hj).add ((measurable_const.sub (measurable_const.mul (hρG j hj))).mul (hgG j hj))
          have hYm : ∀ j < t, Measurable (Y j) := by
            intro j hj; subst hYdef; exact ((hlamm j hj).sub (hρm j hj)).abs
          have hAG : Measurable[external t x ρ] A := by
            subst hAdef; exact (ha.min measurable_const).max measurable_const
          have hA01 : ∀ ω, 0 ≤ A ω ∧ A ω ≤ 1 := by
            intro ω; subst hAdef
            exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
          have hbdd : ∀ f : Ω → ℝ, Measurable f → ∀ C : ℝ, (∀ ω, |f ω| ≤ C) → Integrable f P := by
            intro f hf C hC
            exact Integrable.of_bound hf.aestronglyMeasurable C
              (ae_of_all _ (fun ω => by simpa [Real.norm_eq_abs] using hC ω))
          have hYb : ∀ j < t, ∀ ω, 0 ≤ Y j ω ∧ Y j ω ≤ 1 := by
            intro j hj ω; rcases hY01 j hj ω with h | h <;> rw [h] <;> norm_num
          have intY : ∀ j < t, Integrable (Y j) P := fun j hj =>
            hbdd _ (hYm j hj) 1 (fun ω => by rw [abs_le]; constructor <;> linarith [hYb j hj ω])
          have intp : ∀ j < t, Integrable (p j) P := fun j hj =>
            hbdd _ ((hpG j hj).mono hGle le_rfl) 1
              (fun ω => by rw [abs_le]; constructor <;> linarith [hp01 j hj ω])
          have hGH : ∀ j, external t x ρ ≤ external t x ρ ⊔ pastPredictions j lam :=
            fun j => le_sup_left
          have hPH : ∀ j, pastPredictions j lam ≤ external t x ρ ⊔ pastPredictions j lam :=
            fun j => le_sup_right
          have hK1 : ∀ j < t, P[Y j | external t x ρ ⊔ pastPredictions j lam] =ᵐ[P] p j := by
            intro j hj
            have hρH : StronglyMeasurable[external t x ρ ⊔ pastPredictions j lam] (ρ j) :=
              ((hρG j hj).mono (hGH j) le_rfl).stronglyMeasurable
            have hcH : StronglyMeasurable[external t x ρ ⊔ pastPredictions j lam]
                (fun ω => 1 - 2 * ρ j ω) :=
              (show Measurable[external t x ρ ⊔ pastPredictions j lam] (fun ω => 1 - 2 * ρ j ω) from
                (measurable_const.sub (measurable_const.mul (hρG j hj))).mono (hGH j)
                le_rfl).stronglyMeasurable
            have hint_ρ : Integrable (ρ j) P := hbdd _ (hρm j hj) 1
              (fun ω => by rcases hρb j hj ω with h | h <;> simp [h])
            have hint_lam : Integrable (lam j) P := hbdd _ (hlamm j hj) 1
              (fun ω => by rcases hlamb j hj ω with h | h <;> simp [h])
            have hint_prod : Integrable ((fun ω => 1 - 2 * ρ j ω) * lam j) P :=
              hbdd _ ((measurable_const.sub (measurable_const.mul (hρm j hj))).mul (hlamm j hj)) 1
                (fun ω => by
                  rcases hlamb j hj ω with h | h <;> rcases hρb j hj ω with h' | h' <;>
                    simp [h, h'] <;> norm_num)
            rw [hYeq j hj]
            have e1 := condExp_add hint_ρ hint_prod (external t x ρ ⊔ pastPredictions j lam)
            rw [condExp_of_stronglyMeasurable (hHle j hj.le) hρH hint_ρ] at e1
            have e2 := condExp_mul_of_stronglyMeasurable_left
              (m := external t x ρ ⊔ pastPredictions j lam) (μ := P) hcH hint_prod hint_lam
            have e3 := hind j hj
            filter_upwards [e1, e2, e3] with ω h1 h2 h3
            rw [h1, Pi.add_apply, h2, Pi.mul_apply, h3, hpdef]
          obtain ⟨Z, hZdef⟩ : ∃ Z : ℕ → Ω → ℝ,
              Z = fun k ω => ∏ j ∈ Finset.range k, (1 + A ω * Y j ω) := ⟨_, rfl⟩
          have hZm : ∀ k ≤ t, Measurable[external t x ρ ⊔ pastPredictions k lam] (Z k) := by
            intro k hk
            rw [hZdef]
            refine Finset.measurable_prod _ (fun j hj => ?_)
            have hjk : j < k := Finset.mem_range.1 hj
            have hY' : Measurable[external t x ρ ⊔ pastPredictions k lam] (Y j) := by
              rw [hYdef]
              have hd : Measurable[external t x ρ ⊔ pastPredictions k lam] (fun ω => lam j ω - ρ j ω) :=
                ((hlamP k j hjk).mono (hPH k) le_rfl).sub ((hρG j (by omega)).mono (hGH k) le_rfl)
              exact continuous_abs.measurable.comp hd
            exact measurable_const.add ((hAG.mono (hGH k) le_rfl).mul hY')
          have hZb : ∀ k ≤ t, ∀ ω, 0 ≤ Z k ω ∧ Z k ω ≤ 2 ^ k := by
            intro k hk ω
            rw [hZdef]
            have h1 : ∀ j ∈ Finset.range k, 0 ≤ 1 + A ω * Y j ω := by
              intro j hj
              have := hYb j (by have := Finset.mem_range.1 hj; omega) ω
              nlinarith [hA01 ω]
            refine ⟨Finset.prod_nonneg h1, ?_⟩
            calc ∏ j ∈ Finset.range k, (1 + A ω * Y j ω) ≤ ∏ j ∈ Finset.range k, (2 : ℝ) := by
                  apply Finset.prod_le_prod h1
                  intro j hj
                  have := hYb j (by have := Finset.mem_range.1 hj; omega) ω
                  nlinarith [hA01 ω]
              _ = 2 ^ k := by simp
          have hZint : ∀ k ≤ t, Integrable (Z k) P := fun k hk =>
            hbdd _ ((hZm k hk).mono (hHle k hk) le_rfl) (2 ^ k)
              (fun ω => by rw [abs_of_nonneg (hZb k hk ω).1]; exact (hZb k hk ω).2)
          have hZsucc : ∀ k, Z (k + 1) = Z k * (fun ω => 1 + A ω * Y k ω) := by
            intro k; funext ω; simp [hZdef, Finset.prod_range_succ]
          have hK2 : ∀ k ≤ t, P[Z k | external t x ρ] =ᵐ[P]
              fun ω => ∏ j ∈ Finset.range k, (1 + A ω * p j ω) := by
            intro k
            induction k with
            | zero =>
              intro _
              have : Z 0 = fun _ => (1 : ℝ) := by funext ω; simp [hZdef]
              rw [this, condExp_const hGle]
              exact Filter.Eventually.of_forall (fun ω => by simp)
            | succ k ih =>
              intro hk
              have hkt : k < t := by omega
              have intAY : Integrable (A * Y k) P :=
                hbdd _ ((hAG.mono hGle le_rfl).mul (hYm k hkt)) 1 (fun ω => by
                  rw [Pi.mul_apply, abs_mul, abs_of_nonneg (hA01 ω).1, abs_of_nonneg (hYb k hkt ω).1]
                  nlinarith [hA01 ω, hYb k hkt ω])
              have int1AY : Integrable (fun ω => 1 + A ω * Y k ω) P :=
                (integrable_const 1).add intAY
              have i1 := (condExp_condExp_of_le (μ := P) (f := Z (k + 1)) (hGH k) (hHle k hkt.le)).symm
              have i2 : P[Z (k + 1) | external t x ρ ⊔ pastPredictions k lam] =ᵐ[P]
                  Z k * P[fun ω => 1 + A ω * Y k ω | external t x ρ ⊔ pastPredictions k lam] := by
                rw [hZsucc]
                refine condExp_mul_of_stronglyMeasurable_left (hZm k hkt.le).stronglyMeasurable ?_ int1AY
                rw [← hZsucc]; exact hZint (k + 1) hk
              have i3 : P[fun ω => 1 + A ω * Y k ω | external t x ρ ⊔ pastPredictions k lam] =ᵐ[P]
                  fun ω => 1 + A ω * p k ω := by
                have : (fun ω => 1 + A ω * Y k ω) = (fun _ => (1 : ℝ)) + A * Y k := rfl
                rw [this]
                have e1 := condExp_add (integrable_const (1 : ℝ)) intAY
                  (external t x ρ ⊔ pastPredictions k lam)
                rw [condExp_const (hHle k hkt.le)] at e1
                have e2 := condExp_mul_of_stronglyMeasurable_left
                  (m := external t x ρ ⊔ pastPredictions k lam) (μ := P)
                  (hAG.mono (hGH k) le_rfl).stronglyMeasurable intAY (intY k hkt)
                filter_upwards [e1, e2, hK1 k hkt] with ω h1 h2 h3
                rw [h1, Pi.add_apply, h2, Pi.mul_apply, h3]
              have i4 : P[Z (k + 1) | external t x ρ ⊔ pastPredictions k lam] =ᵐ[P]
                  (fun ω => 1 + A ω * p k ω) * Z k := by
                filter_upwards [i2, i3] with ω h2 h3
                rw [h2, Pi.mul_apply, h3, Pi.mul_apply, mul_comm]
              have i5 := condExp_congr_ae (m := external t x ρ) i4
              have hfm : Measurable[external t x ρ] (fun ω => 1 + A ω * p k ω) :=
                measurable_const.add (hAG.mul (hpG k hkt))
              have intf : Integrable ((fun ω => 1 + A ω * p k ω) * Z k) P :=
                hbdd _ ((hfm.mono hGle le_rfl).mul ((hZm k hkt.le).mono (hHle k hkt.le) le_rfl))
                  (2 * 2 ^ k) (fun ω => by
                    have hz := hZb k hkt.le ω
                    have hp := hp01 k hkt ω
                    have ha' := hA01 ω
                    rw [Pi.mul_apply, abs_of_nonneg (mul_nonneg (by nlinarith) hz.1)]
                    have : 1 + A ω * p k ω ≤ 2 := by nlinarith
                    nlinarith)
              have i6 := condExp_mul_of_stronglyMeasurable_left (m := external t x ρ) (μ := P)
                hfm.stronglyMeasurable intf (hZint k hkt.le)
              filter_upwards [i1, i5, i6, ih hkt.le] with ω h1 h5 h6 h7
              rw [h1, h5, h6, Pi.mul_apply, h7, Finset.prod_range_succ, mul_comm]
          have hK3 : P[WeightedMajority.Randomized.mistakes t lam ρ | external t x ρ] =ᵐ[P]
              fun ω => ∑ j ∈ Finset.range t, p j ω := by
            have hM : WeightedMajority.Randomized.mistakes t lam ρ = ∑ j ∈ Finset.range t, Y j := by
              funext ω; simp [WeightedMajority.Randomized.mistakes, hYdef, Finset.sum_apply]
            rw [hM]
            have e1 := condExp_finsetSum (μ := P) (s := Finset.range t) (f := Y)
              (fun j hj => intY j (Finset.mem_range.1 hj)) (external t x ρ)
            have e2 : ∀ j < t, P[Y j | external t x ρ] =ᵐ[P] p j := by
              intro j hj
              have f1 := (condExp_condExp_of_le (μ := P) (f := Y j) (hGH j) (hHle j hj.le)).symm
              have f2 := condExp_congr_ae (m := external t x ρ) (hK1 j hj)
              rw [condExp_of_stronglyMeasurable hGle (hpG j hj).stronglyMeasurable (intp j hj)] at f2
              exact f1.trans f2
            have e3 : ∀ᵐ ω ∂P, ∀ j, j < t → P[Y j | external t x ρ] ω = p j ω := by
              rw [ae_all_iff]; intro j
              by_cases hj : j < t
              · filter_upwards [e2 j hj] with ω h _
                exact h
              · exact Filter.Eventually.of_forall (fun ω h => absurd h hj)
            filter_upwards [e1, e3] with ω h1 h3
            rw [h1, Finset.sum_apply]
            exact Finset.sum_congr rfl (fun j hj => h3 j (Finset.mem_range.1 hj))
          have hlog : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u + u ^ 2 / 3 ≤ (1 + u) * Real.log (1 + u) := by
            intro u hu0 hu1
            obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 * u / (2 + u) := ⟨_, rfl⟩
            have hy0 : 0 ≤ y := by rw [hy]; positivity
            have hyu : y * (2 + u) = 2 * u := by rw [hy]; field_simp
            have hy1 : y ≤ 1 := by nlinarith
            have hb := Real.exp_bound (x := y) (by rw [abs_of_nonneg hy0]; exact hy1) (n := 3) (by norm_num)
            have hexp : Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 * (2 / 9) := by
              have h := (abs_le.1 hb).2
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
                abs_of_nonneg hy0] at h
              norm_num at h
              linarith
            have key : (1 + u - (1 + y + y ^ 2 / 2 + y ^ 3 * (2 / 9))) * (2 - y)
                = y ^ 3 / 18 + 2 * y ^ 4 / 9 := by linear_combination (-1 : ℝ) * hyu
            have hT : 1 + y + y ^ 2 / 2 + y ^ 3 * (2 / 9) ≤ 1 + u := by
              by_contra hcon
              push_neg at hcon
              have h1 : (1 + u - (1 + y + y ^ 2 / 2 + y ^ 3 * (2 / 9))) * (2 - y) < 0 :=
                mul_neg_of_neg_of_pos (by linarith) (by linarith)
              nlinarith [pow_nonneg hy0 3, pow_nonneg hy0 4]
            have hlog' : y ≤ Real.log (1 + u) := by
              rw [Real.le_log_iff_exp_le (by linarith)]; linarith
            have k2 : ((1 + u) * y - (u + u ^ 2 / 3)) * (2 + u) = u ^ 2 * (1 - u) / 3 := by
              linear_combination (1 + u) * hyu
            have k3 : u + u ^ 2 / 3 ≤ (1 + u) * y := by
              by_contra hcon
              push_neg at hcon
              have : ((1 + u) * y - (u + u ^ 2 / 3)) * (2 + u) < 0 :=
                mul_neg_of_neg_of_pos (by linarith) (by linarith)
              nlinarith [sq_nonneg u]
            calc u + u ^ 2 / 3 ≤ (1 + u) * y := k3
              _ ≤ (1 + u) * Real.log (1 + u) := mul_le_mul_of_nonneg_left hlog' (by linarith)
          -- the Markov bound
          obtain ⟨E, hEdef⟩ : ∃ E : Ω → ℝ, E = fun ω =>
              Real.exp (-(Real.log (1 + A ω)) * ((1 + A ω) * max (b ω) 0)) := ⟨_, rfl⟩
          have hEG : Measurable[external t x ρ] E := by
            rw [hEdef]
            have h1 : Measurable[external t x ρ] (fun ω => 1 + A ω) := measurable_const.add hAG
            exact Real.measurable_exp.comp ((h1.log.neg).mul (h1.mul (hb.max measurable_const)))
          have hE01 : ∀ ω, 0 < E ω ∧ E ω ≤ 1 := by
            intro ω; rw [hEdef]
            refine ⟨Real.exp_pos _, ?_⟩
            rw [Real.exp_le_one_iff]
            have h1 : 0 ≤ Real.log (1 + A ω) := Real.log_nonneg (by linarith [hA01 ω])
            have h2 : 0 ≤ (1 + A ω) * max (b ω) 0 :=
              mul_nonneg (by linarith [hA01 ω]) (le_max_right _ _)
            nlinarith
          have hZexp : ∀ ω, Z t ω = Real.exp (Real.log (1 + A ω) *
              WeightedMajority.Randomized.mistakes t lam ρ ω) := by
            intro ω
            rw [hZdef]
            simp only [WeightedMajority.Randomized.mistakes, Finset.mul_sum, Real.exp_sum]
            refine Finset.prod_congr rfl (fun j hj => ?_)
            have hjt := Finset.mem_range.1 hj
            have hY : Y j ω = |lam j ω - ρ j ω| := by rw [hYdef]
            rcases hY01 j hjt ω with h | h
            · rw [h, ← hY, h]; simp
            · rw [h, ← hY, h, mul_one, mul_one, Real.exp_log (by linarith [hA01 ω])]
          have hb0 : ∀ᵐ ω ∂P, 0 ≤ b ω := by
            filter_upwards [hK3, hmean] with ω h3 hm
            rw [h3] at hm
            exact le_trans (Finset.sum_nonneg (fun j hj => (hp01 j (Finset.mem_range.1 hj) ω).1)) hm
          have hMm : Measurable (WeightedMajority.Randomized.mistakes t lam ρ) := by
            unfold WeightedMajority.Randomized.mistakes
            exact Finset.measurable_sum _ (fun j hj => continuous_abs.measurable.comp
              ((hlamm j (Finset.mem_range.1 hj)).sub (hρm j (Finset.mem_range.1 hj))))
          have hind_int : Integrable (fun z => if WeightedMajority.Randomized.mistakes t lam ρ z >
              (1 + a z) * b z then (1 : ℝ) else 0) P := by
            refine hbdd _ ?_ 1 (fun ω => by split_ifs <;> norm_num)
            refine Measurable.ite ?_ measurable_const measurable_const
            exact measurableSet_lt (((measurable_const.add (ha.mono hGle le_rfl)).mul
              (hb.mono hGle le_rfl))) hMm
          have hEZint : Integrable (E * Z t) P :=
            hbdd _ ((hEG.mono hGle le_rfl).mul ((hZm t le_rfl).mono (hHle t le_rfl) le_rfl)) (2 ^ t)
              (fun ω => by
                have he := hE01 ω
                have hz := hZb t le_rfl ω
                rw [Pi.mul_apply, abs_of_nonneg (mul_nonneg he.1.le hz.1)]
                nlinarith)
          have hle : (fun z => if WeightedMajority.Randomized.mistakes t lam ρ z >
              (1 + a z) * b z then (1 : ℝ) else 0) ≤ᵐ[P] E * Z t := by
            filter_upwards [ha_range, hb0] with ω har hb0'
            have hAa : A ω = a ω := by
              rw [hAdef]; simp only [min_eq_left har.2, max_eq_left har.1.le]
            have hbb : max (b ω) 0 = b ω := max_eq_left hb0'
            have hEω : E ω = Real.exp (-(Real.log (1 + a ω)) * ((1 + a ω) * b ω)) := by
              rw [hEdef]; simp only []; rw [hAa, hbb]
            rw [Pi.mul_apply, hZexp ω, hEω, hAa, ← Real.exp_add]
            have hl0 : 0 ≤ Real.log (1 + a ω) := Real.log_nonneg (by linarith [har.1])
            split_ifs with hc
            · apply Real.one_le_exp
              nlinarith [mul_nonneg hl0 (sub_nonneg.2 hc.le)]
            · positivity
          have hmono := condExp_mono (m := external t x ρ) hind_int hEZint hle
          have hpull := condExp_mul_of_stronglyMeasurable_left (m := external t x ρ) (μ := P)
            hEG.stronglyMeasurable hEZint (hZint t le_rfl)
          filter_upwards [hmono, hpull, hK2 t le_rfl, hK3, hmean, ha_range, hb0] with
            ω h1 h2 h3 h4 h5 har hb0'
          refine le_trans h1 ?_
          rw [h2, Pi.mul_apply, h3]
          rw [h4] at h5
          have hAa : A ω = a ω := by
            rw [hAdef]; simp only [min_eq_left har.2, max_eq_left har.1.le]
          have hbb : max (b ω) 0 = b ω := max_eq_left hb0'
          have hEω : E ω = Real.exp (-(Real.log (1 + a ω)) * ((1 + a ω) * b ω)) := by
            rw [hEdef]; simp only []; rw [hAa, hbb]
          rw [hEω, hAa]
          have hprod : ∏ j ∈ Finset.range t, (1 + a ω * p j ω) ≤ Real.exp (a ω * b ω) := by
            calc ∏ j ∈ Finset.range t, (1 + a ω * p j ω)
                ≤ ∏ j ∈ Finset.range t, Real.exp (a ω * p j ω) := by
                  apply Finset.prod_le_prod
                  · intro j hj
                    have := hp01 j (Finset.mem_range.1 hj) ω
                    nlinarith [har.1]
                  · intro j hj
                    linarith [Real.add_one_le_exp (a ω * p j ω)]
              _ = Real.exp (a ω * ∑ j ∈ Finset.range t, p j ω) := by
                  rw [Finset.mul_sum, Real.exp_sum]
              _ ≤ Real.exp (a ω * b ω) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h5 har.1.le)
          calc Real.exp (-(Real.log (1 + a ω)) * ((1 + a ω) * b ω)) *
                ∏ j ∈ Finset.range t, (1 + a ω * p j ω)
              ≤ Real.exp (-(Real.log (1 + a ω)) * ((1 + a ω) * b ω)) * Real.exp (a ω * b ω) :=
                mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
            _ = Real.exp (-(Real.log (1 + a ω)) * ((1 + a ω) * b ω) + a ω * b ω) :=
                (Real.exp_add _ _).symm
            _ ≤ Real.exp (-(a ω) ^ 2 * b ω / 3) := by
                apply Real.exp_le_exp.2
                nlinarith [mul_le_mul_of_nonneg_right (hlog (a ω) har.1.le har.2) hb0']
