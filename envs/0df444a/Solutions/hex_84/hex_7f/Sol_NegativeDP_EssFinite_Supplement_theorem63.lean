-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem63
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:35.538798+00:00
-- url     : https://prove2.me/submissions/3ae09d52-5224-4e8e-819e-cc02b12c36a5

import Mathlib
import Definitions.hex_04.hex_f9.Def_DiscountedDP_Stationary_Model
import Definitions.hex_6d.hex_4d.Def_DiscountedDP_Stationary_Return
import Definitions.hex_8f.hex_c7.Def_DiscountedDP_Stationary_Operators
import Definitions.hex_65.hex_fd.Def_NegativeDP_EssFinite_Supplement_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan Problem I T Ta U optReturn IsOptimal IsBM supNorm stationary IsGenerated IsGeneratedPlan)

open NegativeDP
open NegativeDP.EssFinite
open NegativeDP.EssFinite.Supplement

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

/-- Theorem 6.3 (p. 883), discounted case: for `π ∈ G(π̂)`, any `N` and `ε > 0` there is an
`N`-stationary `π* ∈ G(π̂)` with `I(π*) ≥ I(π) − ε`. The negative case is the published
`NegativeDP.OptEq.theorem63`. -/
theorem solution (P : Problem S A) (πhat π : MarkovPlan S A) (hπ : IsGeneratedPlan πhat π)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ πstar : MarkovPlan S A, IsGeneratedPlan πhat πstar ∧ IsNStationary πstar N ∧
      ∀ s, I P π.toPlan s - ε ≤ I P πstar.toPlan s := by
        classical
        have := P.q_markov
        obtain ⟨C, hC⟩ := P.r_bounded
        have hβ0 := P.β_nonneg
        have hβ1 := P.β_lt_one
        have hrm := P.r_measurable
        have hC0 : 0 ≤ C := by
          obtain ⟨s⟩ := ‹Nonempty S›
          obtain ⟨a⟩ := ‹Nonempty A›
          exact (abs_nonneg _).trans (hC (s, a, s))
        -- integrability of the integrand
        have hint : ∀ (u : S → ℝ), IsBM u → ∀ (g : S → S × A × S), Measurable g → ∀ (hg2 : ∀ t, (g t).2.2 = t)
            (μ : Measure S) [IsProbabilityMeasure μ], Integrable (fun t => P.r (g t) + P.β * u t) μ := by
          intro u hu g hg _ μ _
          obtain ⟨hum, D, hD⟩ := hu
          refine Integrable.of_bound (C := C + P.β * D) ?_ ?_
          · exact ((hrm.comp hg).add (hum.const_mul _)).aestronglyMeasurable
          · refine Eventually.of_forall fun t => ?_
            rw [Real.norm_eq_abs]
            refine (abs_add_le _ _).trans ?_
            refine add_le_add (hC _) ?_
            rw [abs_mul, abs_of_nonneg hβ0]
            exact mul_le_mul_of_nonneg_left (hD t) hβ0
        have hTbd : ∀ (f : {g : S → A // Measurable g}) (u : S → ℝ) (D : ℝ), Measurable u →
            (∀ s, |u s| ≤ D) → ∀ s, |T P f u s| ≤ C + P.β * D := by
          intro f u D hum hD s
          have h := norm_integral_le_of_norm_le_const (μ := P.q (s, f.1 s))
            (f := fun s' => P.r (s, f.1 s, s') + P.β * u s') (C := C + P.β * D) (Eventually.of_forall (by
              intro t
              rw [Real.norm_eq_abs]
              refine (abs_add_le _ _).trans ?_
              refine add_le_add (hC _) ?_
              rw [abs_mul, abs_of_nonneg hβ0]
              exact mul_le_mul_of_nonneg_left (hD t) hβ0))
          simpa [T, Real.norm_eq_abs] using h
        have hTm : ∀ (f : {g : S → A // Measurable g}) (u : S → ℝ), Measurable u →
            Measurable (T P f u) := by
          intro f u hum
          have hfm := f.2
          have h1 : Measurable (fun s : S => (s, f.1 s)) := measurable_id.prodMk hfm
          have h2 : StronglyMeasurable (Function.uncurry (fun (s : S) (s' : S) => P.r (s, f.1 s, s') + P.β * u s')) := by
            apply Measurable.stronglyMeasurable
            have : Measurable (fun p : S × S => P.r (p.1, f.1 p.1, p.2) + P.β * u p.2) := by
              refine (hrm.comp ?_).add ((hum.comp measurable_snd).const_mul _)
              exact measurable_fst.prodMk ((hfm.comp measurable_fst).prodMk measurable_snd)
            exact this
          have h3 := StronglyMeasurable.integral_kernel_prod_right (κ := P.q.comap _ h1) h2
          exact h3.measurable
        have hTlip : ∀ (f : {g : S → A // Measurable g}) (u v : S → ℝ) (c : ℝ), IsBM u → IsBM v →
            (∀ s, u s ≤ v s + c) → ∀ s, T P f u s ≤ T P f v s + P.β * c := by
          intro f u v c hu hv h s
          have hg : Measurable (fun t : S => (s, f.1 s, t)) := by fun_prop
          have i1 := hint u hu _ hg (fun _ => rfl) (P.q (s, f.1 s))
          have i2 := hint v hv _ hg (fun _ => rfl) (P.q (s, f.1 s))
          have : T P f v s + P.β * c = ∫ s', (P.r (s, f.1 s, s') + P.β * v s') + P.β * c ∂P.q (s, f.1 s) := by
            rw [integral_add i2 (integrable_const _)]
            simp [T]
          rw [this]
          refine integral_mono i1 (i2.add (integrable_const _)) ?_
          intro t
          have := mul_le_mul_of_nonneg_left (h t) hβ0
          simp only
          linarith
        have hbdd : ∀ (u : S → ℝ), IsBM u → ∀ s, BddAbove (Set.range fun n => T P (πhat n) u s) := by
          rintro u ⟨hum, D, hD⟩ s
          refine ⟨C + P.β * D, ?_⟩
          rintro _ ⟨n, rfl⟩
          exact (abs_le.1 (hTbd _ u D hum hD s)).2
        have hUlip : ∀ (u v : S → ℝ) (c : ℝ), IsBM u → IsBM v →
            (∀ s, u s ≤ v s + c) → ∀ s, U P πhat u s ≤ U P πhat v s + P.β * c := by
          intro u v c hu hv h s
          refine ciSup_le fun n => ?_
          exact (hTlip (πhat n) u v c hu hv h s).trans
            (add_le_add_left (le_ciSup (hbdd v hv s) n) _)
        have hUbm : ∀ (u : S → ℝ), IsBM u → IsBM (U P πhat u) := by
          intro u hu
          obtain ⟨hum, D, hD⟩ := hu
          refine ⟨?_, C + P.β * D, ?_⟩
          · exact Measurable.iSup fun n => hTm (πhat n) u hum
          · intro s
            refine abs_le.2 ⟨?_, ?_⟩
            · exact (abs_le.1 (hTbd (πhat 0) u D hum hD s)).1.trans
                (le_ciSup (hbdd u ⟨hum, D, hD⟩ s) 0)
            · exact ciSup_le fun n => (abs_le.1 (hTbd _ u D hum hD s)).2
        -- value iteration
        let w : ℕ → S → ℝ := fun k => (U P πhat)^[k] (fun _ => 0)
        have hw0 : w 0 = fun _ => 0 := rfl
        have hwS : ∀ k, w (k+1) = U P πhat (w k) := fun k => Function.iterate_succ_apply' _ _ _
        have hwbm : ∀ k, IsBM (w k) := by
          intro k
          induction k with
          | zero => exact ⟨measurable_const, 0, fun s => by simp [hw0]⟩
          | succ k ih => rw [hwS]; exact hUbm _ ih
        have hw1 : ∀ s, |w 1 s| ≤ C := by
          intro s
          have hz : ∀ s : S, |(fun _ : S => (0:ℝ)) s| ≤ 0 := by simp
          have hb : ∀ n, |T P (πhat n) (w 0) s| ≤ C := fun n => by
            simpa using hTbd (πhat n) (w 0) 0 (hwbm 0).1 hz s
          have e : w 1 s = U P πhat (w 0) s := by rw [← hwS]
          rw [e]
          refine abs_le.2 ⟨?_, ?_⟩
          · exact (abs_le.1 (hb 0)).1.trans (le_ciSup (hbdd _ (hwbm 0) s) 0)
          · exact ciSup_le fun n => (abs_le.1 (hb n)).2
        have hwd : ∀ k s, w (k+1) s ≤ w k s + P.β ^ k * C ∧ w k s ≤ w (k+1) s + P.β ^ k * C := by
          intro k
          induction k with
          | zero =>
            intro s
            have := abs_le.1 (hw1 s)
            simp only [hw0, zero_add, pow_zero, one_mul]
            constructor <;> linarith [this.1, this.2]
          | succ k ih =>
            intro s
            have h1 := hUlip _ _ _ (hwbm (k+1)) (hwbm k) (fun s => (ih s).1) s
            have h2 := hUlip _ _ _ (hwbm k) (hwbm (k+1)) (fun s => (ih s).2) s
            rw [← hwS, ← hwS] at h1 h2
            rw [pow_succ']
            constructor <;> linarith
        have h1β : 0 < 1 - P.β := by linarith
        obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ 3 * δ / (1 - P.β) = ε :=
          ⟨ε * (1 - P.β) / 3, by positivity, by field_simp⟩
        obtain ⟨k, hk⟩ : ∃ k : ℕ, P.β ^ k * C ≤ δ := by
          have : Tendsto (fun k : ℕ => P.β ^ k * C) atTop (𝓝 (0 * C)) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const C
          rw [zero_mul] at this
          exact ((this.eventually_lt_const hδ).exists).imp fun _ h => h.le
        obtain ⟨u, hu, hUu1, hUu2⟩ : ∃ u : S → ℝ, IsBM u ∧ (∀ s, U P πhat u s ≤ u s + δ) ∧
            (∀ s, u s ≤ U P πhat u s + δ) := by
          refine ⟨w k, hwbm k, fun s => ?_, fun s => ?_⟩
          · rw [← hwS]; linarith [(hwd k s).1]
          · rw [← hwS]; linarith [(hwd k s).2]
        -- selection
        have hex : ∀ s, ∃ n, U P πhat u s - δ ≤ T P (πhat n) u s := by
          intro s
          obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (f := fun n => T P (πhat n) u s)
            (show U P πhat u s - δ < ⨆ n, T P (πhat n) u s from by
              change U P πhat u s - δ < U P πhat u s; linarith)
          exact ⟨n, hn.le⟩
        let M : S → ℕ := fun s => Nat.find (hex s)
        have hMm : Measurable M := by
          apply measurable_find
          intro n
          exact measurableSet_le ((hUbm u hu).1.sub_const _) (hTm _ u hu.1)
        have hMs : ∀ s, U P πhat u s - δ ≤ T P (πhat (M s)) u s := fun s => Nat.find_spec (hex s)
        have hfm : Measurable (fun s => (πhat (M s)).1 s) := by
          have h : Measurable (fun p : ℕ × S => (πhat p.1).1 p.2) :=
            measurable_from_prod_countable_right fun n => (πhat n).2
          exact h.comp (hMm.prodMk measurable_id)
        let f : {g : S → A // Measurable g} := ⟨fun s => (πhat (M s)).1 s, hfm⟩
        have hfT : ∀ s, u s - 2 * δ ≤ T P f u s := by
          intro s
          have e : T P f u s = T P (πhat (M s)) u s := rfl
          rw [e]
          linarith [hMs s, hUu2 s]
        have hπT : ∀ n s, T P (π n) u s ≤ u s + δ := by
          intro n s
          obtain ⟨pieces, -, -, hun, hp⟩ := hπ n
          have hs : s ∈ ⋃ n, pieces n := by rw [hun]; trivial
          obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hs
          have e : T P (π n) u s = T P (πhat m) u s := by
            unfold T
            rw [hp m s hm]
          rw [e]
          exact (le_ciSup (hbdd u hu s) m).trans (hUu1 s)
        obtain ⟨hum, D, hD⟩ := hu
        -- laws
        have hprob : ∀ (σ : MarkovPlan S A) (s : S) (n : ℕ),
            IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P σ.toPlan s n) := by
          intro σ s n
          induction n with
          | zero => exact (Measure.dirac.isProbabilityMeasure : IsProbabilityMeasure
              (Measure.dirac (((fun i : Fin 0 => Fin.elim0 i), s) : Hist S A 0)))
          | succ n ih =>
            have := ih
            have := σ.toPlan.κ_markov n
            have : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
              unfold DiscountedDP.Stationary.nextKernel; infer_instance
            unfold DiscountedDP.Stationary.historyLaw
            apply Measure.isProbabilityMeasure_map
            apply Measurable.aemeasurable
            fun_prop
        have hsnd : ∀ n, Measurable (fun h : Hist S A n => h.2) := fun n => measurable_snd
        have hstep : ∀ (σ : MarkovPlan S A) (s : S) (n : ℕ),
            DiscountedDP.Stationary.stageReward P σ.toPlan s n +
              P.β * ∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P σ.toPlan s (n+1) =
            ∫ h, T P (σ n) u h.2 ∂DiscountedDP.Stationary.historyLaw P σ.toPlan s n := by
          intro σ s n
          have := hprob σ s n
          have := σ.toPlan.κ_markov n
          have : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
            unfold DiscountedDP.Stationary.nextKernel; infer_instance
          have e1 : ∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P σ.toPlan s (n+1) =
              ∫ x, u x.2 ∂DiscountedDP.Stationary.stageLaw P σ.toPlan s n := by
            have hg : Measurable (fun x : (Hist S A n × A) × S =>
                (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S × A) (Fin.last n)).symm
                  ((x.1.1.2, x.1.2), x.1.1.1), x.2) : Hist S A (n+1))) := by
              refine Measurable.prodMk ?_ measurable_snd
              refine (MeasurableEquiv.measurable _).comp ?_
              exact ((((hsnd n).comp (measurable_fst.comp measurable_fst))).prodMk
                (measurable_snd.comp measurable_fst)).prodMk
                (measurable_fst.comp (measurable_fst.comp measurable_fst))
            exact integral_map (μ := DiscountedDP.Stationary.stageLaw P σ.toPlan s n) hg.aemeasurable
              (f := fun h : Hist S A (n+1) => u h.2) (hum.comp (hsnd (n+1))).aestronglyMeasurable
          have hstage : DiscountedDP.Stationary.stageLaw P σ.toPlan s n =
            ((DiscountedDP.Stationary.historyLaw P σ.toPlan s n).compProd (σ.toPlan.κ n)).compProd
              (DiscountedDP.Stationary.nextKernel P n) := rfl
          have : IsProbabilityMeasure (DiscountedDP.Stationary.stageLaw P σ.toPlan s n) := by
            rw [hstage]; infer_instance
          have hrmm : Measurable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2)) := by
            refine hrm.comp ?_
            exact (((hsnd n).comp (measurable_fst.comp measurable_fst))).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
          have humm : Measurable (fun x : (Hist S A n × A) × S => u x.2) := hum.comp measurable_snd
          have i1 : Integrable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2))
              (DiscountedDP.Stationary.stageLaw P σ.toPlan s n) :=
            Integrable.of_bound (C := C) hrmm.aestronglyMeasurable (Eventually.of_forall fun x => hC _)
          have i2 : Integrable (fun x : (Hist S A n × A) × S => u x.2)
              (DiscountedDP.Stationary.stageLaw P σ.toPlan s n) :=
            Integrable.of_bound (C := D) humm.aestronglyMeasurable (Eventually.of_forall fun x => hD _)
          have i3 : Integrable (fun x : (Hist S A n × A) × S =>
              P.r (x.1.1.2, x.1.2, x.2) + P.β * u x.2)
              (DiscountedDP.Stationary.stageLaw P σ.toPlan s n) := i1.add (i2.const_mul _)
          rw [e1]
          unfold DiscountedDP.Stationary.stageReward
          rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
          rw [hstage] at i3 ⊢
          have i4 : Integrable (fun p : Hist S A n × A => ∫ t, (P.r (p.1.2, p.2, t) + P.β * u t)
              ∂DiscountedDP.Stationary.nextKernel P n p)
              ((DiscountedDP.Stationary.historyLaw P σ.toPlan s n).compProd (σ.toPlan.κ n)) :=
            Integrable.integral_compProd (κ := Kernel.const Unit
              ((DiscountedDP.Stationary.historyLaw P σ.toPlan s n).compProd (σ.toPlan.κ n)))
              (η := Kernel.prodMkLeft Unit (DiscountedDP.Stationary.nextKernel P n)) (a := ()) i3
          rw [Measure.integral_compProd i3, Measure.integral_compProd i4]
          refine integral_congr_ae (Eventually.of_forall fun h => ?_)
          have hκ : σ.toPlan.κ n h = Measure.dirac ((σ n).1 h.2) := by
            simp only [MarkovPlan.toPlan]
            rw [Kernel.deterministic_apply]
          have hnk : ∀ a, DiscountedDP.Stationary.nextKernel P n (h, a) = P.q (h.2, a) := by
            intro a
            unfold DiscountedDP.Stationary.nextKernel
            rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
          simp only [hκ, hnk]
          rw [integral_dirac']
          · rfl
          · have h2 : StronglyMeasurable (Function.uncurry (fun (a : A) (s' : S) => P.r (h.2, a, s') + P.β * u s')) := by
              apply Measurable.stronglyMeasurable
              have : Measurable (fun p : A × S => P.r (h.2, p.1, p.2) + P.β * u p.2) := by
                refine (hrm.comp ?_).add ((hum.comp measurable_snd).const_mul _)
                exact measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
              exact this
            exact StronglyMeasurable.integral_kernel_prod_right
              (κ := P.q.comap (fun a => (h.2, a)) (measurable_const.prodMk measurable_id)) h2
        have hW0 : ∀ (σ : MarkovPlan S A) (s : S),
            ∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P σ.toPlan s 0 = u s := by
          intro σ s
          exact integral_dirac' (fun h : Hist S A 0 => u h.2)
            (((fun i : Fin 0 => Fin.elim0 i), s) : Hist S A 0) (hum.comp (hsnd 0)).stronglyMeasurable
        have huint : ∀ (σ : MarkovPlan S A) (s : S) (n : ℕ), Integrable (fun h : Hist S A n => u h.2)
            (DiscountedDP.Stationary.historyLaw P σ.toPlan s n) := by
          intro σ s n
          have := hprob σ s n
          exact Integrable.of_bound (C := D) (hum.comp (hsnd n)).aestronglyMeasurable
            (Eventually.of_forall fun x => hD _)
        have hTint : ∀ (σ : MarkovPlan S A) (s : S) (n : ℕ),
            Integrable (fun h : Hist S A n => T P (σ n) u h.2)
            (DiscountedDP.Stationary.historyLaw P σ.toPlan s n) := by
          intro σ s n
          have := hprob σ s n
          exact Integrable.of_bound (C := C + P.β * D) ((hTm (σ n) u hum).comp (hsnd n)).aestronglyMeasurable
            (Eventually.of_forall fun x => hTbd _ u D hum hD _)
        have hWb : ∀ (σ : MarkovPlan S A) (s : S) (n : ℕ),
            |∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P σ.toPlan s n| ≤ D := by
          intro σ s n
          have := hprob σ s n
          have h := norm_integral_le_of_norm_le_const
            (μ := DiscountedDP.Stationary.historyLaw P σ.toPlan s n)
            (f := fun h => u h.2) (C := D) (Eventually.of_forall (fun t => hD _))
          simpa [Real.norm_eq_abs] using h
        have hRb : ∀ (σ : MarkovPlan S A) (s : S) (n : ℕ),
            |DiscountedDP.Stationary.stageReward P σ.toPlan s n| ≤ C := by
          intro σ s n
          have := hprob σ s n
          have := σ.toPlan.κ_markov n
          have : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
            unfold DiscountedDP.Stationary.nextKernel; infer_instance
          have : IsProbabilityMeasure (DiscountedDP.Stationary.stageLaw P σ.toPlan s n) := by
            unfold DiscountedDP.Stationary.stageLaw; infer_instance
          have h := norm_integral_le_of_norm_le_const
            (μ := DiscountedDP.Stationary.stageLaw P σ.toPlan s n)
            (f := fun x => P.r (x.1.1.2, x.1.2, x.2)) (C := C) (Eventually.of_forall (fun t => hC _))
          simpa [Real.norm_eq_abs, DiscountedDP.Stationary.stageReward] using h
        have hsum : ∀ (σ : MarkovPlan S A) (s : S),
            Tendsto (fun m => ∑ n ∈ Finset.range m, P.β ^ n *
              DiscountedDP.Stationary.stageReward P σ.toPlan s n) atTop (𝓝 (I P σ.toPlan s)) := by
          intro σ s
          have : Summable (fun n => P.β ^ n * DiscountedDP.Stationary.stageReward P σ.toPlan s n) := by
            refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right C) ?_
            intro n
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 n)]
            exact mul_le_mul_of_nonneg_left (hRb σ s n) (pow_nonneg hβ0 n)
          exact this.hasSum.tendsto_sum_nat
        have hβm : ∀ (σ : MarkovPlan S A) (s : S), Tendsto (fun m : ℕ => P.β ^ m *
            ∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P σ.toPlan s m) atTop (𝓝 0) := by
          intro σ s
          have h0 : Tendsto (fun m : ℕ => P.β ^ m * D) atTop (𝓝 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const D
          refine squeeze_zero_norm (fun m => ?_) h0
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 m)]
          exact mul_le_mul_of_nonneg_left (hWb σ s m) (pow_nonneg hβ0 m)
        have hgeo : ∀ c : ℝ, Tendsto (fun m => ∑ n ∈ Finset.range m, P.β ^ n * c) atTop
            (𝓝 (c / (1 - P.β))) := by
          intro c
          have := ((hasSum_geometric_of_lt_one hβ0 hβ1).mul_right c).tendsto_sum_nat
          rwa [inv_mul_eq_div] at this
        have hup : ∀ s, I P π.toPlan s ≤ u s + δ / (1 - P.β) := by
          intro s
          have key : ∀ m, (∑ n ∈ Finset.range m, P.β ^ n *
              DiscountedDP.Stationary.stageReward P π.toPlan s n) +
              P.β ^ m * ∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P π.toPlan s m ≤
              u s + ∑ n ∈ Finset.range m, P.β ^ n * δ := by
            intro m
            induction m with
            | zero => simp [hW0]
            | succ m ih =>
              have := hprob π s m
              rw [Finset.sum_range_succ, Finset.sum_range_succ]
              have h1 : ∫ h, T P (π m) u h.2 ∂DiscountedDP.Stationary.historyLaw P π.toPlan s m ≤
                  (∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P π.toPlan s m) + δ := by
                have e : (∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P π.toPlan s m) + δ =
                    ∫ h, u h.2 + δ ∂DiscountedDP.Stationary.historyLaw P π.toPlan s m := by
                  rw [integral_add (huint π s m) (integrable_const _)]; simp
                rw [e]
                exact integral_mono (hTint π s m) ((huint π s m).add (integrable_const _))
                  (fun h => hπT m h.2)
              rw [← hstep π s m] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hβ0 m)
              rw [pow_succ]
              linarith
          have l1 := (hsum π s).add (hβm π s)
          have l2 := (hgeo δ).const_add (u s)
          have := le_of_tendsto_of_tendsto' l1 l2 key
          linarith
        have hlo : ∀ s, u s - 2 * δ / (1 - P.β) ≤ I P (stationary f).toPlan s := by
          intro s
          have key : ∀ m, u s - ∑ n ∈ Finset.range m, P.β ^ n * (2 * δ) ≤
              (∑ n ∈ Finset.range m, P.β ^ n *
              DiscountedDP.Stationary.stageReward P (stationary f).toPlan s n) +
              P.β ^ m * ∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P (stationary f).toPlan s m := by
            intro m
            induction m with
            | zero => simp [hW0]
            | succ m ih =>
              have := hprob (stationary f) s m
              rw [Finset.sum_range_succ, Finset.sum_range_succ]
              have h1 : (∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P (stationary f).toPlan s m) - 2 * δ ≤
                  ∫ h, T P (stationary f m) u h.2 ∂DiscountedDP.Stationary.historyLaw P (stationary f).toPlan s m := by
                have e : (∫ h, u h.2 ∂DiscountedDP.Stationary.historyLaw P (stationary f).toPlan s m) - 2 * δ =
                    ∫ h, u h.2 - 2 * δ ∂DiscountedDP.Stationary.historyLaw P (stationary f).toPlan s m := by
                  rw [integral_sub (huint (stationary f) s m) (integrable_const _)]; simp
                rw [e]
                exact integral_mono ((huint (stationary f) s m).sub (integrable_const _)) (hTint (stationary f) s m)
                  (fun h => hfT h.2)
              rw [← hstep (stationary f) s m] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hβ0 m)
              rw [pow_succ]
              linarith
          have l1 := (hsum (stationary f) s).add (hβm (stationary f) s)
          have l2 := (hgeo (2 * δ)).const_sub (u s)
          have := le_of_tendsto_of_tendsto' l2 l1 key
          linarith
        refine ⟨stationary f, fun n => ?_, ⟨f, fun _ _ => rfl⟩, fun s => ?_⟩
        · refine ⟨fun n => M ⁻¹' {n}, fun n => hMm (measurableSet_singleton n), ?_, ?_, ?_⟩
          · intro i j hij
            refine Set.disjoint_left.2 fun x hx hx' => hij ?_
            exact (show M x = i from hx).symm.trans hx'
          · ext x; simp
          · intro n s hs
            have hs' : M s = n := hs
            subst hs'
            rfl
        · have h1 := hup s
          have h2 := hlo s
          have h3 : δ / (1 - P.β) + 2 * δ / (1 - P.β) = ε := by
            rw [← hδε]; ring
          linarith
