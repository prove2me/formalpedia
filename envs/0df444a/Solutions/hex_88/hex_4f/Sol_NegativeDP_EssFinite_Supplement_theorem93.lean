-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem93
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:43.252884+00:00
-- url     : https://prove2.me/submissions/57fe3bbd-fad0-471d-9b08-fe29cbb3530b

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

/-- Theorem 9.3 (p. 888), discounted case: for any policies `σ`, `τ` (randomized, depending on
the whole history) the switching policy `π` (use `σₙ` on `Bₙ = {uₙ > vₙ}` and `τₙ` on its
complement, `uₙ`, `vₙ` the discounted continuation returns of `σ`, `τ`) exists, and
`I(π) ≥ max (I(σ), I(τ))`. The negative case is the published `NegativeDP.Switching.theorem93`. -/
theorem solution (P : Problem S A) (σ τ : Plan (S := S) (A := A)) :
    (∃ π : Plan (S := S) (A := A), Disc.IsSwitch P σ τ π) ∧
    ∀ π : Plan (S := S) (A := A), Disc.IsSwitch P σ τ π →
      ∀ s, max (I P σ s) (I P τ s) ≤ I P π s := by
        classical
        let Q := Disc.lawOnly P
        let K := fun (ρ : Plan (S := S) (A := A)) n => NegativeDP.Switching.stepKernel Q ρ n
        let L := fun (ρ : Plan (S := S) (A := A)) n k => NegativeDP.Switching.contKernel Q ρ n k
        letI : IsMarkovKernel P.q := P.q_markov
        letI : IsMarkovKernel Q.q := Q.q_markov
        have km (ρ : Plan (S := S) (A := A)) (n : ℕ) : IsMarkovKernel (K ρ n) := by
          letI := ρ.κ_markov n
          letI : IsMarkovKernel (NegativeDP.Switching.nextKernel Q n) := by
            unfold NegativeDP.Switching.nextKernel
            infer_instance
          dsimp [K, NegativeDP.Switching.stepKernel]
          apply Kernel.IsMarkovKernel.map
          fun_prop
        letI := km
        have lm (ρ : Plan (S := S) (A := A)) (n k : ℕ) : IsMarkovKernel (L ρ n k) := by
          induction k with
          | zero => exact inferInstanceAs (IsMarkovKernel Kernel.id)
          | succ k ih =>
            change IsMarkovKernel (K ρ (n+k) ∘ₖ L ρ n k)
            letI := ih
            infer_instance
        letI := lm
        have bi {n : ℕ} (μ : Measure (Hist S A n)) [IsProbabilityMeasure μ]
            (f : Hist S A n → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ x, |f x| ≤ C) :
            Integrable f μ ∧ |∫ x, f x ∂μ| ≤ C := by
          constructor
          · exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hb)
          · simpa using
              (norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C) (Eventually.of_forall hb))
        obtain ⟨C, hC⟩ := P.r_bounded
        have C0 : 0 ≤ C := (abs_nonneg (P.r (Classical.choice inferInstance))).trans (hC _)
        have qm (n : ℕ) : IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := by
          unfold DiscountedDP.Stationary.nextKernel
          infer_instance
        letI := qm
        have rm (ρ : Plan (S := S) (A := A)) (n : ℕ) : Measurable (Disc.stepReward P ρ n) := by
          letI := ρ.κ_markov n
          have h : Measurable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2)) :=
            P.r_measurable.comp (by fun_prop)
          have hi := h.stronglyMeasurable.integral_kernel_prod_right' (κ := DiscountedDP.Stationary.nextKernel P n)
          have hn : (fun x : Hist S A n × A => ∫ t, P.r (x.1.2, x.2, t) ∂P.q (x.1.2, x.2)) =
              (fun x : Hist S A n × A => ∫ t, P.r (x.1.2, x.2, t) ∂DiscountedDP.Stationary.nextKernel P n x) := by
            funext x
            simp [DiscountedDP.Stationary.nextKernel, Kernel.comp_deterministic_eq_comap]
          change Measurable (fun h : Hist S A n => ∫ a, ∫ t, P.r (h.2, a, t) ∂P.q (h.2, a) ∂ρ.κ n h)
          change Measurable (fun h : Hist S A n => ∫ a, (fun x : Hist S A n × A => ∫ t, P.r (x.1.2, x.2, t) ∂P.q (x.1.2, x.2)) (h,a) ∂ρ.κ n h)
          rw [hn]
          exact hi.integral_kernel_prod_right'.measurable
        have rb (ρ : Plan (S := S) (A := A)) (n : ℕ) (h : Hist S A n) : |Disc.stepReward P ρ n h| ≤ C := by
          letI := ρ.κ_markov n
          unfold Disc.stepReward
          simpa using (norm_integral_le_of_norm_le_const (μ := ρ.κ n h)
            (f := fun a => ∫ t, P.r (h.2,a,t) ∂P.q (h.2,a))
            (Eventually.of_forall (fun a => by
              simpa using (norm_integral_le_of_norm_le_const (μ := P.q (h.2,a))
                (f := fun t => P.r (h.2,a,t)) (Eventually.of_forall (fun t => hC (h.2,a,t)))))))
        have sh (ρ : Plan (S := S) (A := A)) (k n : ℕ) :
            HEq (L ρ n (k+1)) (L ρ (n+1) k ∘ₖ K ρ n) := by
          induction k generalizing n with
          | zero => simp [L, NegativeDP.Switching.contKernel, K]
          | succ k ih =>
            change HEq (K ρ (n+(k+1)) ∘ₖ L ρ n (k+1))
              ((K ρ (n+1+k) ∘ₖ L ρ (n+1) k) ∘ₖ K ρ n)
            have hc (i j : ℕ) (a : Kernel (Hist S A n) (Hist S A i))
                (b : Kernel (Hist S A n) (Hist S A j)) (e : i=j) (hh : HEq a b) :
                HEq (K ρ i ∘ₖ a) (K ρ j ∘ₖ b) := by
              subst j
              cases hh
              rfl
            exact (hc _ _ _ _ (by omega) (ih n)).trans (heq_of_eq (Kernel.comp_assoc _ _ _).symm)
        let g := fun (ρ : Plan (S := S) (A := A)) n k (h : Hist S A n) =>
          P.β ^ (n+k) * ∫ z, Disc.stepReward P ρ (n+k) z ∂L ρ n k h
        have gm (ρ : Plan (S := S) (A := A)) (n k : ℕ) : Measurable (g ρ n k) := by
          exact measurable_const.mul (rm ρ (n+k)).stronglyMeasurable.integral_kernel.measurable
        have gb (ρ : Plan (S := S) (A := A)) (n k : ℕ) (h : Hist S A n) :
            |g ρ n k h| ≤ C * P.β^(n+k) := by
          dsimp [g]
          rw [abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
          have hh := (bi (L ρ n k h) _ (rm ρ (n+k)) C (rb ρ (n+k))).2
          nlinarith [pow_nonneg P.β_nonneg (n+k)]
        have bs (n : ℕ) : Summable (fun k : ℕ => C * P.β^(n+k)) := by
          simp only [pow_add, ← mul_assoc]
          exact (summable_geometric_of_lt_one P.β_nonneg P.β_lt_one).mul_left _
        have gs (ρ : Plan (S := S) (A := A)) (n : ℕ) (h : Hist S A n) : Summable (fun k => g ρ n k h) :=
          (bs n).of_norm_bounded (by simpa only [Real.norm_eq_abs] using gb ρ n · h)
        have fm (ρ : Plan (S := S) (A := A)) (n : ℕ) : Measurable (Disc.contReturn P ρ n) :=
          Measurable.tsum (gm ρ n)
        let D := fun n : ℕ => C * P.β^n * (1-P.β)⁻¹
        have bsum (n : ℕ) : (∑' k : ℕ, C * P.β^(n+k)) = D n := by
          simp only [pow_add, ← mul_assoc, tsum_mul_left, tsum_geometric_of_lt_one P.β_nonneg P.β_lt_one, D]
        have fb (ρ : Plan (S := S) (A := A)) (n : ℕ) (h : Hist S A n) :
            |Disc.contReturn P ρ n h| ≤ D n := by
          change |∑' k, g ρ n k h| ≤ D n
          rw [← bsum n]
          simpa only [Real.norm_eq_abs] using tsum_of_norm_bounded (bs n).hasSum (f := fun k => g ρ n k h)
            (by simpa only [Real.norm_eq_abs] using gb ρ n · h)
        have gi (ρ : Plan (S := S) (A := A)) (n k : ℕ) (h : Hist S A n) :
            g ρ n (k+1) h = ∫ z, g ρ (n+1) k z ∂K ρ n h := by
          have hc (i j : ℕ) (a : Kernel (Hist S A n) (Hist S A i))
              (b : Kernel (Hist S A n) (Hist S A j)) (e : i=j) (hh : HEq a b) :
              P.β^i * ∫ z, Disc.stepReward P ρ i z ∂a h =
                P.β^j * ∫ z, Disc.stepReward P ρ j z ∂b h := by
            subst j
            cases hh
            rfl
          change P.β^(n+(k+1)) * ∫ z, Disc.stepReward P ρ (n+(k+1)) z ∂L ρ n (k+1) h = _
          rw [hc _ _ _ _ (by omega) (sh ρ k n)]
          rw [Kernel.integral_comp (bi _ _ (rm ρ (n+1+k)) C (rb ρ (n+1+k))).1]
          exact (integral_const_mul _ _).symm
        have fr (ρ : Plan (S := S) (A := A)) (n : ℕ) (h : Hist S A n) :
            Disc.contReturn P ρ n h = P.β^n * Disc.stepReward P ρ n h +
              ∫ z, Disc.contReturn P ρ (n+1) z ∂K ρ n h := by
          have hs : Summable (fun k => ∫ z, ‖g ρ (n+1) k z‖ ∂K ρ n h) := by
            apply (bs (n+1)).of_nonneg_of_le
            · intro k; exact integral_nonneg (fun _ => norm_nonneg _)
            · intro k
              have hi := (bi (K ρ n h) (fun z => |g ρ (n+1) k z|) (gm ρ (n+1) k).abs
                (C * P.β^(n+1+k)) (fun z => by simpa using gb ρ (n+1) k z)).2
              simpa only [Real.norm_eq_abs] using (le_abs_self _).trans hi
          have hi := integral_tsum_of_summable_integral_norm
            (fun k => (bi (K ρ n h) _ (gm ρ (n+1) k) _ (gb ρ (n+1) k)).1) hs
          change (∑' k, g ρ n k h) = _
          rw [(gs ρ n h).tsum_eq_zero_add]
          simp only [g, L, NegativeDP.Switching.contKernel, Kernel.id_apply, integral_dirac, Nat.add_zero]
          change _ + (∑' k, g ρ n (k+1) h) = _
          simp_rw [gi ρ n _ h]
          rw [hi]
          rw [integral_dirac' _ _ (rm ρ n).stronglyMeasurable]
          rfl
        have snm (n : ℕ) : Measurable (fun x : (Hist S A n × A) × S =>
            NegativeDP.Switching.Hist.snoc x.1.1 x.1.2 x.2) := by
          unfold NegativeDP.Switching.Hist.snoc
          fun_prop
        set_option backward.isDefEq.respectTransparency false in
        have ki (ρ : Plan (S := S) (A := A)) (n : ℕ)
            (f : Hist S A (n+1) → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ z, |f z| ≤ B)
            (h : Hist S A n) :
            ∫ z, f z ∂K ρ n h =
              ∫ a, ∫ t, f (NegativeDP.Switching.Hist.snoc h a t) ∂P.q (h.2,a) ∂ρ.κ n h := by
          letI := ρ.κ_markov n
          letI : IsMarkovKernel (NegativeDP.Switching.nextKernel Q n) := by
            unfold NegativeDP.Switching.nextKernel
            infer_instance
          change ∫ z, f z ∂(Kernel.map ((Kernel.id ×ₖ ρ.κ n) ⊗ₖ
            (NegativeDP.Switching.nextKernel Q n).comap Prod.snd measurable_snd)
            (fun x => NegativeDP.Switching.Hist.snoc x.1.1 x.1.2 x.2)) h = _
          rw [Kernel.map_apply _ (snm n), integral_map (snm n).aemeasurable hf.aestronglyMeasurable]
          erw [ProbabilityTheory.integral_compProd (Integrable.of_bound (hf.comp (snm n)).aestronglyMeasurable B
            (Eventually.of_forall (fun x => hb _)))]
          simp only [Kernel.comap_apply, NegativeDP.Switching.nextKernel,
            Kernel.comp_deterministic_eq_comap, Kernel.prod_apply, Kernel.id_apply]
          rw [integral_prod]
          · rw [integral_dirac']
            · rfl
            · have hh : Measurable (fun x : Hist S A n × A =>
                  ∫ t, f (NegativeDP.Switching.Hist.snoc x.1 x.2 t) ∂P.q (x.1.2,x.2)) := by
                exact ((hf.comp (snm n)).stronglyMeasurable.integral_kernel_prod_right'
                  (κ := P.q.comap (fun x : Hist S A n × A => (x.1.2,x.2)) (by fun_prop))).measurable
              exact hh.stronglyMeasurable.integral_prod_right
          · refine Integrable.of_bound ?_ B ?_
            · exact ((hf.comp (snm n)).stronglyMeasurable.integral_kernel_prod_right'
                  (κ := P.q.comap (fun x : Hist S A n × A => (x.1.2,x.2)) (by fun_prop))).aestronglyMeasurable
            · filter_upwards with x
              simpa [Q, Disc.lawOnly] using norm_integral_le_of_norm_le_const (μ := P.q (x.1.2,x.2))
                (f := fun t => f (NegativeDP.Switching.Hist.snoc x.1 x.2 t)) (Eventually.of_forall (fun t => hb _))
        have hp (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
            IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P ρ s n) := by
          induction n with
          | zero =>
            change IsProbabilityMeasure (Measure.dirac (NegativeDP.Switching.Hist.start s))
            infer_instance
          | succ n ih =>
            letI := ih
            letI := ρ.κ_markov n
            unfold DiscountedDP.Stationary.historyLaw
            exact Measure.isProbabilityMeasure_map (snm n).aemeasurable
        letI := hp
        set_option backward.isDefEq.respectTransparency false in
        have hi (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ)
            (f : Hist S A (n+1) → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ z, |f z| ≤ B) :
            ∫ z, f z ∂DiscountedDP.Stationary.historyLaw P ρ s (n+1) =
              ∫ h, ∫ z, f z ∂K ρ n h ∂DiscountedDP.Stationary.historyLaw P ρ s n := by
          letI := ρ.κ_markov n
          change ∫ z, f z ∂Measure.map (fun x => NegativeDP.Switching.Hist.snoc x.1.1 x.1.2 x.2)
            (DiscountedDP.Stationary.historyLaw P ρ s n ⊗ₘ ρ.κ n ⊗ₘ DiscountedDP.Stationary.nextKernel P n) = _
          rw [integral_map (snm n).aemeasurable hf.aestronglyMeasurable]
          erw [Measure.integral_compProd (Integrable.of_bound (hf.comp (snm n)).aestronglyMeasurable B
            (Eventually.of_forall (fun x => hb _)))]
          erw [Measure.integral_compProd]
          · apply integral_congr_ae
            filter_upwards with h
            rw [ki ρ n f hf B hb h]
            simp only [DiscountedDP.Stationary.nextKernel, Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
            rfl
          · refine Integrable.of_bound ?_ B ?_
            · exact ((hf.comp (snm n)).stronglyMeasurable.integral_kernel_prod_right'
                (κ := DiscountedDP.Stationary.nextKernel P n)).aestronglyMeasurable
            · filter_upwards with x
              simpa [DiscountedDP.Stationary.nextKernel, Kernel.comp_deterministic_eq_comap, Kernel.comap_apply] using
                (norm_integral_le_of_norm_le_const (μ := P.q (x.1.2,x.2))
                  (f := fun t => f (NegativeDP.Switching.Hist.snoc x.1 x.2 t)) (Eventually.of_forall (fun t => hb _)))
        set_option backward.isDefEq.respectTransparency false in
        have sr (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ) :
            DiscountedDP.Stationary.stageReward P ρ s n =
              ∫ h, Disc.stepReward P ρ n h ∂DiscountedDP.Stationary.historyLaw P ρ s n := by
          letI := ρ.κ_markov n
          have mr : Measurable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2,x.1.2,x.2)) :=
            P.r_measurable.comp (by fun_prop)
          unfold DiscountedDP.Stationary.stageReward DiscountedDP.Stationary.stageLaw
          erw [Measure.integral_compProd (Integrable.of_bound mr.aestronglyMeasurable C
            (Eventually.of_forall (fun x => hC _)))]
          erw [Measure.integral_compProd]
          · simp [Disc.stepReward, DiscountedDP.Stationary.nextKernel, Kernel.comp_deterministic_eq_comap]
          · refine Integrable.of_bound ?_ C ?_
            · exact (mr.stronglyMeasurable.integral_kernel_prod_right'
                (κ := DiscountedDP.Stationary.nextKernel P n)).aestronglyMeasurable
            · filter_upwards with x
              simpa [DiscountedDP.Stationary.nextKernel, Kernel.comp_deterministic_eq_comap] using
                norm_integral_le_of_norm_le_const (μ := P.q (x.1.2,x.2))
                  (f := fun t => P.r (x.1.2,x.2,t)) (Eventually.of_forall (fun t => hC _))
        have rs (ρ : Plan (S := S) (A := A)) (s : S) :
            Summable (fun n => P.β^n * DiscountedDP.Stationary.stageReward P ρ s n) := by
          apply (bs 0).of_norm_bounded
          intro n
          rw [sr, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg P.β_nonneg _)]
          have hh := (bi (DiscountedDP.Stationary.historyLaw P ρ s n) _ (rm ρ n) C (rb ρ n)).2
          simpa only [Nat.zero_add, mul_comm C] using mul_le_mul_of_nonneg_left hh (pow_nonneg P.β_nonneg n)
        have dl : Tendsto D atTop (𝓝 0) := by
          simpa [D] using ((tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one P.β_nonneg P.β_lt_one)).mul_const ((1-P.β)⁻¹) :
              Tendsto (fun n : ℕ => C * P.β^n * (1-P.β)⁻¹) atTop (𝓝 (C*0*(1-P.β)⁻¹)))
        have lim (ρ : Plan (S := S) (A := A)) (s : S)
            (v : (n : ℕ) → Hist S A n → ℝ) (vm : ∀ n, Measurable (v n))
            (vb : ∀ n h, |v n h| ≤ D n) :
            Tendsto (fun n => (∑ j ∈ Finset.range n, P.β^j * DiscountedDP.Stationary.stageReward P ρ s j) +
              ∫ h, v n h ∂DiscountedDP.Stationary.historyLaw P ρ s n) atTop (𝓝 (I P ρ s)) := by
          have ht : Tendsto (fun n => ∫ h, v n h ∂DiscountedDP.Stationary.historyLaw P ρ s n) atTop (𝓝 0) := by
            apply squeeze_zero_norm _ dl
            intro n
            simpa only [Real.norm_eq_abs] using (bi _ _ (vm n) _ (vb n)).2
          simpa [DiscountedDP.Stationary.I] using (rs ρ s).hasSum.tendsto_sum_nat.add ht
        have adv (ρ : Plan (S := S) (A := A)) (s : S) (n : ℕ)
            (f : Hist S A (n+1) → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ h, |f h| ≤ B) :
            P.β^n * DiscountedDP.Stationary.stageReward P ρ s n +
              ∫ z, f z ∂DiscountedDP.Stationary.historyLaw P ρ s (n+1) =
            ∫ h, (P.β^n * Disc.stepReward P ρ n h + ∫ z, f z ∂K ρ n h)
              ∂DiscountedDP.Stationary.historyLaw P ρ s n := by
          rw [integral_add ((bi _ _ (rm ρ n) C (rb ρ n)).1.const_mul _)
            ((bi _ _ hf.stronglyMeasurable.integral_kernel.measurable B
              (fun h => (bi _ _ hf B hb).2)).1), integral_const_mul, ← sr, ← hi ρ s n f hf B hb]
        have feq (ρ : Plan (S := S) (A := A)) (s : S) :
            Disc.contReturn P ρ 0 (NegativeDP.Switching.Hist.start s) = I P ρ s := by
          have he (n : ℕ) :
              (∑ j ∈ Finset.range n, P.β^j * DiscountedDP.Stationary.stageReward P ρ s j) +
                ∫ h, Disc.contReturn P ρ n h ∂DiscountedDP.Stationary.historyLaw P ρ s n =
                  Disc.contReturn P ρ 0 (NegativeDP.Switching.Hist.start s) := by
            induction n with
            | zero =>
              simp only [Finset.range_zero, Finset.sum_empty, zero_add, DiscountedDP.Stationary.historyLaw]
              exact integral_dirac' _ _ (fm ρ 0).stronglyMeasurable
            | succ n ih =>
              rw [Finset.sum_range_succ, add_assoc, adv ρ s n _ (fm ρ (n+1)) (D (n+1)) (fb ρ (n+1))]
              simp_rw [← fr ρ n]
              exact ih
          exact (tendsto_nhds_unique (lim ρ s _ (fm ρ) (fb ρ))
            (by simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => Disc.contReturn P ρ 0
              (NegativeDP.Switching.Hist.start s)) atTop (𝓝 _)))).symm
        let w := fun n (h : Hist S A n) => max (Disc.contReturn P σ n h) (Disc.contReturn P τ n h)
        have wm (n : ℕ) : Measurable (w n) := (fm σ n).max (fm τ n)
        have wb (n : ℕ) (h : Hist S A n) : |w n h| ≤ D n := by
          apply abs_le.mpr
          exact ⟨(abs_le.mp (fb σ n h)).1.trans (le_max_left _ _),
            max_le (abs_le.mp (fb σ n h)).2 (abs_le.mp (fb τ n h)).2⟩
        constructor
        · let π : Plan (S := S) (A := A) := {
            κ := fun n => Kernel.piecewise (measurableSet_lt (fm τ n) (fm σ n)) (σ.κ n) (τ.κ n)
            κ_markov := fun n => by
              letI := σ.κ_markov n
              letI := τ.κ_markov n
              infer_instance }
          exact ⟨π, fun n h => by simp [π, Kernel.piecewise_apply]⟩
        · intro π hs s
          have ws (n : ℕ) (h : Hist S A n) :
              w n h ≤ P.β^n * Disc.stepReward P π n h + ∫ z, w (n+1) z ∂K π n h := by
            have hc : ∃ ρ : Plan (S := S) (A := A),
                (ρ = σ ∨ ρ = τ) ∧ π.κ n h = ρ.κ n h ∧ w n h = Disc.contReturn P ρ n h := by
              by_cases hh : Disc.contReturn P τ n h < Disc.contReturn P σ n h
              · exact ⟨σ, Or.inl rfl, by simpa [hh] using hs n h, max_eq_left (le_of_lt hh)⟩
              · exact ⟨τ, Or.inr rfl, by simpa [hh] using hs n h, max_eq_right (le_of_not_gt hh)⟩
            obtain ⟨ρ, hρ, hk, hw⟩ := hc
            have hr (z : Hist S A (n+1)) : Disc.contReturn P ρ (n+1) z ≤ w (n+1) z := by
              rcases hρ with rfl | rfl
              · exact le_max_left _ _
              · exact le_max_right _ _
            have he : ∫ z, w (n+1) z ∂K π n h = ∫ z, w (n+1) z ∂K ρ n h := by
              rw [ki π n _ (wm (n+1)) _ (wb (n+1)), ki ρ n _ (wm (n+1)) _ (wb (n+1)), hk]
            rw [hw, fr ρ n h, he]
            have hrw : Disc.stepReward P π n h = Disc.stepReward P ρ n h := by
              unfold Disc.stepReward
              rw [hk]
            rw [hrw]
            exact add_le_add_right (integral_mono (bi _ _ (fm ρ (n+1)) _ (fb ρ (n+1))).1
              (bi _ _ (wm (n+1)) _ (wb (n+1))).1 hr) _
          have hn (n : ℕ) : w 0 (NegativeDP.Switching.Hist.start s) ≤
              (∑ j ∈ Finset.range n, P.β^j * DiscountedDP.Stationary.stageReward P π s j) +
                ∫ h, w n h ∂DiscountedDP.Stationary.historyLaw P π s n := by
            induction n with
            | zero =>
              simp only [Finset.range_zero, Finset.sum_empty, zero_add, DiscountedDP.Stationary.historyLaw]
              exact le_of_eq (integral_dirac' _ _ (wm 0).stronglyMeasurable).symm
            | succ n ih =>
              apply ih.trans
              rw [Finset.sum_range_succ, add_assoc, adv π s n _ (wm (n+1)) _ (wb (n+1))]
              apply add_le_add_right
              apply integral_mono (bi _ _ (wm n) _ (wb n)).1
                (((bi _ _ (rm π n) C (rb π n)).1.const_mul _).add
                  (bi _ _ (wm (n+1)).stronglyMeasurable.integral_kernel.measurable _
                    (fun h => (bi _ _ (wm (n+1)) _ (wb (n+1))).2)).1)
              exact ws n
          have hl := ge_of_tendsto' (lim π s w wm wb) hn
          simpa only [w, feq] using hl
