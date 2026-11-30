-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem61
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:16.241844+00:00
-- url     : https://prove2.me/submissions/d89ca7f3-2f93-4380-bcf4-fc43820a12c7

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

/-- Theorem 6.1 (p. 881), discounted case: if the operator `U` of `π̂` conserves `v ∈ M(S)`
(`Uv ≥ v`) and `ε > 0`, then some `π̂`-generated Markov plan `π ∈ G(π̂)` has `I(π) ≥ v − ε`.
The negative case is the published `NegativeDP.OptEq.theorem61`. -/
theorem solution (P : Problem S A) (πhat : MarkovPlan S A) (v : S → ℝ)
    (hv : Disc.Conserves P πhat v) (ε : ℝ) (hε : 0 < ε) :
    ∃ π : MarkovPlan S A, IsGeneratedPlan πhat π ∧ ∀ s, v s - ε ≤ I P π.toPlan s := by
      classical
      obtain ⟨⟨hvm, Cv, hCv⟩, hvU⟩ := hv
      obtain ⟨Cr, hCr⟩ := P.r_bounded
      haveI : IsMarkovKernel P.q := P.q_markov
      have hβ0 := P.β_nonneg
      have hβ1 := P.β_lt_one
      have hδpos : 0 < ε * (1 - P.β) := mul_pos hε (by linarith)
      have hTmeas : ∀ g : {g : S → A // Measurable g}, Measurable (T P g v) := by
        intro g
        have hF : StronglyMeasurable (fun p : S × S => P.r (p.1, g.1 p.1, p.2) + P.β * v p.2) := by
          apply Measurable.stronglyMeasurable
          exact (P.r_measurable.comp (measurable_fst.prodMk ((g.2.comp measurable_fst).prodMk
            measurable_snd))).add (measurable_const.mul (hvm.comp measurable_snd))
        have := hF.integral_kernel_prod_right' (κ := P.q.comap (fun x => (x, g.1 x))
          (measurable_id.prodMk g.2))
        exact this.measurable
      have hex : ∀ x, ∃ n, v x - ε * (1 - P.β) < T P (πhat n) v x := fun x =>
        exists_lt_of_lt_ciSup (lt_of_lt_of_le (by linarith) (hvU x))
      have hpm : ∀ n, MeasurableSet {x | v x - ε * (1 - P.β) < T P (πhat n) v x} := fun n =>
        measurableSet_lt (hvm.sub measurable_const) (hTmeas _)
      have hNm : Measurable (fun x => Nat.find (hex x)) := measurable_find hex hpm
      let f : {g : S → A // Measurable g} := ⟨fun x => (πhat (Nat.find (hex x))).1 x,
        Measurable.find (f := fun n x => (πhat n).1 x) (fun n => (πhat n).2) hpm hex⟩
      have hfx : ∀ x, f.1 x = (πhat (Nat.find (hex x))).1 x := fun x => rfl
      have hTf : ∀ x, v x - ε * (1 - P.β) ≤ T P f v x := by
        intro x
        have h1 : v x - ε * (1 - P.β) < T P (πhat (Nat.find (hex x))) v x := Nat.find_spec (hex x)
        have h2 : T P f v x = T P (πhat (Nat.find (hex x))) v x := by simp only [T, hfx]
        linarith
      refine ⟨fun _ => f, fun n => ⟨fun k => {x | Nat.find (hex x) = k},
        fun k => hNm (measurableSet_singleton k), ?_, ?_, ?_⟩, ?_⟩
      · intro i j hij; rw [Set.disjoint_left]; intro x hi hj; exact hij (hi.symm.trans hj)
      · ext x; simp
      · intro k x hx; simp only [Set.mem_setOf_eq] at hx; rw [hfx, hx]
      · intro s
        set σ : Plan (S := S) (A := A) :=
          DiscountedDP.Stationary.MarkovPlan.toPlan (S := S) (A := A) (fun _ => f) with hσ
        have hκm : ∀ n, IsMarkovKernel (σ.κ n) := σ.κ_markov
        have hnk : ∀ n, IsMarkovKernel (DiscountedDP.Stationary.nextKernel P n) := fun n => by
          unfold DiscountedDP.Stationary.nextKernel; infer_instance
        have hnkapp : ∀ n (h : Hist S A n) (a : A),
            DiscountedDP.Stationary.nextKernel P n (h, a) = P.q (h.2, a) := by
          intro n h a
          unfold DiscountedDP.Stationary.nextKernel
          rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
        have hκ : ∀ n (h : Hist S A n), σ.κ n h = Measure.dirac (f.1 h.2) := fun n h => by
          simp [hσ, DiscountedDP.Stationary.MarkovPlan.toPlan, Kernel.deterministic_apply]
        have hprob : ∀ n, IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw P σ s n) := by
          intro n; induction n with
          | zero => rw [DiscountedDP.Stationary.historyLaw]; exact Measure.dirac.isProbabilityMeasure
          | succ n ih =>
            rw [DiscountedDP.Stationary.historyLaw]
            exact Measure.isProbabilityMeasure_map (by fun_prop)
        have hst : ∀ n, DiscountedDP.Stationary.stageLaw P σ s n =
            ((DiscountedDP.Stationary.historyLaw P σ s n) ⊗ₘ σ.κ n) ⊗ₘ
              DiscountedDP.Stationary.nextKernel P n := fun n => rfl
        have hsprob : ∀ n, IsProbabilityMeasure (DiscountedDP.Stationary.stageLaw P σ s n) := by
          intro n; haveI := hprob n; rw [hst]; infer_instance
        have key : ∀ n (G : S × A × S → ℝ), Measurable G → ∀ C, (∀ z, |G z| ≤ C) →
            ∫ x, G (x.1.1.2, x.1.2, x.2) ∂DiscountedDP.Stationary.stageLaw P σ s n =
              ∫ h, (∫ y, G (h.2, f.1 h.2, y) ∂P.q (h.2, f.1 h.2))
                ∂DiscountedDP.Stationary.historyLaw P σ s n := by
          intro n G hG C hC
          haveI := hprob n
          haveI := hsprob n
          have hG1 : Integrable (fun x : (Hist S A n × A) × S => G (x.1.1.2, x.1.2, x.2))
              (DiscountedDP.Stationary.stageLaw P σ s n) := by
            refine Integrable.of_bound (hG.comp (by fun_prop)).aestronglyMeasurable C (Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs]; exact hC _
          have hG2m : StronglyMeasurable (fun ha : Hist S A n × A =>
              ∫ y, G (ha.1.2, ha.2, y) ∂DiscountedDP.Stationary.nextKernel P n ha) := by
            have : StronglyMeasurable (fun p : (Hist S A n × A) × S => G (p.1.1.2, p.1.2, p.2)) :=
              (by fun_prop : Measurable (fun p : (Hist S A n × A) × S => G (p.1.1.2, p.1.2, p.2))).stronglyMeasurable
            exact this.integral_kernel_prod_right'
          have hG2 : Integrable (fun ha : Hist S A n × A =>
              ∫ y, G (ha.1.2, ha.2, y) ∂DiscountedDP.Stationary.nextKernel P n ha)
              ((DiscountedDP.Stationary.historyLaw P σ s n) ⊗ₘ σ.κ n) := by
            refine Integrable.of_bound hG2m.aestronglyMeasurable C (Eventually.of_forall fun x => ?_)
            have := norm_integral_le_of_norm_le_const
              (μ := DiscountedDP.Stationary.nextKernel P n x)
              (f := fun y => G (x.1.2, x.2, y)) (C := C)
              (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC _)
            simpa using this
          rw [hst] at hG1 ⊢
          rw [Measure.integral_compProd hG1, Measure.integral_compProd hG2]
          congr 1
          funext h
          rw [hκ, integral_dirac, hnkapp]
        have hsR_bd : ∀ n, |DiscountedDP.Stationary.stageReward P σ s n| ≤ Cr := by
          intro n
          haveI := hsprob n
          have := norm_integral_le_of_norm_le_const
            (μ := DiscountedDP.Stationary.stageLaw P σ s n)
            (f := fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2)) (C := Cr)
            (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hCr _)
          simpa [DiscountedDP.Stationary.stageReward] using this
        have ha_bd : ∀ n, |∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P σ s n| ≤ Cv := by
          intro n
          haveI := hprob n
          have := norm_integral_le_of_norm_le_const
            (μ := DiscountedDP.Stationary.historyLaw P σ s n)
            (f := fun h : Hist S A n => v h.2) (C := Cv)
            (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hCv _)
          simpa using this
        have ha0 : ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P σ s 0 = v s := by
          rw [DiscountedDP.Stationary.historyLaw]
          exact integral_dirac' (fun h : Hist S A 0 => v h.2) _
            (hvm.comp measurable_snd).stronglyMeasurable
        have hstep : ∀ n, (∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P σ s n) - ε * (1 - P.β) ≤
            DiscountedDP.Stationary.stageReward P σ s n +
              P.β * ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P σ s (n + 1) := by
          intro n
          haveI := hprob n
          haveI := hsprob n
          have e1 : ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P σ s (n + 1) =
              ∫ x, v x.2 ∂DiscountedDP.Stationary.stageLaw P σ s n := by
            rw [DiscountedDP.Stationary.historyLaw]
            refine (integral_map ?_ ?_).trans rfl
            · exact Measurable.aemeasurable (by fun_prop)
            · exact (hvm.comp measurable_snd).aestronglyMeasurable
          have hr : Integrable (fun x : (Hist S A n × A) × S => P.r (x.1.1.2, x.1.2, x.2))
              (DiscountedDP.Stationary.stageLaw P σ s n) := by
            refine Integrable.of_bound (P.r_measurable.comp (by fun_prop)).aestronglyMeasurable Cr
              (Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs]; exact hCr _
          have hv' : Integrable (fun x : (Hist S A n × A) × S => v x.2)
              (DiscountedDP.Stationary.stageLaw P σ s n) := by
            refine Integrable.of_bound (hvm.comp measurable_snd).aestronglyMeasurable Cv
              (Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs]; exact hCv _
          have e2 : DiscountedDP.Stationary.stageReward P σ s n +
              P.β * ∫ x, v x.2 ∂DiscountedDP.Stationary.stageLaw P σ s n =
              ∫ x, (P.r (x.1.1.2, x.1.2, x.2) + P.β * v x.2)
                ∂DiscountedDP.Stationary.stageLaw P σ s n := by
            rw [integral_add hr (hv'.const_mul P.β), integral_const_mul]; rfl
          have hGm : Measurable (fun z : S × A × S => P.r z + P.β * v z.2.2) :=
            P.r_measurable.add (measurable_const.mul (hvm.comp (measurable_snd.comp measurable_snd)))
          have hGb : ∀ z : S × A × S, |P.r z + P.β * v z.2.2| ≤ Cr + P.β * Cv := by
            intro z
            calc |P.r z + P.β * v z.2.2| ≤ |P.r z| + |P.β * v z.2.2| := abs_add_le _ _
              _ ≤ Cr + P.β * Cv := by
                rw [abs_mul, abs_of_nonneg hβ0]
                gcongr
                exacts [hCr _, hCv _]
          have e3 : ∫ x, (P.r (x.1.1.2, x.1.2, x.2) + P.β * v x.2)
                ∂DiscountedDP.Stationary.stageLaw P σ s n =
              ∫ h, T P f v h.2 ∂DiscountedDP.Stationary.historyLaw P σ s n :=
            key n _ hGm _ hGb
          have hTi : Integrable (fun h : Hist S A n => T P f v h.2)
              (DiscountedDP.Stationary.historyLaw P σ s n) := by
            refine Integrable.of_bound ((hTmeas f).comp measurable_snd).aestronglyMeasurable
              (Cr + P.β * Cv) (Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs]
            have := norm_integral_le_of_norm_le_const (μ := P.q (x.2, f.1 x.2))
              (f := fun y => P.r (x.2, f.1 x.2, y) + P.β * v y) (C := Cr + P.β * Cv)
              (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hGb (x.2, f.1 x.2, y))
            simpa [T] using this
          have hvi : Integrable (fun h : Hist S A n => v h.2 - ε * (1 - P.β))
              (DiscountedDP.Stationary.historyLaw P σ s n) := by
            refine Integrable.of_bound ((hvm.comp measurable_snd).sub measurable_const).aestronglyMeasurable
              (Cv + ε * (1 - P.β)) (Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs]
            calc |v x.2 - ε * (1 - P.β)| ≤ |v x.2| + |ε * (1 - P.β)| := abs_sub _ _
              _ ≤ Cv + ε * (1 - P.β) := by
                rw [abs_of_pos hδpos]; linarith [hCv x.2]
          have e4 : ∫ h, (v h.2 - ε * (1 - P.β)) ∂DiscountedDP.Stationary.historyLaw P σ s n ≤
              ∫ h, T P f v h.2 ∂DiscountedDP.Stationary.historyLaw P σ s n :=
            integral_mono hvi hTi (fun h => hTf h.2)
          have e5 : ∫ h, (v h.2 - ε * (1 - P.β)) ∂DiscountedDP.Stationary.historyLaw P σ s n =
              (∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P σ s n) - ε * (1 - P.β) := by
            rw [integral_sub ((hvi.add (integrable_const (ε * (1 - P.β)))).congr
              (Eventually.of_forall fun x => by simp)) (integrable_const _), integral_const]
            simp
          rw [e1, e2, e3]
          linarith
        have htel : ∀ N, v s - ε + ε * P.β ^ N ≤
            (∑ j ∈ Finset.range N, P.β ^ j * DiscountedDP.Stationary.stageReward P σ s j) +
              P.β ^ N * ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P σ s N := by
          intro N
          induction N with
          | zero => simp [ha0]
          | succ N ih =>
            rw [Finset.sum_range_succ, pow_succ]
            have := mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg hβ0 N)
            nlinarith [this, ih]
        have hsum : Summable (fun j => P.β ^ j * DiscountedDP.Stationary.stageReward P σ s j) := by
          refine Summable.of_norm_bounded (g := fun j => Cr * P.β ^ j)
            ((summable_geometric_of_lt_one hβ0 hβ1).mul_left Cr) (fun j => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 j), mul_comm]
          exact mul_le_mul_of_nonneg_right (hsR_bd j) (pow_nonneg hβ0 j)
        have hlim1 : Tendsto (fun N => ∑ j ∈ Finset.range N,
            P.β ^ j * DiscountedDP.Stationary.stageReward P σ s j) atTop (𝓝 (I P σ s)) :=
          hsum.hasSum.tendsto_sum_nat
        have hlim2 : Tendsto (fun N => P.β ^ N * ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw P σ s N)
            atTop (𝓝 0) := by
          refine squeeze_zero_norm (a := fun N => Cv * P.β ^ N) (fun N => ?_) ?_
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 N), mul_comm]
            exact mul_le_mul_of_nonneg_right (ha_bd N) (pow_nonneg hβ0 N)
          · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul Cv
        have := ge_of_tendsto (hlim1.add hlim2) (Eventually.of_forall fun N => by
          have := htel N
          have : 0 ≤ ε * P.β ^ N := mul_nonneg hε.le (pow_nonneg hβ0 N)
          show v s - ε ≤ _
          linarith)
        simpa using this
