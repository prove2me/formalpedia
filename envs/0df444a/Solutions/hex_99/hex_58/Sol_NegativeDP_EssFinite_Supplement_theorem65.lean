-- Prove2me | solution 1 for NegativeDP.EssFinite.Supplement.theorem65
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:24.617778+00:00
-- url     : https://prove2.me/submissions/e080b036-b29a-4e7c-a01c-5f6a0795e863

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

/-- Theorem 6.5 (p. 883), discounted case (first conjunct) and positive bounded case (second
conjunct): for `u ∈ M(S)` excessive for `U` (`Uu ≤ u`), `u ≥ I(π)` for all `π ∈ G(π̂)` if and
only if `sup_{n ≥ 0} Iₙ(π, u) ≥ I(π)` for all `π ∈ G(π̂)`. The negative case is the published
`NegativeDP.OptEq.theorem65`. -/
theorem solution :
    (∀ (P : Problem S A) (πhat : MarkovPlan S A) (u : S → ℝ), IsBM u →
      Disc.IsExcessive P πhat u →
      ((∀ π : MarkovPlan S A, IsGeneratedPlan πhat π → ∀ s, I P π.toPlan s ≤ u s) ↔
        (∀ π : MarkovPlan S A, IsGeneratedPlan πhat π →
          ∀ s, I P π.toPlan s ≤ ⨆ n : ℕ, Disc.In P π.toPlan n u s))) ∧
    (∀ (P : Pos.Problem S A) (πhat : MarkovPlan S A) (u : S → ℝ), IsBM u →
      Pos.IsExcessive P πhat u →
      ((∀ π : MarkovPlan S A, IsGeneratedPlan πhat π → ∀ s, Pos.I P π.toPlan s ≤ u s) ↔
        (∀ π : MarkovPlan S A, IsGeneratedPlan πhat π →
          ∀ s, Pos.I P π.toPlan s ≤ ⨆ n : ℕ, Pos.In P π.toPlan n u s))) := by
            classical
            -- generic one-step inequality
            have hstepG : ∀ (Q : Problem S A) (γ : ℝ), 0 ≤ γ → ∀ (σm : MarkovPlan S A) (v : S → ℝ),
                IsBM v →
                (∀ n x, ∫ y, Q.r (x, (σm n).1 x, y) + γ * v y ∂Q.q (x, (σm n).1 x) ≤ v x) →
                ∀ s n, DiscountedDP.Stationary.stageReward Q σm.toPlan s n +
                    γ * ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw Q σm.toPlan s (n + 1) ≤
                  ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw Q σm.toPlan s n := by
              intro Q γ hγ σm v hv hTf s n
              obtain ⟨hvm, Cv, hCv⟩ := hv
              obtain ⟨Cr, hCr⟩ := Q.r_bounded
              haveI : IsMarkovKernel Q.q := Q.q_markov
              set σ : Plan (S := S) (A := A) := σm.toPlan with hσ
              have hκm : ∀ n, IsMarkovKernel (σ.κ n) := σ.κ_markov
              have hnk : ∀ n, IsMarkovKernel (DiscountedDP.Stationary.nextKernel Q n) := fun n => by
                unfold DiscountedDP.Stationary.nextKernel; infer_instance
              have hnkapp : ∀ n (h : Hist S A n) (a : A),
                  DiscountedDP.Stationary.nextKernel Q n (h, a) = Q.q (h.2, a) := by
                intro n h a
                unfold DiscountedDP.Stationary.nextKernel
                rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
              have hκ : ∀ n (h : Hist S A n), σ.κ n h = Measure.dirac ((σm n).1 h.2) := fun n h => by
                simp [hσ, DiscountedDP.Stationary.MarkovPlan.toPlan, Kernel.deterministic_apply]
              have hprob : ∀ n, IsProbabilityMeasure (DiscountedDP.Stationary.historyLaw Q σ s n) := by
                intro n; induction n with
                | zero => rw [DiscountedDP.Stationary.historyLaw]; exact Measure.dirac.isProbabilityMeasure
                | succ n ih =>
                  rw [DiscountedDP.Stationary.historyLaw]
                  exact Measure.isProbabilityMeasure_map (by fun_prop)
              have hst : ∀ n, DiscountedDP.Stationary.stageLaw Q σ s n =
                  ((DiscountedDP.Stationary.historyLaw Q σ s n) ⊗ₘ σ.κ n) ⊗ₘ
                    DiscountedDP.Stationary.nextKernel Q n := fun n => rfl
              have hsprob : ∀ n, IsProbabilityMeasure (DiscountedDP.Stationary.stageLaw Q σ s n) := by
                intro n; haveI := hprob n; rw [hst]; infer_instance
              have key : ∀ n (G : S × A × S → ℝ), Measurable G → ∀ C, (∀ z, |G z| ≤ C) →
                  ∫ x, G (x.1.1.2, x.1.2, x.2) ∂DiscountedDP.Stationary.stageLaw Q σ s n =
                    ∫ h, (∫ y, G (h.2, (σm n).1 h.2, y) ∂Q.q (h.2, (σm n).1 h.2))
                      ∂DiscountedDP.Stationary.historyLaw Q σ s n := by
                intro n G hG C hC
                haveI := hprob n
                haveI := hsprob n
                have hG1 : Integrable (fun x : (Hist S A n × A) × S => G (x.1.1.2, x.1.2, x.2))
                    (DiscountedDP.Stationary.stageLaw Q σ s n) := by
                  refine Integrable.of_bound (hG.comp (by fun_prop)).aestronglyMeasurable C (Eventually.of_forall fun x => ?_)
                  rw [Real.norm_eq_abs]; exact hC _
                have hG2m : StronglyMeasurable (fun ha : Hist S A n × A =>
                    ∫ y, G (ha.1.2, ha.2, y) ∂DiscountedDP.Stationary.nextKernel Q n ha) := by
                  have : StronglyMeasurable (fun p : (Hist S A n × A) × S => G (p.1.1.2, p.1.2, p.2)) :=
                    (by fun_prop : Measurable (fun p : (Hist S A n × A) × S => G (p.1.1.2, p.1.2, p.2))).stronglyMeasurable
                  exact this.integral_kernel_prod_right'
                have hG2 : Integrable (fun ha : Hist S A n × A =>
                    ∫ y, G (ha.1.2, ha.2, y) ∂DiscountedDP.Stationary.nextKernel Q n ha)
                    ((DiscountedDP.Stationary.historyLaw Q σ s n) ⊗ₘ σ.κ n) := by
                  refine Integrable.of_bound hG2m.aestronglyMeasurable C (Eventually.of_forall fun x => ?_)
                  have := norm_integral_le_of_norm_le_const
                    (μ := DiscountedDP.Stationary.nextKernel Q n x)
                    (f := fun y => G (x.1.2, x.2, y)) (C := C)
                    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC _)
                  simpa using this
                rw [hst] at hG1 ⊢
                rw [Measure.integral_compProd hG1, Measure.integral_compProd hG2]
                congr 1
                funext h
                rw [hκ, integral_dirac, hnkapp]
              haveI := hprob n
              haveI := hsprob n
              have e1 : ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw Q σ s (n + 1) =
                  ∫ x, v x.2 ∂DiscountedDP.Stationary.stageLaw Q σ s n := by
                rw [DiscountedDP.Stationary.historyLaw]
                refine (integral_map ?_ ?_).trans rfl
                · exact Measurable.aemeasurable (by fun_prop)
                · exact (hvm.comp measurable_snd).aestronglyMeasurable
              have hr : Integrable (fun x : (Hist S A n × A) × S => Q.r (x.1.1.2, x.1.2, x.2))
                  (DiscountedDP.Stationary.stageLaw Q σ s n) := by
                refine Integrable.of_bound (Q.r_measurable.comp (by fun_prop)).aestronglyMeasurable Cr
                  (Eventually.of_forall fun x => ?_)
                rw [Real.norm_eq_abs]; exact hCr _
              have hv' : Integrable (fun x : (Hist S A n × A) × S => v x.2)
                  (DiscountedDP.Stationary.stageLaw Q σ s n) := by
                refine Integrable.of_bound (hvm.comp measurable_snd).aestronglyMeasurable Cv
                  (Eventually.of_forall fun x => ?_)
                rw [Real.norm_eq_abs]; exact hCv _
              have e2 : DiscountedDP.Stationary.stageReward Q σ s n +
                  γ * ∫ x, v x.2 ∂DiscountedDP.Stationary.stageLaw Q σ s n =
                  ∫ x, (Q.r (x.1.1.2, x.1.2, x.2) + γ * v x.2)
                    ∂DiscountedDP.Stationary.stageLaw Q σ s n := by
                rw [integral_add hr (hv'.const_mul γ), integral_const_mul]; rfl
              have hGm : Measurable (fun z : S × A × S => Q.r z + γ * v z.2.2) :=
                Q.r_measurable.add (measurable_const.mul (hvm.comp (measurable_snd.comp measurable_snd)))
              have hGb : ∀ z : S × A × S, |Q.r z + γ * v z.2.2| ≤ Cr + γ * Cv := by
                intro z
                calc |Q.r z + γ * v z.2.2| ≤ |Q.r z| + |γ * v z.2.2| := abs_add_le _ _
                  _ ≤ Cr + γ * Cv := by
                    rw [abs_mul, abs_of_nonneg hγ]
                    gcongr
                    exacts [hCr _, hCv _]
              have e3 : ∫ x, (Q.r (x.1.1.2, x.1.2, x.2) + γ * v x.2)
                    ∂DiscountedDP.Stationary.stageLaw Q σ s n =
                  ∫ h, (∫ y, Q.r (h.2, (σm n).1 h.2, y) + γ * v y ∂Q.q (h.2, (σm n).1 h.2))
                    ∂DiscountedDP.Stationary.historyLaw Q σ s n :=
                key n _ hGm _ hGb
              have hTmeas : Measurable (fun x : S =>
                  ∫ y, Q.r (x, (σm n).1 x, y) + γ * v y ∂Q.q (x, (σm n).1 x)) := by
                have hF : StronglyMeasurable (fun p : S × S => Q.r (p.1, (σm n).1 p.1, p.2) + γ * v p.2) := by
                  apply Measurable.stronglyMeasurable
                  exact (Q.r_measurable.comp (measurable_fst.prodMk (((σm n).2.comp measurable_fst).prodMk
                    measurable_snd))).add (measurable_const.mul (hvm.comp measurable_snd))
                have := hF.integral_kernel_prod_right' (κ := Q.q.comap (fun x => (x, (σm n).1 x))
                  (measurable_id.prodMk (σm n).2))
                exact this.measurable
              have hTi : Integrable (fun h : Hist S A n =>
                  ∫ y, Q.r (h.2, (σm n).1 h.2, y) + γ * v y ∂Q.q (h.2, (σm n).1 h.2))
                  (DiscountedDP.Stationary.historyLaw Q σ s n) := by
                refine Integrable.of_bound (hTmeas.comp measurable_snd).aestronglyMeasurable
                  (Cr + γ * Cv) (Eventually.of_forall fun x => ?_)
                have := norm_integral_le_of_norm_le_const (μ := Q.q (x.2, (σm n).1 x.2))
                  (f := fun y => Q.r (x.2, (σm n).1 x.2, y) + γ * v y) (C := Cr + γ * Cv)
                  (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hGb (x.2, (σm n).1 x.2, y))
                simpa using this
              have hvi : Integrable (fun h : Hist S A n => v h.2)
                  (DiscountedDP.Stationary.historyLaw Q σ s n) := by
                refine Integrable.of_bound (hvm.comp measurable_snd).aestronglyMeasurable
                  Cv (Eventually.of_forall fun x => ?_)
                rw [Real.norm_eq_abs]; exact hCv _
              have e4 := integral_mono hTi hvi (fun h => hTf n h.2)
              rw [e1, e2, e3]
              exact e4
            have ha0 : ∀ (Q : Problem S A) (σ : Plan (S := S) (A := A)) (v : S → ℝ), Measurable v →
                ∀ s, ∫ h, v h.2 ∂DiscountedDP.Stationary.historyLaw Q σ s 0 = v s := by
              intro Q σ v hvm s
              rw [DiscountedDP.Stationary.historyLaw]
              exact integral_dirac' (fun h : Hist S A 0 => v h.2) _
                (hvm.comp measurable_snd).stronglyMeasurable
            -- generated rules are dominated by U
            have hgen : ∀ (πhat : MarkovPlan S A) (f : {g : S → A // Measurable g}), IsGenerated πhat f →
                ∀ x, ∃ k, f.1 x = (πhat k).1 x := by
              intro πhat f ⟨pieces, _, _, hU, hf⟩ x
              have : x ∈ ⋃ n, pieces n := by rw [hU]; trivial
              obtain ⟨k, hk⟩ := Set.mem_iUnion.mp this
              exact ⟨k, hf k x hk⟩
            constructor
            · intro P πhat u hu hex
              obtain ⟨hum, Cu, hCu⟩ := hu
              obtain ⟨Cr, hCr⟩ := P.r_bounded
              haveI : IsMarkovKernel P.q := P.q_markov
              have hβ0 := P.β_nonneg
              have hTle : ∀ f : {g : S → A // Measurable g}, IsGenerated πhat f → ∀ x, T P f u x ≤ u x := by
                intro f hf x
                obtain ⟨k, hk⟩ := hgen πhat f hf x
                have hbdd : BddAbove (Set.range fun k => T P (πhat k) u x) := by
                  refine ⟨Cr + P.β * Cu, ?_⟩
                  rintro _ ⟨j, rfl⟩
                  have := norm_integral_le_of_norm_le_const (μ := P.q (x, (πhat j).1 x))
                    (f := fun y => P.r (x, (πhat j).1 x, y) + P.β * u y) (C := Cr + P.β * Cu)
                    (Eventually.of_forall fun y => by
                      rw [Real.norm_eq_abs]
                      calc |P.r (x, (πhat j).1 x, y) + P.β * u y|
                          ≤ |P.r (x, (πhat j).1 x, y)| + |P.β * u y| := abs_add_le _ _
                        _ ≤ Cr + P.β * Cu := by
                          rw [abs_mul, abs_of_nonneg hβ0]
                          gcongr
                          exacts [hCr _, hCu _])
                  simp only [Real.norm_eq_abs, probReal_univ, mul_one] at this
                  exact (le_abs_self _).trans this
                have h1 : T P f u x = T P (πhat k) u x := by simp only [T, hk]
                rw [h1]
                exact (le_ciSup hbdd k).trans (hex x)
              have hkey : ∀ π : MarkovPlan S A, IsGeneratedPlan πhat π → ∀ s,
                  (⨆ n : ℕ, Disc.In P π.toPlan n u s) = u s := by
                intro π hπ s
                have hstep := hstepG P P.β hβ0 π u ⟨hum, Cu, hCu⟩ (fun n x => hTle (π n) (hπ n) x) s
                have hanti : ∀ n, Disc.In P π.toPlan (n + 1) u s ≤ Disc.In P π.toPlan n u s := by
                  intro n
                  simp only [Disc.In, Finset.sum_range_succ, pow_succ]
                  have := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg hβ0 n)
                  nlinarith [this]
                have h0 : Disc.In P π.toPlan 0 u s = u s := by
                  simp only [Disc.In, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]
                  exact ha0 P _ u hum s
                have hle : ∀ n, Disc.In P π.toPlan n u s ≤ u s := by
                  intro n
                  induction n with
                  | zero => exact h0.le
                  | succ n ih => exact (hanti n).trans ih
                apply le_antisymm (ciSup_le hle)
                rw [← h0]
                exact le_ciSup ⟨u s, by rintro _ ⟨n, rfl⟩; exact hle n⟩ 0
              constructor
              · intro h π hπ s; rw [hkey π hπ s]; exact h π hπ s
              · intro h π hπ s; rw [← hkey π hπ s]; exact h π hπ s
            · intro P πhat u hu hex
              obtain ⟨hum, Cu, hCu⟩ := hu
              obtain ⟨Cr, hCr⟩ := P.r_bounded
              haveI : IsMarkovKernel P.q := P.q_markov
              have hTle : ∀ f : {g : S → A // Measurable g}, IsGenerated πhat f → ∀ x,
                  Pos.T P f u x ≤ u x := by
                intro f hf x
                obtain ⟨k, hk⟩ := hgen πhat f hf x
                have hbdd : BddAbove (Set.range fun k => Pos.T P (πhat k) u x) := by
                  refine ⟨Cr + Cu, ?_⟩
                  rintro _ ⟨j, rfl⟩
                  have := norm_integral_le_of_norm_le_const (μ := P.q (x, (πhat j).1 x))
                    (f := fun y => P.r (x, (πhat j).1 x, y) + u y) (C := Cr + Cu)
                    (Eventually.of_forall fun y => by
                      rw [Real.norm_eq_abs]
                      calc |P.r (x, (πhat j).1 x, y) + u y|
                          ≤ |P.r (x, (πhat j).1 x, y)| + |u y| := abs_add_le _ _
                        _ ≤ Cr + Cu := by
                          rw [abs_of_nonneg (P.r_nonneg _)]
                          gcongr
                          exacts [hCr _, hCu _])
                  simp only [Real.norm_eq_abs, probReal_univ, mul_one] at this
                  exact (le_abs_self _).trans this
                have h1 : Pos.T P f u x = Pos.T P (πhat k) u x := by simp only [Pos.T, hk]
                rw [h1]
                exact (le_ciSup hbdd k).trans (hex x)
              have hkey : ∀ π : MarkovPlan S A, IsGeneratedPlan πhat π → ∀ s,
                  (⨆ n : ℕ, Pos.In P π.toPlan n u s) = u s := by
                intro π hπ s
                have hstep := hstepG P.toDisc 1 zero_le_one π u ⟨hum, Cu, hCu⟩ (fun n x => by
                  have := hTle (π n) (hπ n) x
                  simpa [Pos.T, Pos.Data.toDisc] using this) s
                have hanti : ∀ n, Pos.In P π.toPlan (n + 1) u s ≤ Pos.In P π.toPlan n u s := by
                  intro n
                  simp only [Pos.In, Finset.sum_range_succ]
                  have := hstep n
                  linarith [this]
                have h0 : Pos.In P π.toPlan 0 u s = u s := by
                  simp only [Pos.In, Finset.range_zero, Finset.sum_empty, zero_add]
                  exact ha0 P.toDisc _ u hum s
                have hle : ∀ n, Pos.In P π.toPlan n u s ≤ u s := by
                  intro n
                  induction n with
                  | zero => exact h0.le
                  | succ n ih => exact (hanti n).trans ih
                apply le_antisymm (ciSup_le hle)
                rw [← h0]
                exact le_ciSup ⟨u s, by rintro _ ⟨n, rfl⟩; exact hle n⟩ 0
              constructor
              · intro h π hπ s; rw [hkey π hπ s]; exact h π hπ s
              · intro h π hπ s; rw [← hkey π hπ s]; exact h π hπ s
