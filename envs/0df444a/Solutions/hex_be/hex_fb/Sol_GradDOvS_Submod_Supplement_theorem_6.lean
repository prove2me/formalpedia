-- Prove2me | solution 1 for GradDOvS.Submod.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:55:59.595801+00:00
-- url     : https://prove2.me/submissions/17555ec7-c7d9-42c4-9109-56f6d9816efc

import Mathlib
import Definitions.hex_ce.hex_92.Def_GradDOvS_Submod_Supplement_SimCost

open NNReal ENNReal

open GradDOvS
open GradDOvS.Submod
open GradDOvS.Submod.Supplement
set_option maxHeartbeats 0

/-- Theorem 6, p. 24, with the constant of its proof (EC.4.2, p. ec24 = PDF 62): under Assumptions
1–3, every admissible simulation-optimization algorithm that is (c, δ)-PCS-IZ on every model of
`MC_c` has worst-case expected simulation cost at least `dσ²/(72c²) · log(1/(2.4δ))`:
`T(δ, MC_c) ≥ dσ²/(72c²) · log(1/(2.4δ))`. -/
theorem solution (d N : ℕ) (hd : 1 ≤ d) (hN : 2 ≤ N) (σ : ℝ≥0) (hσ : 0 < σ) (c δ : ℝ)
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal ((d : ℝ) * (σ : ℝ) ^ 2 / (72 * c ^ 2) * Real.log (1 / (2.4 * δ))) ≤
      costPCSIZ d N σ c δ := by
          open MeasureTheory ProbabilityTheory Preorder Function in
        first
        | classical
          by_cases hsmall : Real.log (1 / (2.4 * δ)) ≤ 0
          · have hnn : (d : ℝ) * (σ : ℝ) ^ 2 / (72 * c ^ 2) * Real.log (1 / (2.4 * δ)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) hsmall
            rw [ENNReal.ofReal_of_nonpos hnn]
            exact bot_le
          have hL : 0 < Real.log (1 / (2.4 * δ)) := lt_of_not_ge hsmall
          unfold costPCSIZ simCost
          refine le_iInf₂ fun A hA => ?_
          set b : ℝ := (σ : ℝ) ^ 2 / (72 * c ^ 2) * Real.log (1 / (2.4 * δ)) with hb
          have hb0 : 0 ≤ b := mul_nonneg (by positivity) hL.le
          have hsplit : (d : ℝ) * (σ : ℝ) ^ 2 / (72 * c ^ 2) * Real.log (1 / (2.4 * δ)) = (d : ℝ) * b := by
            rw [hb]; ring
          have prefixLaw (k : ℕ) (ν : BanditAlgorithm.StochasticBandit k) (π : BanditAlgorithm.BanditPolicy k) (n : ℕ) :
            (BanditAlgorithm.banditTrajMeasure ν π).map (BanditAlgorithm.banditTrajPrefix k n) =
              BanditAlgorithm.banditMeasure ν π n := by
            let μ := BanditAlgorithm.banditTrajMeasure ν π
            have hsnoc (n : ℕ) (ω : ℕ → Fin k × ℝ) :
                Fin.snoc (BanditAlgorithm.banditTrajPrefix k n ω) (ω n) =
                BanditAlgorithm.banditTrajPrefix k (n+1) ω := by
              funext i
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp [BanditAlgorithm.banditTrajPrefix]
              · simp [BanditAlgorithm.banditTrajPrefix]
            have hrec (n : ℕ) (f : BanditAlgorithm.BanditHistory k (n+1) → ℝ≥0∞) (hf : Measurable f) :
                ∫⁻ ω, f (BanditAlgorithm.banditTrajPrefix k (n+1) ω) ∂μ =
                ∫⁻ ω, ∫⁻ z, f (Fin.snoc (BanditAlgorithm.banditTrajPrefix k n ω) z)
                  ∂(BanditAlgorithm.banditStepKernel ν π n (BanditAlgorithm.banditTrajPrefix k n ω)) ∂μ := by
              cases n with
              | zero =>
                have hm : μ.map (fun ω => ω 0) = BanditAlgorithm.banditStepKernel ν π 0 (fun t => t.elim0) := by
                  dsimp [μ, BanditAlgorithm.banditTrajMeasure]
                  rw [Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop)]
                  have he : (fun ω : ℕ → Fin k × ℝ => ω 0) =
                      (fun x : (i : Finset.Iic 0) → Fin k × ℝ => x ⟨0, by simp⟩) ∘ (frestrictLe 0) := rfl
                  rw [he, Kernel.map_comp_right _ (measurable_frestrictLe 0) (measurable_pi_apply _),
                    Kernel.traj_map_frestrictLe_of_le (by rfl), Kernel.deterministic_map]
                  rw [Measure.deterministic_comp_eq_map, Measure.map_map]
                  · have hh : (((fun x : (i : Finset.Iic 0) → Fin k × ℝ => x ⟨0, by simp⟩) ∘ frestrictLe₂ (π := fun _ : ℕ => Fin k × ℝ) (show 0 ≤ 0 by rfl)) ∘
                        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => Fin k × ℝ)).symm) = id := by
                      funext x
                      rfl
                    rw [hh, Measure.map_id]
                  · exact (measurable_pi_apply _).comp (measurable_frestrictLe₂ _)
                  · fun_prop
                  · exact measurable_pi_apply _
                have hfun : (fun ω : ℕ → Fin k × ℝ => f (BanditAlgorithm.banditTrajPrefix k 1 ω)) =
                    (fun z => f (fun _ => z)) ∘ (fun ω => ω 0) := by
                  funext ω
                  congr 1
                  funext i
                  have : i = 0 := Subsingleton.elim _ _
                  subst i
                  rfl
                rw [hfun]
                change (∫⁻ ω, f (fun _ => ω 0) ∂μ) = _
                rw [← lintegral_map (μ := μ) (f := fun z : Fin k × ℝ => f (fun _ => z))
                  (g := fun (ω : ℕ → Fin k × ℝ) => ω 0) (by fun_prop) (by fun_prop), hm]
                have hempty (ω : ℕ → Fin k × ℝ) : BanditAlgorithm.banditTrajPrefix k 0 ω =
                    (fun t => t.elim0) := Subsingleton.elim _ _
                simp only [hempty, Fin.snoc_zero, lintegral_const, measure_univ, mul_one]
              | succ a =>
                let g : ((i : Finset.Iic a) → Fin k × ℝ) × (Fin k × ℝ) → ℝ≥0∞ :=
                  fun p => f (Fin.snoc (BanditAlgorithm.banditIicHistory k a p.1) p.2)
                have hg : Measurable g := hf.comp
                  (BanditAlgorithm.measurable_banditHistorySnoc.comp
                    ((BanditAlgorithm.measurable_banditIicHistory.comp measurable_fst).prodMk measurable_snd))
                have he := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
                  (X := fun _ => Fin k × ℝ)
                  (μ₀ := BanditAlgorithm.banditStepKernel ν π 0 (fun t => t.elim0))
                  (κ := BanditAlgorithm.banditTrajKernel ν π) (a := a)
                change μ.map (frestrictLe a) ⊗ₘ BanditAlgorithm.banditTrajKernel ν π a =
                  μ.map (fun ω => (frestrictLe a ω, ω (a+1))) at he
                have hi := congrArg (fun ρ => ∫⁻ p, g p ∂ρ) he
                rw [Measure.lintegral_compProd hg, lintegral_map hg (by fun_prop)] at hi
                rw [lintegral_map (by fun_prop) (by fun_prop)] at hi
                have hh (ω : ℕ → Fin k × ℝ) :
                    BanditAlgorithm.banditIicHistory k a (frestrictLe a ω) =
                      BanditAlgorithm.banditTrajPrefix k (a+1) ω := rfl
                simpa only [g, BanditAlgorithm.banditTrajKernel, Kernel.comap_apply, hh, hsnoc] using hi.symm
            have hpreInt : ∀ (n : ℕ) (f : BanditAlgorithm.BanditHistory k n → ℝ≥0∞), Measurable f →
                (∫⁻ ω, f (BanditAlgorithm.banditTrajPrefix k n ω) ∂μ) =
                  ∫⁻ h, f h ∂(BanditAlgorithm.banditMeasure ν π n) := by
              intro n
              induction n with
              | zero =>
                intro f hf
                have hempty (ω : ℕ → Fin k × ℝ) : BanditAlgorithm.banditTrajPrefix k 0 ω =
                    (fun t => t.elim0) := Subsingleton.elim _ _
                simp only [hempty, BanditAlgorithm.banditMeasure, lintegral_const, measure_univ, mul_one,
                  lintegral_dirac' _ hf]
              | succ n ih =>
                intro f hf
                rw [hrec n f hf, BanditAlgorithm.banditMeasure,
                  lintegral_map hf BanditAlgorithm.measurable_banditHistorySnoc,
                  Measure.lintegral_compProd (f := fun p => f (Fin.snoc p.1 p.2))
                    (hf.comp BanditAlgorithm.measurable_banditHistorySnoc)]
                exact ih _ ((hf.comp BanditAlgorithm.measurable_banditHistorySnoc).lintegral_kernel_prod_right')
            have hpre (n : ℕ) : μ.map (BanditAlgorithm.banditTrajPrefix k n) =
                BanditAlgorithm.banditMeasure ν π n := by
              apply Measure.ext_of_lintegral
              intro f hf
              rw [lintegral_map hf BanditAlgorithm.measurable_banditTrajPrefix]
              exact hpreInt n f hf
            exact hpre n
          have finDensity (k : ℕ) (ν ν' : BanditAlgorithm.StochasticBandit k) (π : BanditAlgorithm.BanditPolicy k)
            (r : Fin k × ℝ → ℝ≥0∞) (hr : Measurable r)
            (hreward : ∀ a (f : ℝ → ℝ≥0∞), Measurable f →
              (∫⁻ x, f x ∂ν'.P a) = ∫⁻ x, f x * r (a,x) ∂ν.P a) (n : ℕ) :
            BanditAlgorithm.banditMeasure ν' π n = (BanditAlgorithm.banditMeasure ν π n).withDensity
              (fun h => ∏ t, r (h t)) := by
            have hstep (n : ℕ) (h : BanditAlgorithm.BanditHistory k n)
                (f : Fin k × ℝ → ℝ≥0∞) (hf : Measurable f) :
                (∫⁻ z, f z ∂(BanditAlgorithm.banditStepKernel ν' π n h)) =
                ∫⁻ z, f z * r z ∂(BanditAlgorithm.banditStepKernel ν π n h) := by
              simp only [BanditAlgorithm.banditStepKernel]
              rw [Kernel.lintegral_compProd _ _ _ hf,
                Kernel.lintegral_compProd _ _ _ (f := fun z => f z * r z) (hf.mul hr)]
              apply lintegral_congr
              intro a
              change (∫⁻ x, f (a,x) ∂ν'.P a) = ∫⁻ x, f (a,x)*r (a,x) ∂ν.P a
              exact hreward a (fun x => f (a,x)) (hf.comp measurable_prodMk_left)
            let R : (n : ℕ) → BanditAlgorithm.BanditHistory k n → ℝ≥0∞ := fun n h => ∏ t, r (h t)
            have hR (n : ℕ) : Measurable (R n) := by
              dsimp [R]
              fun_prop
            have hRsnoc (n : ℕ) (h : BanditAlgorithm.BanditHistory k n) (z : Fin k × ℝ) :
                R (n+1) (Fin.snoc h z) = R n h * r z := by
              dsimp [R]
              rw [Fin.prod_univ_castSucc]
              simp
            have hRN : ∀ (n : ℕ) (f : BanditAlgorithm.BanditHistory k n → ℝ≥0∞), Measurable f →
                (∫⁻ h, f h ∂BanditAlgorithm.banditMeasure ν' π n) =
                  ∫⁻ h, f h * R n h ∂BanditAlgorithm.banditMeasure ν π n := by
              intro n
              induction n with
              | zero =>
                intro f hf
                simp [BanditAlgorithm.banditMeasure, R, lintegral_dirac' _ hf,
                  lintegral_dirac' _ (hf.mul (hR 0))]
              | succ n ih =>
                intro f hf
                rw [BanditAlgorithm.banditMeasure, BanditAlgorithm.banditMeasure,
                  lintegral_map hf BanditAlgorithm.measurable_banditHistorySnoc,
                  lintegral_map (f := fun h => f h * R (n+1) h) (hf.mul (hR (n+1))) BanditAlgorithm.measurable_banditHistorySnoc]
                rw [Measure.lintegral_compProd (f := fun p => f (Fin.snoc p.1 p.2))
                    (hf.comp BanditAlgorithm.measurable_banditHistorySnoc),
                  Measure.lintegral_compProd (f := fun p => f (Fin.snoc p.1 p.2) * R (n+1) (Fin.snoc p.1 p.2))
                    ((hf.mul (hR (n+1))).comp BanditAlgorithm.measurable_banditHistorySnoc)]
                simp only [Prod.fst, Prod.snd]
                rw [ih (fun h => ∫⁻ z, f (Fin.snoc h z) ∂BanditAlgorithm.banditStepKernel ν' π n h)
                  ((hf.comp BanditAlgorithm.measurable_banditHistorySnoc).lintegral_kernel_prod_right')]
                apply lintegral_congr
                intro h
                rw [hstep n h (fun z => f (Fin.snoc h z)) (hf.comp (BanditAlgorithm.measurable_banditHistorySnoc.comp
                  (measurable_const.prodMk measurable_id))), ← lintegral_mul_const]
                · apply lintegral_congr
                  intro z
                  rw [hRsnoc]
                  ac_rfl
                · exact (hf.comp (BanditAlgorithm.measurable_banditHistorySnoc.comp
                    (measurable_const.prodMk measurable_id))).mul hr
            change BanditAlgorithm.banditMeasure ν' π n = (BanditAlgorithm.banditMeasure ν π n).withDensity (R n)
            apply Measure.ext_of_lintegral
            intro f hf
            rw [lintegral_withDensity_eq_lintegral_mul _ (hR n) hf]
            calc
              (∫⁻ h, f h ∂BanditAlgorithm.banditMeasure ν' π n) =
                  ∫⁻ h, f h * R n h ∂BanditAlgorithm.banditMeasure ν π n := hRN n f hf
              _ = ∫⁻ h, (R n * f) h ∂BanditAlgorithm.banditMeasure ν π n :=
                lintegral_congr (fun h => mul_comm _ _)
          have intJoint (k n : ℕ) (ν : BanditAlgorithm.StochasticBandit k) (π : BanditAlgorithm.BanditPolicy k)
            (μ : Measure (BanditAlgorithm.BanditHistory k n)) [IsProbabilityMeasure μ]
            (g : Fin k × ℝ → ℝ) (hg : Measurable g)
            (hga : ∀ a, Integrable (fun x => g (a,x)) (ν.P a)) :
            Integrable (fun p : BanditAlgorithm.BanditHistory k n × (Fin k × ℝ) => g p.2)
              (μ ⊗ₘ BanditAlgorithm.banditStepKernel ν π n) := by
            let B : ℝ≥0∞ := ∑ a : Fin k, ∫⁻ x, ‖g (a,x)‖ₑ ∂ν.P a
            have hB : B < ⊤ := by
              apply ENNReal.sum_lt_top.mpr
              intro a ha
              exact hasFiniteIntegral_iff_enorm.mp (hga a).2
            have hbound (h : BanditAlgorithm.BanditHistory k n) :
                (∫⁻ z, ‖g z‖ₑ ∂BanditAlgorithm.banditStepKernel ν π n h) ≤ B := by
              rw [BanditAlgorithm.banditStepKernel, Kernel.lintegral_compProd _ _ _ hg.enorm,
                lintegral_fintype]
              change (∑ a : Fin k, (∫⁻ x, ‖g (a,x)‖ₑ ∂ν.P a) * π.select n h {a}) ≤ B
              apply Finset.sum_le_sum
              intro a ha
              exact mul_le_of_le_one_right' (prob_le_one)
            refine ⟨(hg.comp measurable_snd).aestronglyMeasurable, ?_⟩
            rw [hasFiniteIntegral_iff_enorm,
              Measure.lintegral_compProd (f := fun p => ‖g p.2‖ₑ) (hg.comp measurable_snd).enorm]
            apply lt_of_le_of_lt _ hB
            calc
              (∫⁻ h, ∫⁻ z, ‖g z‖ₑ ∂BanditAlgorithm.banditStepKernel ν π n h ∂μ) ≤ ∫⁻ _h, B ∂μ :=
                lintegral_mono hbound
              _ = B := by simp
          have finiteRN (k : ℕ) (ν ν' : BanditAlgorithm.StochasticBandit k) (π : BanditAlgorithm.BanditPolicy k)
            (ell : Fin k × ℝ → ℝ) (hell : Measurable ell)
            (hpre : ∀ (ν : BanditAlgorithm.StochasticBandit k) (n : ℕ),
              (BanditAlgorithm.banditTrajMeasure ν π).map (BanditAlgorithm.banditTrajPrefix k n) =
                BanditAlgorithm.banditMeasure ν π n)
            (hBdens : ∀ (n : ℕ), BanditAlgorithm.banditMeasure ν' π n =
              (BanditAlgorithm.banditMeasure ν π n).withDensity
                (fun h => ∏ t, ENNReal.ofReal (Real.exp (-ell (h t))))) (n : ℕ) (s : Set (ℕ → Fin k × ℝ))
            (hs : MeasurableSet[BanditAlgorithm.banditFiltration k n] s) :
            BanditAlgorithm.banditTrajMeasure ν' π s =
              ∫⁻ ω in s, ENNReal.ofReal (Real.exp (-(∑ t ∈ Finset.range n, ell (ω t))))
                ∂BanditAlgorithm.banditTrajMeasure ν π := by
            have hRpath (n : ℕ) (ω : ℕ → Fin k × ℝ) :
                (∏ t : Fin n, ENNReal.ofReal (Real.exp (-ell (ω t)))) =
                  ENNReal.ofReal (Real.exp (-(∑ t ∈ Finset.range n, ell (ω t)))) := by
              rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
              congr 2
              rw [← Finset.sum_neg_distrib]
              exact Fin.sum_univ_eq_sum_range (fun t => -ell (ω t)) n
            have hfinRN (n : ℕ) (s : Set (ℕ → Fin k × ℝ))
                (hs : MeasurableSet[BanditAlgorithm.banditFiltration k n] s) :
                BanditAlgorithm.banditTrajMeasure ν' π s =
                  ∫⁻ ω in s, ENNReal.ofReal (Real.exp (-(∑ t ∈ Finset.range n, ell (ω t))))
                    ∂BanditAlgorithm.banditTrajMeasure ν π := by
              obtain ⟨s',hs',he⟩ := MeasurableSpace.measurableSet_comap.mp hs
              rw [← he, ← Measure.map_apply BanditAlgorithm.measurable_banditTrajPrefix hs', hpre ν' n,
                hBdens n, withDensity_apply _ hs', ← hpre ν n,
                setLIntegral_map hs' (by fun_prop) BanditAlgorithm.measurable_banditTrajPrefix]
              apply setLIntegral_congr_fun (hs'.preimage BanditAlgorithm.measurable_banditTrajPrefix)
              intro ω hω
              exact hRpath n ω
            exact hfinRN n s hs
          have stoppedDensity {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω) [IsProbabilityMeasure μ]
            [IsProbabilityMeasure ν] (f : Filtration ℕ (inferInstance : MeasurableSpace Ω))
            (τ : Ω → ℕ∞) (hτ : IsStoppingTime f τ) {α : Type} [MeasurableSpace α]
            [MeasurableSingletonClass α] (ψ : Ω → α) (hψ : Measurable[hτ.measurableSpace] ψ)
            (a : α) (ell : ℕ → Ω → ℝ) (hell : ∀ t, Measurable (ell t))
            (hRN : ∀ (n : ℕ) (s : Set Ω), MeasurableSet[f n] s →
              ν s = ∫⁻ ω in s, ENNReal.ofReal (Real.exp (-(∑ t ∈ Finset.range n, ell t ω))) ∂μ) (n : ℕ) :
            let T := fun ω => ∑ t ∈ Finset.range n, if (t : ℕ∞) < τ ω then ell t ω else 0
            Integrable (fun ω => Real.exp (-T ω)) μ ∧
              (∫ ω, Real.exp (-T ω) ∂μ) = 1 ∧
              (∫ ω in {ω | τ ω ≤ n ∧ ψ ω = a}, Real.exp (-T ω) ∂μ) =
                ν.real {ω | τ ω ≤ n ∧ ψ ω = a} := by
            let L : ℕ → Ω → ℝ := fun n ω => ∑ t ∈ Finset.range n, ell t ω
            let S : ℕ → Ω → ℝ := fun n ω => ∑ t ∈ Finset.range n,
              if (t : ℕ∞) < τ ω then ell t ω else 0
            have hS (n : ℕ) : Measurable (S n) := by
              dsimp [S]
              apply Finset.measurable_sum
              intro t ht
              have hs : MeasurableSet {ω | (t : ℕ∞) < τ ω} := by
                exact f.le t _ (hτ.measurableSet_gt t)
              exact Measurable.ite hs (hell t) measurable_const
            have hL (n : ℕ) : Measurable (L n) := by dsimp [L]; fun_prop
            have htrunc (n t : ℕ) (ht : t ≤ n) (ω : Ω) (hw : τ ω = t) : S n ω = L t ω := by
              dsimp [S, L]
              simp only [hw, ENat.coe_lt_coe]
              rw [← Finset.sum_filter]
              have he : (Finset.range n).filter (fun k => k < t) = Finset.range t := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_range]
                omega
              rw [he]
            have hfull (n : ℕ) (ω : Ω) (hw : (n : ℕ∞) ≤ τ ω) : S n ω = L n ω := by
              apply Finset.sum_congr rfl
              intro t ht
              have ht' : (t : ℕ∞) < n := by exact_mod_cast Finset.mem_range.mp ht
              simp only [if_pos (ht'.trans_le hw)]
            have hstop (n : ℕ) :
                (∫⁻ ω, ENNReal.ofReal (Real.exp (-S n ω)) ∂μ) = 1 ∧
                (∫⁻ ω in {ω | τ ω ≤ n ∧ ψ ω = a}, ENNReal.ofReal (Real.exp (-S n ω)) ∂μ) =
                  ν {ω | τ ω ≤ n ∧ ψ ω = a} := by
              let C : Fin (n+1) → Set Ω := fun j =>
                if j.val < n then {ω | τ ω = j.val} else {ω | (n : ℕ∞) ≤ τ ω}
              have hC (j : Fin (n+1)) : MeasurableSet[f j.val] (C j) := by
                dsimp [C]
                split_ifs with hj
                · exact hτ.measurableSet_eq j.val
                · have he : j.val = n := by omega
                  rw [he]
                  exact hτ.measurableSet_ge n
              have hCm (j : Fin (n+1)) : MeasurableSet (C j) := f.le j.val _ (hC j)
              have hCv (j : Fin (n+1)) (ω : Ω) (hω : ω ∈ C j) :
                  min (τ ω) (n : ℕ∞) = j.val := by
                dsimp [C] at hω
                split_ifs at hω with hj
                · rw [hω, min_eq_left (by exact_mod_cast hj.le)]
                · have he : j.val = n := by omega
                  rw [he, min_eq_right hω]
              have hCd : Pairwise (Disjoint on C) := by
                intro i j hij
                apply Set.disjoint_left.mpr
                intro ω hi hj
                apply hij
                apply Fin.ext
                have hh := (hCv i ω hi).symm.trans (hCv j ω hj)
                exact_mod_cast hh
              have hCu : (⋃ j, C j) = Set.univ := by
                apply Set.eq_univ_of_forall
                intro ω
                generalize hv : τ ω = v
                cases v using ENat.recTopCoe with
                | top =>
                  refine Set.mem_iUnion.mpr ⟨⟨n, by omega⟩, ?_⟩
                  simp [C, hv]
                | coe m =>
                  refine Set.mem_iUnion.mpr ⟨⟨min m n, by omega⟩, ?_⟩
                  dsimp [C]
                  split_ifs with hh
                  · change τ ω = (min m n : ℕ)
                    rw [hv]
                    norm_cast
                    omega
                  · change (n : ℕ∞) ≤ τ ω
                    rw [hv]
                    norm_cast
                    omega
              have hSC (j : Fin (n+1)) (ω : Ω) (hω : ω ∈ C j) : S n ω = L j.val ω := by
                dsimp [C] at hω
                split_ifs at hω with hj
                · exact htrunc n j.val (by omega) ω hω
                · have he : j.val = n := by omega
                  simpa only [he] using hfull n ω hω
              have hstopRN (s : Set Ω) (hs : MeasurableSet s)
                  (hsC : ∀ j : Fin (n+1), MeasurableSet[f j.val] (s ∩ C j)) :
                  (∫⁻ ω in s, ENNReal.ofReal (Real.exp (-S n ω)) ∂μ) = ν s := by
                have hcover : (⋃ j, s ∩ C j) = s := by rw [← Set.inter_iUnion, hCu, Set.inter_univ]
                have hdis : Pairwise (Disjoint on (fun j => s ∩ C j)) := by
                  intro i j hij
                  exact (hCd hij).mono Set.inter_subset_right Set.inter_subset_right
                calc
                  (∫⁻ ω in s, ENNReal.ofReal (Real.exp (-S n ω)) ∂μ) =
                      ∫⁻ ω in ⋃ j, s ∩ C j, ENNReal.ofReal (Real.exp (-S n ω)) ∂μ := by rw [hcover]
                  _ = ∑' j : Fin (n+1), ∫⁻ ω in s ∩ C j, ENNReal.ofReal (Real.exp (-S n ω)) ∂μ :=
                    lintegral_iUnion (fun j => hs.inter (hCm j)) hdis _
                  _ = ∑' j : Fin (n+1), ν (s ∩ C j) := by
                    apply tsum_congr
                    intro j
                    rw [hRN j.val (s ∩ C j) (hsC j)]
                    apply setLIntegral_congr_fun (hs.inter (hCm j))
                    intro ω hω
                    change ENNReal.ofReal (Real.exp (-S n ω)) = ENNReal.ofReal (Real.exp (-L j.val ω))
                    rw [hSC j ω hω.2]
                  _ = ν (⋃ j, s ∩ C j) := (measure_iUnion hdis (fun j => hs.inter (hCm j))).symm
                  _ = ν s := by rw [hcover]
              constructor
              · simpa only [Measure.restrict_univ, measure_univ] using
                  hstopRN Set.univ MeasurableSet.univ (fun j => by simpa using hC j)
              · let E : Set Ω := {ω | τ ω ≤ n ∧ ψ ω = a}
                have hgood : MeasurableSet[hτ.measurableSpace] {ω | ψ ω = a} :=
                  hψ (measurableSet_singleton a)
                have hE : MeasurableSet E := by
                  have hh : MeasurableSet[f n] E := by
                    convert hgood.2 n using 1
                    ext ω
                    change (τ ω ≤ (n : ℕ∞) ∧ ψ ω = a) ↔ (ψ ω = a ∧ τ ω ≤ (n : ℕ∞))
                    exact and_comm
                  exact f.le n _ hh
                apply hstopRN E hE
                intro j
                have he : E ∩ C j = {ω | ψ ω = a} ∩ {ω | τ ω ≤ j.val} ∩ {ω | τ ω = j.val} := by
                  ext ω
                  dsimp [E,C]
                  split_ifs with hj
                  · have hjn : (j.val : ℕ∞) ≤ n := by exact_mod_cast hj.le
                    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
                    constructor
                    · rintro ⟨⟨_,ha⟩,he⟩
                      exact ⟨⟨ha,he.le⟩,he⟩
                    · rintro ⟨⟨ha,_⟩,he⟩
                      exact ⟨⟨he.le.trans hjn,ha⟩,he⟩
                  · have hjn : j.val = n := by omega
                    simp only [hjn, Set.mem_inter_iff, Set.mem_setOf_eq]
                    constructor
                    · rintro ⟨⟨hle,ha⟩,hge⟩
                      exact ⟨⟨ha,hle⟩,le_antisymm hle hge⟩
                    · rintro ⟨⟨ha,hle⟩,he⟩
                      exact ⟨⟨hle,ha⟩,he.ge⟩
                rw [he]
                exact (hgood.2 j.val).inter (hτ.measurableSet_eq j.val)
            have hRint (n : ℕ) : Integrable (fun ω => Real.exp (-S n ω)) μ := by
              refine ⟨(hS n).neg.exp.aestronglyMeasurable, ?_⟩
              rw [hasFiniteIntegral_iff_norm]
              simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              rw [(hstop n).1]
              exact ENNReal.one_lt_top
            have hRone (n : ℕ) : (∫ ω, Real.exp (-S n ω) ∂μ) = 1 := by
              rw [integral_eq_lintegral_of_nonneg_ae
                (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)
                (hRint n).aestronglyMeasurable, (hstop n).1]
              rfl
            have hRE (n : ℕ) :
                (∫ ω in {ω | τ ω ≤ n ∧ ψ ω = a}, Real.exp (-S n ω) ∂μ) =
                  ν.real {ω | τ ω ≤ n ∧ ψ ω = a} := by
              rw [integral_eq_lintegral_of_nonneg_ae
                (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)
                ((hRint n).restrict).aestronglyMeasurable, (hstop n).2]
              rfl
            exact ⟨hRint n, hRone n, hRE n⟩
          have sumCounts (k d : ℕ) (μ : Measure (ℕ → Fin k × ℝ)) (τ : (ℕ → Fin k × ℝ) → ℕ∞)
            (hτ : BanditAlgorithm.IsBanditStoppingTime τ) (as : Fin d → Fin k) (hinj : Function.Injective as) :
            (∑ j, ∑' t : ℕ, μ {ω | (t : ℕ∞) < τ ω ∧ (ω t).1 = as j}) ≤
              ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ := by
            have hC (j : Fin d) (t : ℕ) : MeasurableSet {ω | (t : ℕ∞) < τ ω ∧ (ω t).1 = as j} :=
              (BanditAlgorithm.banditFiltration k |>.le t _ (hτ.measurableSet_gt t)).inter
                ((measurable_fst.comp (measurable_pi_apply t)) (measurableSet_singleton _))
            have htime (v : ℕ∞) : (∑' t : ℕ, if (t : ℕ∞) < v then (1 : ℝ≥0∞) else 0) = (v : ℝ≥0∞) := by
              cases v using ENat.recTopCoe with
              | top => simp [ENNReal.tsum_const_eq_top_of_ne_zero]
              | coe m =>
                rw [tsum_eq_sum (s := Finset.range m)]
                · simp only [ENat.natCast_lt_natCast, Finset.sum_boole, ENat.toENNReal_coe, Nat.cast_le]
                  rw [Finset.filter_eq_self.mpr (fun t ht => Finset.mem_range.mp ht), Finset.card_range]
                · intro t ht
                  have : ¬t < m := by simpa using ht
                  simp [this]
            have hone (ω : ℕ → Fin k × ℝ) (t : ℕ) :
                (∑ j : Fin d, if (t : ℕ∞) < τ ω ∧ (ω t).1 = as j then (1 : ℝ≥0∞) else 0) ≤
                  if (t : ℕ∞) < τ ω then 1 else 0 := by
              by_cases ht : (t : ℕ∞) < τ ω
              · simp only [ht, true_and, ↓reduceIte]
                by_cases hex : ∃ j, (ω t).1 = as j
                · obtain ⟨j,hj⟩ := hex
                  have he (i : Fin d) : (ω t).1 = as i ↔ i = j := by
                    rw [hj]
                    exact ⟨fun h => (hinj h).symm, fun h => h ▸ rfl⟩
                  simp only [he]
                  simp
                · push Not at hex
                  simp [hex]
              · simp [ht]
            calc
              (∑ j, ∑' t : ℕ, μ {ω | (t : ℕ∞) < τ ω ∧ (ω t).1 = as j}) =
                  ∑ j, ∫⁻ ω, ∑' t : ℕ, if (t : ℕ∞) < τ ω ∧ (ω t).1 = as j then (1 : ℝ≥0∞) else 0 ∂μ := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [lintegral_tsum (fun t => ((measurable_const.ite (hC j t) measurable_const)).aemeasurable)]
                apply tsum_congr
                intro t
                simpa [Set.indicator] using (lintegral_indicator_const (μ := μ) (hC j t) (1 : ℝ≥0∞)).symm
              _ = ∫⁻ ω, ∑ j, ∑' t : ℕ, if (t : ℕ∞) < τ ω ∧ (ω t).1 = as j then (1 : ℝ≥0∞) else 0 ∂μ := by
                rw [lintegral_finset_sum]
                intro j hj
                exact Measurable.ennreal_tsum (fun t =>
                  (measurable_const : Measurable (fun _ : (ℕ → Fin k × ℝ) => (1 : ℝ≥0∞))).ite (hC j t) measurable_const)
              _ ≤ ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ := by
                apply lintegral_mono
                intro ω
                change (∑ j, ∑' t : ℕ, if (t : ℕ∞) < τ ω ∧ (ω t).1 = as j then (1 : ℝ≥0∞) else 0) ≤ (τ ω : ℝ≥0∞)
                rw [← tsum_fintype (L := SummationFilter.unconditional _), ENNReal.tsum_comm]
                simp only [tsum_fintype]
                calc
                  (∑' t : ℕ, ∑ j : Fin d, if (t : ℕ∞) < τ ω ∧ (ω t).1 = as j then (1 : ℝ≥0∞) else 0) ≤
                      ∑' t : ℕ, if (t : ℕ∞) < τ ω then (1 : ℝ≥0∞) else 0 := ENNReal.tsum_le_tsum (hone ω)
                  _ = (τ ω : ℝ≥0∞) := htime (τ ω)
          have sequentialTest {Ω : Type} [MeasurableSpace Ω] (μ ν : Measure Ω) [IsProbabilityMeasure μ]
            [IsProbabilityMeasure ν] (τ : Ω → ℕ∞) {α : Type} [MeasurableSpace α]
            [MeasurableSingletonClass α] (ψ : Ω → α) (a : α) (δ Z : ℝ)
            (hδ0 : 0 < δ) (hδ1 : δ < 1) (hL : 0 < Real.log (1/(2.4*δ)))
            (S : ℕ → Ω → ℝ)
            (hE : ∀ n : ℕ, MeasurableSet {ω | τ ω ≤ n ∧ ψ ω = a})
            (hS : ∀ n, Integrable (S n) μ)
            (hmean : ∀ n, (∫ ω, S n ω ∂μ) ≤ Z)
            (hR : ∀ n, Integrable (fun ω => Real.exp (-S n ω)) μ)
            (hRone : ∀ n, (∫ ω, Real.exp (-S n ω) ∂μ) = 1)
            (hRE : ∀ n : ℕ, (∫ ω in {ω | τ ω ≤ n ∧ ψ ω = a}, Real.exp (-S n ω) ∂μ) =
                ν.real {ω | τ ω ≤ n ∧ ψ ω = a})
            (hp : ENNReal.ofReal (1-δ) ≤ μ {ω | τ ω < ⊤ ∧ ψ ω = a})
            (hq : ∀ n : ℕ, ν.real {ω | τ ω ≤ n ∧ ψ ω = a} ≤ δ) :
            Real.log (1/(2.4*δ))/36 ≤ Z := by
            classical
            have tangent (Test : Ω → ℝ) (hTest : Integrable Test μ)
                (hR : Integrable (fun ω => Real.exp (-Test ω)) μ) (hRone : (∫ ω, Real.exp (-Test ω) ∂μ) = 1)
                (E : Set Ω) (hE : MeasurableSet E) (lam B : ℝ) (hlam : 0 ≤ lam) (hB : 0 < B) :
                lam * μ.real E ≤ (∫ ω, Test ω ∂μ) + Real.log B +
                (1 + (Real.exp lam-1)*(∫ ω in E, Real.exp (-Test ω) ∂μ))/B - 1 := by
              let I : Ω → ℝ := E.indicator (fun _ => 1)
              let R : Ω → ℝ := fun ω => Real.exp (-Test ω)
              let T : Ω → ℝ := fun ω => R ω + (Real.exp lam - 1) * E.indicator R ω
              have hI : Integrable I μ := (integrable_const 1).indicator hE
              have hT : Integrable T μ := hR.add ((hR.indicator hE).const_mul _)
              have hTeq (ω : Ω) : T ω = Real.exp (-Test ω + lam * I ω) := by
                dsimp [T,R,I]
                by_cases hω : ω ∈ E
                · simp only [Set.indicator_of_mem hω, mul_one]
                  rw [Real.exp_add]
                  ring
                · simp [hω]
              have hpt (ω : Ω) : lam * I ω ≤ Test ω + Real.log B + T ω / B - 1 := by
                have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-Test ω+lam*I ω)) hB)
                rw [Real.log_div (Real.exp_ne_zero _) hB.ne', Real.log_exp] at h
                rw [hTeq]
                linarith
              have hi := integral_mono (hI.const_mul lam)
                (((hTest.add (integrable_const _)).add (hT.div_const B)).sub (integrable_const 1)) hpt
              have hIi : (∫ ω, I ω ∂μ) = μ.real E := by
                dsimp [I]
                rw [integral_indicator hE]
                simp
              have hTi : (∫ ω, T ω ∂μ) = 1 + (Real.exp lam-1)*(∫ ω in E, Real.exp (-Test ω) ∂μ) := by
                dsimp [T]
                rw [integral_add hR ((hR.indicator hE).const_mul _), integral_const_mul,
                  integral_indicator hE, hRone]
              rw [integral_const_mul] at hi
              change lam * (∫ ω, I ω ∂μ) ≤ ∫ ω, Test ω + Real.log B + T ω / B - 1 ∂μ at hi
              rw [integral_sub (f := fun ω => Test ω + Real.log B + T ω / B) (g := fun _ => (1 : ℝ))
                  ((hTest.add (integrable_const _)).add (hT.div_const B)) (integrable_const (1 : ℝ)),
                integral_add (f := fun ω => Test ω + Real.log B) (g := fun ω => T ω / B)
                  (hTest.add (integrable_const _)) (hT.div_const B),
                integral_add (f := Test) (g := fun _ => Real.log B) hTest (integrable_const (Real.log B)),
                integral_div, hIi, hTi] at hi
              simpa using hi
            let E : ℕ → Set Ω := fun n => {ω | τ ω ≤ n ∧ ψ ω = a}
            have hmono : Monotone E := by
              intro m n hmn ω hω
              exact ⟨hω.1.trans (by exact_mod_cast hmn), hω.2⟩
            have hcover : (⋃ n, E n) = {ω | τ ω < ⊤ ∧ ψ ω = a} := by
              ext ω
              constructor
              · intro hω
                obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hω
                exact ⟨lt_of_le_of_lt hn.1 (by simp), hn.2⟩
              · rintro ⟨ht,ha⟩
                generalize hv : τ ω = v at ht
                cases v using ENat.recTopCoe with
                | top => simp at ht
                | coe m =>
                  exact Set.mem_iUnion.mpr ⟨m, by simp [E,hv,ha]⟩
            have hlimit (lam R : ℝ) (hlam : 0 ≤ lam)
                (hbound : ∀ n, lam * μ.real (E n) ≤ R) : lam*(1-δ) ≤ R := by
              have hR0 : 0 ≤ R := (mul_nonneg hlam (measureReal_nonneg)).trans (hbound 0)
              have hupper : ENNReal.ofReal lam * μ (⋃ n, E n) ≤ ENNReal.ofReal R := by
                rw [hmono.measure_iUnion, ENNReal.mul_iSup]
                apply iSup_le
                intro n
                rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E n)), ← ENNReal.ofReal_mul hlam]
                exact ENNReal.ofReal_le_ofReal (hbound n)
              have hh : ENNReal.ofReal (lam*(1-δ)) ≤ ENNReal.ofReal R := by
                rw [ENNReal.ofReal_mul hlam]
                have hh : ENNReal.ofReal lam * ENNReal.ofReal (1-δ) ≤ ENNReal.ofReal lam * μ (⋃ n, E n) := by
                  gcongr
                  rw [hcover]
                  exact hp
                exact hh.trans hupper
              exact (ENNReal.ofReal_le_ofReal_iff hR0).mp hh
            have htangent (n : ℕ) (lam B : ℝ) (hlam : 0 ≤ lam) (hB : 0 < B) :=
              tangent (S n) (hS n) (hR n) (hRone n) (E n) (hE n) lam B hlam hB
            by_cases hd : δ ≤ 1/4
            · let lam : ℝ := Real.log (1/δ)
              have hlam : 0 ≤ lam := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
              have hexp : Real.exp lam = 1/δ := Real.exp_log (by positivity)
              have hbound (n : ℕ) : lam * μ.real (E n) ≤ Z + Real.log 2 := by
                have ht := htangent n lam 2 hlam (by norm_num)
                rw [hRE n, hexp] at ht
                have hmul : (1/δ-1)*ν.real (E n) ≤ (1/δ-1)*δ :=
                  mul_le_mul_of_nonneg_left (hq n) (by rw [le_sub_iff_add_le, zero_add, le_div_iff₀ hδ0]; linarith)
                have he : (1/δ-1)*δ = 1-δ := by field_simp <;> ring
                rw [he] at hmul
                have hm := hmean n
                linarith
              have hlim := hlimit lam (Z+Real.log 2) hlam hbound
              have hlog4 : 2*Real.log 2 ≤ lam := by
                have harg : (2:ℝ)^2 ≤ 1/δ := by rw [le_div_iff₀ hδ0]; nlinarith
                have hh := Real.log_le_log (by norm_num : (0:ℝ)<2^2) harg
                simpa only [Real.log_pow, Nat.cast_ofNat] using hh
              have hLL : Real.log (1/(2.4*δ)) ≤ lam := by
                apply Real.log_le_log (by positivity)
                apply one_div_le_one_div_of_le hδ0
                nlinarith
              have hm : δ*lam ≤ (1/4)*lam := mul_le_mul_of_nonneg_right hd hlam
              linarith
            · have hd : (1/4:ℝ) ≤ δ := by linarith
              have hexp : Real.exp (1/6:ℝ) ≤ 6/5 := by
                have hh := Real.exp_bound_div_one_sub_of_interval (x := (1/6:ℝ)) (by norm_num) (by norm_num)
                norm_num at hh ⊢
                exact hh
              have hbound (n : ℕ) : (1/6:ℝ)*μ.real (E n) ≤ Z + δ/5 := by
                have ht := htangent n (1/6) 1 (by norm_num) (by norm_num)
                rw [hRE n] at ht
                have hq0 : 0 ≤ ν.real (E n) := measureReal_nonneg
                have hmul : (Real.exp (1/6:ℝ)-1)*ν.real (E n) ≤ δ/5 := by
                  nlinarith [hq n]
                have hm := hmean n
                norm_num at ht
                linarith
              have hlim := hlimit (1/6) (Z+δ/5) (by norm_num) hbound
              have hδsmall : δ < 5/12 := by
                have hh : 1 < 1/(2.4*δ) := (Real.log_pos_iff (by positivity)).mp hL
                have hh' := (lt_div_iff₀ (by positivity : 0 < 2.4*δ)).mp hh
                norm_num at hh'
                linarith
              have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1/(2.4*δ))
              by_cases hd' : δ ≤ 1/3
              · have harg : 1/(2.4*δ) ≤ 5/3 := by rw [div_le_iff₀ (by positivity)]; nlinarith
                linarith
              · have hd' : (1/3:ℝ) ≤ δ := by linarith
                have harg : 1/(2.4*δ) ≤ 5/4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
                linarith
          have predictZero (k : ℕ) (ν : BanditAlgorithm.StochasticBandit k) (π : BanditAlgorithm.BanditPolicy k)
            (hpre : ∀ n, (BanditAlgorithm.banditTrajMeasure ν π).map (BanditAlgorithm.banditTrajPrefix k n) =
              BanditAlgorithm.banditMeasure ν π n)
            (hInt : ∀ (n : ℕ) (g : Fin k × ℝ → ℝ), Measurable g →
              (∀ a, Integrable (fun x => g (a,x)) (ν.P a)) →
              Integrable (fun p : BanditAlgorithm.BanditHistory k n × (Fin k × ℝ) => g p.2)
                (BanditAlgorithm.banditMeasure ν π n ⊗ₘ BanditAlgorithm.banditStepKernel ν π n))
            (g : Fin k × ℝ → ℝ) (hg : Measurable g)
            (hga : ∀ a, Integrable (fun x => g (a,x)) (ν.P a))
            (hzero : ∀ a, (∫ x, g (a,x) ∂ν.P a) = 0) (n : ℕ) (T : Set (ℕ → Fin k × ℝ))
            (hT : MeasurableSet[BanditAlgorithm.banditFiltration k n] T) :
            Integrable (fun ω => if ω ∈ T then g (ω n) else 0) (BanditAlgorithm.banditTrajMeasure ν π) ∧
              (∫ ω, if ω ∈ T then g (ω n) else 0 ∂BanditAlgorithm.banditTrajMeasure ν π) = 0 := by
            classical
            let μ := BanditAlgorithm.banditTrajMeasure ν π
            have hpair (n : ℕ) : μ.map (fun ω => (BanditAlgorithm.banditTrajPrefix k n ω, ω n)) =
                BanditAlgorithm.banditMeasure ν π n ⊗ₘ BanditAlgorithm.banditStepKernel ν π n := by
              have hh := congrArg (fun ρ => ρ.map (fun h : BanditAlgorithm.BanditHistory k (n+1) =>
                (Fin.init h, h (Fin.last n)))) (hpre (n+1))
              rw [Measure.map_map (by fun_prop) BanditAlgorithm.measurable_banditTrajPrefix,
                BanditAlgorithm.banditMeasure,
                Measure.map_map (by fun_prop) BanditAlgorithm.measurable_banditHistorySnoc] at hh
              have he : (fun h : BanditAlgorithm.BanditHistory k (n+1) => (Fin.init h, h (Fin.last n))) ∘
                  (fun p : BanditAlgorithm.BanditHistory k n × (Fin k × ℝ) => Fin.snoc p.1 p.2) = id := by
                funext p
                simp
              rw [he, Measure.map_id] at hh
              exact hh
            have hstepzero (n : ℕ) (h : BanditAlgorithm.BanditHistory k n) :
                (∫ z, g z ∂BanditAlgorithm.banditStepKernel ν π n h) = 0 := by
              have hi : Integrable g (BanditAlgorithm.banditStepKernel ν π n h) := by
                change Integrable g ((π.select n ⊗ₖ (BanditAlgorithm.banditRewardKernel ν).comap Prod.snd measurable_snd) h)
                apply (ProbabilityTheory.integrable_compProd_iff hg.aestronglyMeasurable).2
                refine ⟨Filter.Eventually.of_forall (fun a => hga a), ?_⟩
                change Integrable (fun a : Fin k => ∫ x, ‖g (a,x)‖ ∂ν.P a) (π.select n h)
                refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
                rw [hasFiniteIntegral_iff_enorm, lintegral_fintype]
                apply ENNReal.sum_lt_top.mpr
                intro a ha
                exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)
              rw [BanditAlgorithm.banditStepKernel, ProbabilityTheory.integral_compProd hi]
              change (∫ a, ∫ x, g (a,x) ∂ν.P a ∂π.select n h) = 0
              simp only [hzero, integral_zero]
            have hpredict (n : ℕ) (T : Set (ℕ → Fin k × ℝ))
                (hT : MeasurableSet[BanditAlgorithm.banditFiltration k n] T) :
                Integrable (fun ω => if ω ∈ T then g (ω n) else 0) μ ∧
                (∫ ω, if ω ∈ T then g (ω n) else 0 ∂μ) = 0 := by
              obtain ⟨D,hD,hDT⟩ := MeasurableSpace.measurableSet_comap.mp hT
              let F : BanditAlgorithm.BanditHistory k n × (Fin k × ℝ) → ℝ :=
                fun p => if p.1 ∈ D then g p.2 else 0
              have hF : Measurable F := (hg.comp measurable_snd).ite
                (hD.preimage measurable_fst) measurable_const
              have hFi : Integrable F (BanditAlgorithm.banditMeasure ν π n ⊗ₘ BanditAlgorithm.banditStepKernel ν π n) := by
                apply (hInt n g hg hga).norm.mono' hF.aestronglyMeasurable
                filter_upwards with p
                dsimp [F]
                split_ifs <;> simp
              have he : (fun ω => if ω ∈ T then g (ω n) else 0) =
                  F ∘ (fun ω => (BanditAlgorithm.banditTrajPrefix k n ω, ω n)) := by
                funext ω
                dsimp [F]
                rw [← hDT]
                rfl
              have hFm : Integrable F (μ.map (fun ω => (BanditAlgorithm.banditTrajPrefix k n ω, ω n))) := by
                rw [hpair]
                exact hFi
              constructor
              · rw [he]
                exact (integrable_map_measure (μ := μ) (f := fun ω => (BanditAlgorithm.banditTrajPrefix k n ω, ω n))
                  (g := F) hF.aestronglyMeasurable
                  (BanditAlgorithm.measurable_banditTrajPrefix.prodMk (measurable_pi_apply n)).aemeasurable).mp hFm
              · rw [he]
                change (∫ ω, F (BanditAlgorithm.banditTrajPrefix k n ω, ω n) ∂μ) = 0
                rw [← integral_map (μ := μ) (φ := fun ω => (BanditAlgorithm.banditTrajPrefix k n ω, ω n))
                  (f := F)
                  (BanditAlgorithm.measurable_banditTrajPrefix.prodMk (measurable_pi_apply n)).aemeasurable hF.aestronglyMeasurable, hpair, Measure.integral_compProd hFi]
                have hh (h : BanditAlgorithm.BanditHistory k n) :
                    (∫ z, F (h,z) ∂BanditAlgorithm.banditStepKernel ν π n h) = 0 := by
                  dsimp [F]
                  by_cases hd : h ∈ D
                  · simp only [hd, ↓reduceIte, hstepzero]
                  · simp [hd]
                simp only [hh, integral_zero]
            exact hpredict n T hT
          have sumInnovation (k : ℕ) (μ : Measure (ℕ → Fin k × ℝ)) [IsProbabilityMeasure μ]
            (τ : (ℕ → Fin k × ℝ) → ℕ∞) (hτ : BanditAlgorithm.IsBanditStoppingTime τ)
            (a : Fin k) (ell cent : Fin k × ℝ → ℝ) (K : ℝ)
            (hrel : ∀ z, ell z = cent z + K * (if z.1 = a then 1 else 0))
            (hpred : ∀ t : ℕ, Integrable (fun ω => if (t : ℕ∞) < τ ω then cent (ω t) else 0) μ ∧
              (∫ ω, if (t : ℕ∞) < τ ω then cent (ω t) else 0 ∂μ) = 0) (n : ℕ) :
            let T := fun ω => ∑ t ∈ Finset.range n, if (t : ℕ∞) < τ ω then ell (ω t) else 0
            Integrable T μ ∧ (∫ ω, T ω ∂μ) =
              K * ∑ t ∈ Finset.range n, μ.real {ω | (t : ℕ∞) < τ ω ∧ (ω t).1 = a} := by
            classical
            let C : ℕ → Set (ℕ → Fin k × ℝ) := fun t => {ω | (t : ℕ∞) < τ ω ∧ (ω t).1 = a}
            let S : ℕ → (ℕ → Fin k × ℝ) → ℝ := fun n ω => ∑ t ∈ Finset.range n,
              if (t : ℕ∞) < τ ω then ell (ω t) else 0
            have hC (t : ℕ) : MeasurableSet (C t) :=
              (BanditAlgorithm.banditFiltration k |>.le t _ (hτ.measurableSet_gt t)).inter
                ((measurable_fst.comp (measurable_pi_apply t)) (measurableSet_singleton _))
            have hincr (t : ℕ) :
                Integrable (fun ω => if (t : ℕ∞) < τ ω then ell (ω t) else 0) μ ∧
                (∫ ω, if (t : ℕ∞) < τ ω then ell (ω t) else 0 ∂μ) = K * μ.real (C t) := by
              have hci : Integrable ((C t).indicator (fun _ => (1 : ℝ))) μ := (integrable_const 1).indicator (hC t)
              have hcv : (∫ ω, (C t).indicator (fun _ => (1 : ℝ)) ω ∂μ) = μ.real (C t) := by
                rw [integral_indicator (hC t)]
                simp
              have he : (fun ω => if (t : ℕ∞) < τ ω then ell (ω t) else 0) =
                  (fun ω => if (t : ℕ∞) < τ ω then cent (ω t) else 0) +
                  (fun ω => K * (C t).indicator (fun _ => (1 : ℝ)) ω) := by
                funext ω
                by_cases ht : (t : ℕ∞) < τ ω
                · simp only [ht, ↓reduceIte, Pi.add_apply, hrel]
                  by_cases ha : (ω t).1 = a <;> simp [C,ht,ha]
                · simp [C,ht]
              constructor
              · rw [he]
                exact (hpred t).1.add (hci.const_mul K)
              · rw [he]
                change (∫ ω, (if (t : ℕ∞) < τ ω then cent (ω t) else 0) + K*(C t).indicator (fun _ => (1 : ℝ)) ω ∂μ) = _
                rw [integral_add (f := fun ω => if (t : ℕ∞) < τ ω then cent (ω t) else 0)
                  (g := fun ω => K*(C t).indicator (fun _ => (1 : ℝ)) ω) (hpred t).1 (hci.const_mul K), (hpred t).2]
                rw [integral_const_mul K, hcv, zero_add]
            have hSi (n : ℕ) : Integrable (S n) μ :=
              integrable_finset_sum _ (fun t _ => (hincr t).1)
            have hSm (n : ℕ) : (∫ ω, S n ω ∂μ) = K * ∑ t ∈ Finset.range n, μ.real (C t) := by
              dsimp [S]
              rw [integral_finset_sum _ (fun t _ => (hincr t).1)]
              simp_rw [(hincr _).2]
              rw [Finset.mul_sum]
            exact ⟨hSi n,hSm n⟩
          have gaussianInfo (k : ℕ) (v : ℝ≥0) (hv : 0 < v) (c : ℝ) (hc : 0 < c)
            (m : Fin k → ℝ) (a : Fin k) (hma : m a = 0)
            (ν ν' : BanditAlgorithm.StochasticBandit k)
            (hν : ∀ b, ν.P b = gaussianReal (m b) v)
            (hν' : ∀ b, ν'.P b = gaussianReal (m b - if b = a then 2*c else 0) v)
            (hshift : ∀ m Δ : ℝ, gaussianReal (m-Δ) v =
              (gaussianReal m v).withDensity (fun x => ENNReal.ofReal (Real.exp (-Δ/(v:ℝ)*(x-m+Δ/2))))) :
            let K : ℝ := 2*c^2/(v:ℝ)
            let ell : Fin k × ℝ → ℝ := fun z => if z.1 = a then (2*c/(v:ℝ))*(z.2+c) else 0
            let cent : Fin k × ℝ → ℝ := fun z => if z.1 = a then (2*c/(v:ℝ))*z.2 else 0
            Measurable ell ∧ Measurable cent ∧
              (∀ b, Integrable (fun x => cent (b,x)) (ν.P b)) ∧
              (∀ b, (∫ x, cent (b,x) ∂ν.P b) = 0) ∧
              (∀ z, ell z = cent z + K*(if z.1 = a then 1 else 0)) ∧
              (∀ b, ν'.P b = (ν.P b).withDensity (fun x => ENNReal.ofReal (Real.exp (-ell (b,x))))) := by
            classical
            let K : ℝ := 2*c^2/(v:ℝ)
            let ell : Fin k × ℝ → ℝ := fun z => if z.1 = a then (2*c/(v:ℝ))*(z.2+c) else 0
            let cent : Fin k × ℝ → ℝ := fun z => if z.1 = a then (2*c/(v:ℝ))*z.2 else 0
            have hell : Measurable ell := by
              exact (measurable_const.mul (measurable_snd.add_const c)).ite
                (measurable_fst (measurableSet_singleton a)) measurable_const
            have hcent : Measurable cent := by
              exact (measurable_const.mul measurable_snd).ite
                (measurable_fst (measurableSet_singleton a)) measurable_const
            have hrel (z : Fin k × ℝ) : ell z = cent z + K*(if z.1 = a then 1 else 0) := by
              dsimp [ell,cent,K]
              split_ifs <;> ring
            have hcentI (b : Fin k) : Integrable (fun x => cent (b,x)) (ν.P b) := by
              rw [hν b]
              dsimp [cent]
              by_cases hb : b = a
              · simp only [hb, eq_self_iff_true, ite_true, hma]
                exact ((memLp_id_gaussianReal 1).integrable (by norm_num)).const_mul _
              · simp only [hb, ↓reduceIte]
                exact integrable_zero _ _ _
            have hcentZ (b : Fin k) : (∫ x, cent (b,x) ∂ν.P b) = 0 := by
              rw [hν b]
              dsimp [cent]
              by_cases hb : b = a
              · simp only [hb, eq_self_iff_true, ite_true, hma]
                rw [integral_const_mul]
                change (2*c/(v:ℝ))*(∫ x, x ∂gaussianReal 0 v) = 0
                rw [integral_id_gaussianReal, mul_zero]
              · simp [hb]
            have hrewards (b : Fin k) : ν'.P b = (ν.P b).withDensity
                (fun x => ENNReal.ofReal (Real.exp (-ell (b,x)))) := by
              rw [hν' b, hν b]
              by_cases hb : b = a
              · simp only [hb, eq_self_iff_true, ite_true, hma, zero_sub]
                rw [show -(2*c) = (0:ℝ)-2*c by ring, hshift]
                congr 1
                funext x
                dsimp [ell]
                simp only [eq_self_iff_true, ite_true]
                congr 2
                ring
              · simp only [hb, ↓reduceIte, sub_zero]
                dsimp [ell]
                simp [hb, withDensity_one]
            exact ⟨hell,hcent,hcentI,hcentZ,hrel,hrewards⟩
          have hround (z : ℤ) :
              ⌈(z : ℝ) / 2⌉ + ⌊(z : ℝ) / 2⌋ = z ∧
              0 ≤ ⌈(z : ℝ) / 2⌉ - ⌊(z : ℝ) / 2⌋ ∧
              ⌈(z : ℝ) / 2⌉ - ⌊(z : ℝ) / 2⌋ ≤ 1 := by
            obtain ⟨k, hk | hk⟩ := Int.even_or_odd' z
            · rw [hk]
              have he : ((2 * k : ℤ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
              rw [he, Int.ceil_intCast, Int.floor_intCast]
              omega
            · rw [hk]
              have he : ((2 * k + 1 : ℤ) : ℝ) / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
              rw [he]
              have hceil : ⌈(k : ℝ) + 1 / 2⌉ = k + 1 := by
                rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
              have hfloor : ⌊(k : ℝ) + 1 / 2⌋ = k := by
                rw [Int.floor_eq_iff]; constructor <;> linarith
              rw [hceil, hfloor]
              omega
          let φ : ℤ → ℤ := fun t => t * (t - 1)
          have hφ0 (t : ℤ) : 0 ≤ φ t := by
            dsimp [φ]
            by_cases ht : 1 ≤ t
            · exact mul_nonneg (by omega) (by omega)
            · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          have hquad (a b u v : ℤ) (hs : u + v = a + b) (hlo : -1 ≤ u - v)
              (hhi : u - v ≤ 1) : φ u + φ v ≤ φ a + φ b := by
            dsimp [φ]
            have hh : (u - v) ^ 2 ≤ 1 := by nlinarith
            by_cases hab : a = b
            · subst b
              have huv : u = a ∧ v = a := by omega
              rcases huv with ⟨rfl,rfl⟩
              omega
            · have hab' : 1 ≤ (a - b)^2 := by
                have : a - b ≤ -1 ∨ 1 ≤ a - b := by omega
                rcases this with h | h <;> nlinarith
              have hs2 := congrArg (fun t : ℤ => t ^ 2) hs
              nlinarith only [hh, hab', hs2, hs]
          have hquad_strict (a b u v : ℤ) (hs : u + v = a + b) (hlo : -1 ≤ u - v)
              (hhi : u - v ≤ 1) (hab : a - b ≤ -2 ∨ 2 ≤ a - b) :
              φ u + φ v < φ a + φ b := by
            dsimp [φ]
            have hh : (u - v) ^ 2 ≤ 1 := by nlinarith
            have hab' : 4 ≤ (a - b)^2 := by rcases hab with h | h <;> nlinarith
            have hs2 := congrArg (fun t : ℤ => t ^ 2) hs
            nlinarith only [hh, hab', hs2, hs]
          let q : (Fin d → ℤ) → ℤ := fun x =>
            (∑ i, φ (x i - 1)) + ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), φ (x i - x j)
          have hq0 (x : Fin d → ℤ) : 0 ≤ q x := by
            dsimp [q]
            exact add_nonneg (Finset.sum_nonneg fun _ _ => hφ0 _)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hφ0 _)
          have hslack (x y : Fin d → ℤ) :
              (q (midCeil x y) + q (midFloor x y) < q x + q y) ∨
              (midCeil x y = x ∧ midFloor x y = y) ∨
              (midCeil x y = y ∧ midFloor x y = x) := by
            let u := midCeil x y
            let v := midFloor x y
            have hr (i : Fin d) : u i + v i = x i + y i ∧ 0 ≤ u i - v i ∧ u i - v i ≤ 1 :=
              hround (x i + y i)
            have hcoord (i : Fin d) : φ (u i - 1) + φ (v i - 1) ≤ φ (x i - 1) + φ (y i - 1) :=
              hquad _ _ _ _ (by have := (hr i).1; omega) (by have := (hr i).2; omega)
                (by have := (hr i).2; omega)
            have hpair (i j : Fin d) : φ (u i - u j) + φ (v i - v j) ≤
                φ (x i - x j) + φ (y i - y j) :=
              hquad _ _ _ _ (by have := (hr i).1; have := (hr j).1; omega)
                (by have := (hr i).2; have := (hr j).2; omega)
                (by have := (hr i).2; have := (hr j).2; omega)
            have hcs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcoord i)
            have hps := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
              Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ.filter (fun j => i < j)) => hpair i j))
            simp only [Finset.sum_add_distrib] at hcs hps
            by_cases hfar : ∃ i, x i - y i ≤ -2 ∨ 2 ≤ x i - y i
            · obtain ⟨i, hi⟩ := hfar
              have hstrict := hquad_strict (x i - 1) (y i - 1) (u i - 1) (v i - 1)
                (by have := (hr i).1; omega) (by have := (hr i).2; omega)
                (by have := (hr i).2; omega) (by omega)
              have hcs' := Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) => hcoord i)
                ⟨i, Finset.mem_univ i, hstrict⟩
              simp only [Finset.sum_add_distrib] at hcs'
              left
              dsimp [q]
              linarith
            · push_neg at hfar
              by_cases hmix : (∃ i, x i - y i = 1) ∧ ∃ j, x j - y j = -1
              · obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hmix
                have hij : i ≠ j := by intro he; subst j; omega
                have hs : ∃ a b : Fin d, a < b ∧ φ (u a - u b) + φ (v a - v b) <
                    φ (x a - x b) + φ (y a - y b) := by
                  rcases lt_or_gt_of_ne hij with hij | hji
                  · refine ⟨i,j,hij, hquad_strict _ _ _ _ ?_ ?_ ?_ ?_⟩
                    · have := (hr i).1; have := (hr j).1; omega
                    · have := (hr i).2; have := (hr j).2; omega
                    · have := (hr i).2; have := (hr j).2; omega
                    · omega
                  · refine ⟨j,i,hji, hquad_strict _ _ _ _ ?_ ?_ ?_ ?_⟩
                    · have := (hr i).1; have := (hr j).1; omega
                    · have := (hr i).2; have := (hr j).2; omega
                    · have := (hr i).2; have := (hr j).2; omega
                    · omega
                obtain ⟨a,b,hab,hs⟩ := hs
                have hab' : b ∈ Finset.univ.filter (fun j => a < j) := by simp [hab]
                have hrow := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ.filter (fun j => a < j)) => hpair a j)
                  ⟨b, hab', hs⟩
                have hps' := Finset.sum_lt_sum
                  (fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum
                    (fun j (_ : j ∈ Finset.univ.filter (fun j => i < j)) => hpair i j))
                  ⟨a, Finset.mem_univ a, hrow⟩
                simp only [Finset.sum_add_distrib] at hps'
                left
                dsimp [q]
                linarith
              · right
                by_cases hpos : ∃ i, x i - y i = 1
                · left
                  have hneg : ∀ i, x i - y i ≠ -1 := by simpa [hpos] using hmix
                  have he (i : Fin d) : u i = x i ∧ v i = y i := by
                    have := hr i
                    have := hfar i
                    have := hneg i
                    omega
                  exact ⟨funext fun i => (he i).1, funext fun i => (he i).2⟩
                · right
                  have hpos' : ∀ i, x i - y i ≠ 1 := by simpa using hpos
                  have he (i : Fin d) : u i = y i ∧ v i = x i := by
                    have := hr i
                    have := hfar i
                    have := hpos' i
                    omega
                  exact ⟨funext fun i => (he i).1, funext fun i => (he i).2⟩
          have hconv (p : (Fin d → ℤ) → ℝ) (hp : ∀ x, -2*c ≤ p x ∧ p x ≤ 0) :
              LNatConvexOn d N (fun x => 4*c*(q x : ℝ) + p x) := by
            intro x _ y _
            rcases hslack x y with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
            · have hi : q (midCeil x y) + q (midFloor x y) + 1 ≤ q x + q y := by omega
              have hir : (q (midCeil x y) : ℝ) + (q (midFloor x y) : ℝ) + 1 ≤
                  (q x : ℝ) + (q y : ℝ) := by exact_mod_cast hi
              have := (hp (midCeil x y)).2
              have := (hp (midFloor x y)).2
              have := (hp x).1
              have := (hp y).1
              nlinarith [mul_nonneg (show 0 ≤ 4*c by positivity)
                (show 0 ≤ (q x : ℝ) + (q y : ℝ) - (q (midCeil x y) : ℝ) - (q (midFloor x y) : ℝ) - 1 by linarith)]
            · rw [h1,h2]
            · rw [h1,h2]; linarith
          let pvertex : ℕ → Fin d → ℤ := fun t i => if i.val < t then 2 else 1
          have hqvertex (t : ℕ) : q (pvertex t) = 0 := by
            dsimp [q]
            have h1 : ∀ i : Fin d, φ (pvertex t i - 1) = 0 := by
              intro i
              dsimp [pvertex]
              split_ifs <;> norm_num [φ]
            have h2 : ∀ i j : Fin d, i < j → φ (pvertex t i - pvertex t j) = 0 := by
              intro i j hij
              dsimp [pvertex]
              split_ifs with hi hj hj <;> try norm_num [φ]
              have : i.val < j.val := hij
              omega
            simp only [h1, Finset.sum_const_zero, zero_add]
            apply Finset.sum_eq_zero
            intro i _
            apply Finset.sum_eq_zero
            intro j hj
            exact h2 i j (Finset.mem_filter.mp hj).2
          have hpvertex_inj : Function.Injective (fun t : Fin (d+1) => pvertex t.val) := by
            intro s t hst
            apply Fin.ext
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · have hs : s.val < d := by omega
              have hh := congrFun hst ⟨s.val, hs⟩
              dsimp [pvertex] at hh
              simp only [lt_self_iff_false, ↓reduceIte, h] at hh
              omega
            · have ht : t.val < d := by omega
              have hh := congrFun hst ⟨t.val, ht⟩
              dsimp [pvertex] at hh
              simp only [lt_self_iff_false, ↓reduceIte, h] at hh
              omega
          let pert : Fin (d+1) → (Fin d → ℤ) → ℝ := fun t x =>
            if x = pvertex t.val ∧ t.val ≠ 0 then -2*c else if x = pvertex 0 then -c else 0
          let F : Fin (d+1) → (Fin d → ℤ) → ℝ := fun t x => 4*c*(q x : ℝ) + pert t x
          have hpert (t : Fin (d+1)) (x : Fin d → ℤ) : -2*c ≤ pert t x ∧ pert t x ≤ 0 := by
            dsimp [pert]
            split_ifs <;> constructor <;> linarith
          have hFconv (t : Fin (d+1)) : LNatConvexOn d N (F t) := hconv _ (hpert t)
          have hFvertex (t : Fin (d+1)) : F t (pvertex t.val) = if t.val = 0 then -c else -2*c := by
            dsimp [F, pert]
            rw [hqvertex]
            by_cases ht : t.val = 0 <;> simp [ht]
          have hFgap (t : Fin (d+1)) (x : Fin d → ℤ) (hx : x ≠ pvertex t.val) :
              F t (pvertex t.val) + c ≤ F t x := by
            rw [hFvertex]
            have hq : 0 ≤ (q x : ℝ) := by exact_mod_cast hq0 x
            dsimp [F, pert]
            simp only [hx, false_and, ↓reduceIte]
            by_cases ht : t.val = 0
            · simp only [ht, ↓reduceIte]
              have hx' : x ≠ pvertex 0 := ht ▸ hx
              simp only [hx', ↓reduceIte]
              nlinarith
            · simp only [ht, ↓reduceIte]
              split_ifs <;> nlinarith
          let avertex : Fin (d+1) → Fin (N^d) := fun t => finFunctionFinEquiv
            (fun i : Fin d => if i.val < t.val then (⟨1, by omega⟩ : Fin N) else ⟨0, by omega⟩)
          have hptvertex (t : Fin (d+1)) : ptOf (avertex t) = pvertex t.val := by
            funext i
            simp only [ptOf, avertex, Equiv.symm_apply_apply, pvertex]
            split_ifs <;> norm_num
          have hptinj : Function.Injective (@ptOf d N) := by
            intro a b h
            apply finFunctionFinEquiv.symm.injective
            funext i
            apply Fin.ext
            have hi := congrFun h i
            dsimp [ptOf] at hi
            omega
          have havertinj : Function.Injective avertex := by
            intro s t h
            apply hpvertex_inj
            simpa only [← hptvertex] using congrArg ptOf h
          let v : ℝ≥0 := σ^2
          have hv : v ≠ 0 := by dsimp [v]; positivity
          have hvr : (v : ℝ) ≠ 0 := by exact_mod_cast hv
          have hgauss (m : ℝ) : BanditAlgorithm.IsSubgaussianBandit σ
              { P := fun _ : Fin 1 => gaussianReal m v, prob := fun _ => inferInstance } := by
            constructor
            · intro i
              exact (memLp_id_gaussianReal 1).integrable (by norm_num)
            · intro i
              have hm : BanditAlgorithm.banditArmMean
                  { P := fun _ : Fin 1 => gaussianReal m v, prob := fun _ => inferInstance } i = m :=
                integral_id_gaussianReal
              rw [hm]
              refine ⟨?_, ?_⟩
              · intro t
                have hi := integrable_exp_mul_gaussianReal (μ := m) (v := v) t
                have he : (fun x : ℝ => Real.exp (t * (x-m))) =
                    fun x => Real.exp (-t*m) * Real.exp (t*x) := by
                  funext x
                  rw [← Real.exp_add]
                  congr 1
                  ring
                rw [he]
                exact hi.const_mul _
              · intro t
                change (∫ x, Real.exp (t * (x-m)) ∂gaussianReal m v) ≤ _
                have he : (fun x : ℝ => Real.exp (t * (x-m))) =
                    fun x => Real.exp (-t*m) * Real.exp (t*x) := by
                  funext x
                  rw [← Real.exp_add]
                  congr 1
                  ring
                rw [he, integral_const_mul]
                change Real.exp (-t*m) * mgf id (gaussianReal m v) t ≤ _
                rw [mgf_id_gaussianReal, ← Real.exp_add]
                apply le_of_eq
                congr 1
                dsimp [v]
                push_cast
                ring
          have hshift (m Δ : ℝ) : gaussianReal (m-Δ) v =
              (gaussianReal m v).withDensity
                (fun x => ENNReal.ofReal (Real.exp (-Δ/(v:ℝ)*(x-m+Δ/2)))) := by
            rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
              ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
            congr 1
            funext x
            dsimp [gaussianPDF, gaussianPDFReal]
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            simp only [mul_assoc]
            rw [← Real.exp_add]
            congr 1
            field_simp [hvr]
            <;> ring
          let model : Fin (d+1) → BanditAlgorithm.StochasticBandit (N^d) := fun t =>
            { P := fun a => ProbabilityTheory.gaussianReal (F t (ptOf a)) v
              prob := fun _ => inferInstance }
          have hmean (t : Fin (d+1)) (a : Fin (N^d)) :
              BanditAlgorithm.banditArmMean (model t) a = F t (ptOf a) :=
            ProbabilityTheory.integral_id_gaussianReal
          have hmodel (t : Fin (d+1)) : model t ∈ MCc d N σ c := by
            refine ⟨⟨?_, F t, hFconv t, hmean t⟩, avertex t, ?_⟩
            · constructor
              · intro a
                exact (hgauss (F t (ptOf a))).1 0
              · intro a
                exact (hgauss (F t (ptOf a))).2 0
            · intro a ha
              rw [hmean, hmean, hptvertex]
              apply hFgap t
              intro he
              apply ha
              exact hptinj (he.trans (hptvertex t).symm)
          have hdiff (j : Fin d) (a : Fin (N^d)) :
              F (Fin.succ j) (ptOf a) = F 0 (ptOf a) - if a = avertex (Fin.succ j) then 2*c else 0 := by
            have hj : (Fin.succ j : Fin (d+1)) ≠ 0 := Fin.succ_ne_zero j
            have hne : pvertex (Fin.succ j).val ≠ pvertex 0 := hpvertex_inj.ne hj
            have heq : ptOf a = pvertex (Fin.succ j).val ↔ a = avertex (Fin.succ j) := by
              rw [← hptvertex]
              exact hptinj.eq_iff
            have hjval : (Fin.succ j).val ≠ 0 := by change j.val+1 ≠ 0; omega
            change 4*c*(q (ptOf a) : ℝ) +
              (if ptOf a = pvertex (Fin.succ j).val ∧ (Fin.succ j).val ≠ 0 then -2*c
                else if ptOf a = pvertex 0 then -c else 0) =
              4*c*(q (ptOf a) : ℝ) +
              (if ptOf a = pvertex 0 ∧ (0 : ℕ) ≠ 0 then -2*c
                else if ptOf a = pvertex 0 then -c else 0) -
              (if a = avertex (Fin.succ j) then 2*c else 0)
            rw [if_neg (show ¬(ptOf a = pvertex 0 ∧ (0 : ℕ) ≠ 0) from fun h => h.2 rfl)]
            by_cases hx : ptOf a = pvertex (Fin.succ j).val
            · have hx0 : ptOf a ≠ pvertex 0 := by rw [hx]; exact hne
              rw [if_pos ⟨hx,hjval⟩, if_neg hx0, if_pos (heq.mp hx)]
              ring
            · rw [if_neg (fun h => hx h.1), if_neg (mt heq.mpr hx)]
              ring
          have core : ∃ ν₀ ∈ MCc d N σ c, ∃ X : Fin d → ℝ≥0∞,
              (∀ j, ENNReal.ofReal b ≤ X j) ∧ ∑ j, X j ≤ A.expCost ν₀ := by
            obtain ⟨hτ,hrec⟩ := hA.1
            let μ := BanditAlgorithm.banditTrajMeasure (model 0) A.sampling
            let arm : Fin d → Fin (N^d) := fun j => avertex (Fin.succ j)
            let C : Fin d → ℕ → Set (ℕ → Fin (N^d) × ℝ) :=
              fun j t => {ω | (t : ℕ∞) < A.stopping ω ∧ (ω t).1 = arm j}
            let X : Fin d → ℝ≥0∞ := fun j => ∑' t : ℕ, μ (C j t)
            haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
            have harm : Function.Injective arm := havertinj.comp (Fin.succ_injective d)
            have hsum : ∑ j, X j ≤ A.expCost (model 0) :=
              sumCounts (N^d) d μ A.stopping hτ arm harm
            refine ⟨model 0, hmodel 0, X, ?_, hsum⟩
            intro j
            by_cases hX : X j = ⊤
            · simp [hX]
            have hC (t : ℕ) : MeasurableSet (C j t) :=
              (BanditAlgorithm.banditFiltration (N^d) |>.le t _ (hτ.measurableSet_gt t)).inter
                ((measurable_fst.comp (measurable_pi_apply t)) (measurableSet_singleton _))
            have hbase : F 0 (ptOf (arm j)) = 0 := by
              have hne : pvertex (Fin.succ j).val ≠ pvertex 0 := hpvertex_inj.ne (Fin.succ_ne_zero j)
              change pvertex (j.val+1) ≠ pvertex 0 at hne
              rw [show arm j = avertex (Fin.succ j) from rfl, hptvertex]
              dsimp [F,pert]
              rw [hqvertex]
              simp [hne]
            let μ' := BanditAlgorithm.banditTrajMeasure (model (Fin.succ j)) A.sampling
            haveI : IsProbabilityMeasure μ' := by dsimp [μ']; infer_instance
            let K : ℝ := 2*c^2/(v:ℝ)
            let ell : Fin (N^d) × ℝ → ℝ := fun z => if z.1 = arm j then (2*c/(v:ℝ))*(z.2+c) else 0
            let cent : Fin (N^d) × ℝ → ℝ := fun z => if z.1 = arm j then (2*c/(v:ℝ))*z.2 else 0
            obtain ⟨hell,hcent,hcentI,hcentZ,hrel,hrew⟩ := gaussianInfo (N^d) v (by positivity) c hc
              (fun a => F 0 (ptOf a)) (arm j) hbase (model 0) (model (Fin.succ j))
              (fun _ => rfl) (fun a => by change gaussianReal (F (Fin.succ j) (ptOf a)) v = _; rw [hdiff]) hshift
            have hpre (ν : BanditAlgorithm.StochasticBandit (N^d)) (n : ℕ) := prefixLaw (N^d) ν A.sampling n
            have hreward (a : Fin (N^d)) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
                (∫⁻ x, f x ∂(model (Fin.succ j)).P a) =
                  ∫⁻ x, f x * ENNReal.ofReal (Real.exp (-ell (a,x))) ∂(model 0).P a := by
              rw [hrew a]
              change (∫⁻ x, f x ∂((model 0).P a).withDensity
                (fun x => ENNReal.ofReal (Real.exp (-ell (a,x))))) = _
              rw [lintegral_withDensity_eq_lintegral_mul ((model 0).P a)
                (f := fun x => ENNReal.ofReal (Real.exp (-ell (a,x))))
                (ENNReal.measurable_ofReal.comp ((hell.comp measurable_prodMk_left).neg.exp)) hf]
              apply lintegral_congr
              intro x
              exact mul_comm _ _
            have hBdens (n : ℕ) := finDensity (N^d) (model 0) (model (Fin.succ j)) A.sampling
              (fun z => ENNReal.ofReal (Real.exp (-ell z)))
              (ENNReal.measurable_ofReal.comp hell.neg.exp) hreward n
            have hfin (n : ℕ) (s : Set (ℕ → Fin (N^d) × ℝ))
                (hs : MeasurableSet[BanditAlgorithm.banditFiltration (N^d) n] s) :
                μ' s = ∫⁻ ω in s, ENNReal.ofReal (Real.exp (-(∑ t ∈ Finset.range n, ell (ω t)))) ∂μ :=
              finiteRN (N^d) (model 0) (model (Fin.succ j)) A.sampling ell hell hpre hBdens n s hs
            let S : ℕ → (ℕ → Fin (N^d) × ℝ) → ℝ := fun n ω =>
              ∑ t ∈ Finset.range n, if (t : ℕ∞) < A.stopping ω then ell (ω t) else 0
            have hpred (t : ℕ) : Integrable (fun ω => if (t : ℕ∞) < A.stopping ω then cent (ω t) else 0) μ ∧
                (∫ ω, if (t : ℕ∞) < A.stopping ω then cent (ω t) else 0 ∂μ) = 0 := by
              simpa only [Set.mem_setOf_eq] using predictZero (N^d) (model 0) A.sampling (hpre (model 0))
                (fun n g hg hga => intJoint (N^d) n (model 0) A.sampling
                  (BanditAlgorithm.banditMeasure (model 0) A.sampling n) g hg hga)
                cent hcent hcentI hcentZ t {ω | (t : ℕ∞) < A.stopping ω} (hτ.measurableSet_gt t)
            have hSincr (n : ℕ) := sumInnovation (N^d) μ A.stopping hτ (arm j) ell cent K hrel hpred n
            have hS (n : ℕ) : Integrable (S n) μ := (hSincr n).1
            have hK : 0 < K := by dsimp [K]; positivity
            have hSmean (n : ℕ) : (∫ ω, S n ω ∂μ) ≤ K*(X j).toReal := by
              have hpartial : ENNReal.ofReal (∑ t ∈ Finset.range n, μ.real (C j t)) ≤ X j := by
                rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
                simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
                exact ENNReal.sum_le_tsum (Finset.range n)
              have hp : (∑ t ∈ Finset.range n, μ.real (C j t)) ≤ (X j).toReal := by
                have hh := ENNReal.toReal_mono hX hpartial
                rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => measureReal_nonneg))] at hh
                exact hh
              rw [(hSincr n).2]
              exact mul_le_mul_of_nonneg_left hp hK.le
            have hR (n : ℕ) := stoppedDensity μ μ' (BanditAlgorithm.banditFiltration (N^d))
              A.stopping hτ A.recommend hrec (avertex 0) (fun (t : ℕ) (ω : ℕ → Fin (N^d) × ℝ) => ell (ω t))
              (fun t => hell.comp (measurable_pi_apply t)) hfin n
            let E : ℕ → Set (ℕ → Fin (N^d) × ℝ) := fun n =>
              {ω | A.stopping ω ≤ n ∧ A.recommend ω = avertex 0}
            have hgood : MeasurableSet[hτ.measurableSpace] {ω | A.recommend ω = avertex 0} :=
              hrec (measurableSet_singleton _)
            have hE (n : ℕ) : MeasurableSet (E n) := by
              have hh : MeasurableSet[BanditAlgorithm.banditFiltration (N^d) n] (E n) := by
                convert hgood.2 n using 1
                ext ω
                exact and_comm
              exact (BanditAlgorithm.banditFiltration (N^d)).le n _ hh
            have hopt (t : Fin (d+1)) : ∀ a, a ≠ avertex t →
                BanditAlgorithm.banditArmMean (model t) (avertex t) + c ≤ BanditAlgorithm.banditArmMean (model t) a := by
              intro a ha
              rw [hmean, hmean, hptvertex]
              apply hFgap t
              intro he
              exact ha (hptinj (he.trans (hptvertex t).symm))
            have hpgood (t : Fin (d+1)) := (hA.2 (model t) (hmodel t)).2 (avertex t) (hopt t)
            have hq (n : ℕ) : μ'.real (E n) ≤ δ := by
              let G : Set (ℕ → Fin (N^d) × ℝ) := {ω | A.recommend ω = arm j}
              have hG : MeasurableSet G :=
                (hrec.mono hτ.measurableSpace_le le_rfl) (measurableSet_singleton _)
              have hGP : ENNReal.ofReal (1-δ) ≤ μ' G := (hpgood (Fin.succ j)).trans
                (measure_mono (fun ω hω => hω.2))
              have hd : Disjoint (E n) G := by
                apply Set.disjoint_left.mpr
                intro ω hω hω'
                have ha : (avertex (0 : Fin (d+1))) = avertex (Fin.succ j) := hω.2.symm.trans hω'
                exact (Fin.succ_ne_zero j) (havertinj ha).symm
              have hsumP : μ' (E n) + ENNReal.ofReal (1-δ) ≤ 1 := by
                calc
                  μ' (E n) + ENNReal.ofReal (1-δ) ≤ μ' (E n) + μ' G := add_le_add le_rfl hGP
                  _ = μ' (E n ∪ G) := (measure_union hd hG).symm
                  _ ≤ 1 := prob_le_one
              have hh := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hsumP
              rw [ENNReal.toReal_add (measure_ne_top μ' _) ENNReal.ofReal_ne_top,
                ENNReal.toReal_ofReal (by linarith : 0 ≤ 1-δ)] at hh
              norm_num at hh
              exact by change (μ' (E n)).toReal ≤ δ; linarith
            have htest : Real.log (1/(2.4*δ))/36 ≤ K*(X j).toReal :=
              sequentialTest μ μ' A.stopping A.recommend (avertex 0) δ (K*(X j).toReal)
                hδ0 hδ1 hL S hE hS hSmean (fun n => (hR n).1)
                (fun n => (hR n).2.1) (fun n => (hR n).2.2) (hpgood 0) hq
            have hident : K*b = Real.log (1/(2.4*δ))/36 := by
              dsimp [K,b,v]
              push_cast
              field_simp [ne_of_gt hc, ne_of_gt (NNReal.coe_pos.mpr hσ)]
              <;> ring
            have hbreal : b ≤ (X j).toReal := by
              by_contra h
              have hp := mul_pos hK (sub_pos.mpr (lt_of_not_ge h))
              nlinarith only [hident,htest,hp]
            exact (ENNReal.ofReal_le_ofReal hbreal).trans_eq (ENNReal.ofReal_toReal hX)
          obtain ⟨ν₀, hν₀, X, hX, hsum⟩ := core
          refine le_iSup₂_of_le ν₀ hν₀ ?_
          rw [hsplit, ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
          calc (d : ℝ≥0∞) * ENNReal.ofReal b = ∑ _j : Fin d, ENNReal.ofReal b := by
                simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ ∑ j, X j := Finset.sum_le_sum fun j _ => hX j
            _ ≤ A.expCost ν₀ := hsum
