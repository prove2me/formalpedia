-- Prove2me | solution 1 for SeqRankAgg.Optimality.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:46:02.614116+00:00
-- url     : https://prove2.me/submissions/78c5f493-8308-4d39-90ad-294580dc5026

import Mathlib
import Definitions.hex_cc.hex_fc.Def_SeqRankAgg_Optimality_Model

open MeasureTheory ProbabilityTheory Filter BanditAlgorithm
open scoped ENNReal

namespace L11Aux

section KeyLemma

variable {k : ℕ} (ν : StochasticBandit k) (π : BanditPolicy k)

lemma measurable_pair (n : ℕ) :
    Measurable (fun ω : ℕ → Fin k × ℝ => (banditTrajPrefix k n ω, ω n)) :=
  (measurable_banditTrajPrefix).prodMk (measurable_pi_apply n)

/-- law of (prefix, next coordinate) -/
lemma lintegral_pair_succ (m : ℕ) (f : BanditHistory k (m + 1) × (Fin k × ℝ) → ENNReal)
    (hf : Measurable f) :
    ∫⁻ ω, f (banditTrajPrefix k (m + 1) ω, ω (m + 1)) ∂(banditTrajMeasure ν π) =
      ∫⁻ ω, ∫⁻ y, f (banditTrajPrefix k (m + 1) ω, y)
        ∂(banditStepKernel ν π (m + 1) (banditTrajPrefix k (m + 1) ω)) ∂(banditTrajMeasure ν π) := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => Fin k × ℝ) (μ₀ := banditStepKernel ν π 0 fun t => t.elim0) (κ := banditTrajKernel ν π) (a := m)
  have hpre : ∀ ω : ℕ → Fin k × ℝ, banditTrajPrefix k (m + 1) ω = banditIicHistory k m (Preorder.frestrictLe m ω) := fun ω => rfl
  have h' : ((banditTrajMeasure ν π).map (Preorder.frestrictLe m)) ⊗ₘ banditTrajKernel ν π m =
      (banditTrajMeasure ν π).map (fun x => (Preorder.frestrictLe m x, x (m + 1))) := h
  clear h
  set μ := banditTrajMeasure ν π with hμ
  have hmeas_iic : Measurable (fun ω : ℕ → Fin k × ℝ => banditIicHistory k m (Preorder.frestrictLe m ω)) := by
    exact measurable_banditIicHistory.comp (Preorder.measurable_frestrictLe m)
  have h1 : ∫⁻ ω, f (banditTrajPrefix k (m + 1) ω, ω (m + 1)) ∂μ =
      ∫⁻ z, f (banditIicHistory k m z.1, z.2) ∂(μ.map (fun x => (Preorder.frestrictLe m x, x (m + 1)))) := by
    rw [lintegral_map]
    · rfl
    · exact hf.comp (measurable_banditIicHistory.comp measurable_fst |>.prodMk measurable_snd)
    · exact (Preorder.measurable_frestrictLe m).prodMk (measurable_pi_apply _)
  rw [h1, ← h', Measure.lintegral_compProd]
  · rw [lintegral_map]
    · congr 1
    · exact (hf.comp (measurable_banditIicHistory.comp measurable_fst |>.prodMk measurable_snd)).lintegral_kernel_prod_right'
    · exact Preorder.measurable_frestrictLe m
  · exact hf.comp (measurable_banditIicHistory.comp measurable_fst |>.prodMk measurable_snd)


lemma marginal_zero :
    (banditTrajMeasure ν π).map (fun ω => ω 0) = banditStepKernel ν π 0 (fun t => t.elim0) := by
  unfold banditTrajMeasure Kernel.trajMeasure
  have h0 : (fun ω : ℕ → Fin k × ℝ => ω 0) =
      (fun y : (Π i : Finset.Iic 0, Fin k × ℝ) => y ⟨0, by simp⟩) ∘ Preorder.frestrictLe 0 := rfl
  have hg : Measurable (fun y : (Π i : Finset.Iic 0, Fin k × ℝ) => y ⟨0, by simp⟩) := by fun_prop
  rw [h0, ← Measure.map_map hg (Preorder.measurable_frestrictLe 0),
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0)]
  simp only [Kernel.traj_map_frestrictLe]
  rw [Kernel.partialTraj_self, Measure.id_comp, Measure.map_map hg (by fun_prop)]
  have : ((fun y : (Π i : Finset.Iic 0, Fin k × ℝ) => y ⟨0, by simp⟩) ∘
      ⇑(MeasurableEquiv.piUnique fun i : Finset.Iic 0 => Fin k × ℝ).symm) = id := by
    funext x; rfl
  rw [this, Measure.map_id]


lemma lintegral_pair (n : ℕ) (f : BanditHistory k n × (Fin k × ℝ) → ENNReal)
    (hf : Measurable f) :
    ∫⁻ ω, f (banditTrajPrefix k n ω, ω n) ∂(banditTrajMeasure ν π) =
      ∫⁻ ω, ∫⁻ y, f (banditTrajPrefix k n ω, y)
        ∂(banditStepKernel ν π n (banditTrajPrefix k n ω)) ∂(banditTrajMeasure ν π) := by
  cases n with
  | zero =>
    have hp : ∀ ω : ℕ → Fin k × ℝ, banditTrajPrefix k 0 ω = (fun t => t.elim0) := fun ω =>
      funext fun t => t.elim0
    simp only [hp]
    rw [lintegral_const, measure_univ, mul_one]
    have : ∫⁻ ω, f ((fun t => t.elim0), ω 0) ∂(banditTrajMeasure ν π) =
        ∫⁻ y, f ((fun t => t.elim0), y) ∂((banditTrajMeasure ν π).map (fun ω => ω 0)) := by
      rw [lintegral_map]
      · exact hf.comp (measurable_const.prodMk measurable_id)
      · exact measurable_pi_apply 0
    rw [this, marginal_zero]
  | succ m => exact lintegral_pair_succ ν π m f hf

lemma pair_law (n : ℕ) :
    (banditTrajMeasure ν π).map (fun ω => (banditTrajPrefix k n ω, ω n)) =
      ((banditTrajMeasure ν π).map (banditTrajPrefix k n)) ⊗ₘ (banditStepKernel ν π n) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (measurable_pair n), Measure.lintegral_compProd hf,
    lintegral_pair ν π n f hf]
  rw [lintegral_map]
  · exact hf.lintegral_kernel_prod_right'
  · exact measurable_banditTrajPrefix


lemma integral_pair (n : ℕ) (g : BanditHistory k n × (Fin k × ℝ) → ℝ)
    (hg : Measurable g)
    (hint : Integrable (fun ω => g (banditTrajPrefix k n ω, ω n)) (banditTrajMeasure ν π)) :
    ∫ ω, g (banditTrajPrefix k n ω, ω n) ∂(banditTrajMeasure ν π) =
      ∫ ω, ∫ y, g (banditTrajPrefix k n ω, y)
        ∂(banditStepKernel ν π n (banditTrajPrefix k n ω)) ∂(banditTrajMeasure ν π) := by
  have hint' : Integrable g ((banditTrajMeasure ν π).map (fun ω => (banditTrajPrefix k n ω, ω n))) := by
    rw [integrable_map_measure hg.aestronglyMeasurable (measurable_pair n).aemeasurable]
    exact hint
  have h1 : ∫ ω, g (banditTrajPrefix k n ω, ω n) ∂(banditTrajMeasure ν π) =
      ∫ z, g z ∂((banditTrajMeasure ν π).map (fun ω => (banditTrajPrefix k n ω, ω n))) := by
    rw [integral_map (measurable_pair n).aemeasurable hg.aestronglyMeasurable]
  rw [pair_law ν π n] at hint' h1
  rw [h1, Measure.integral_compProd hint']
  rw [integral_map measurable_banditTrajPrefix.aemeasurable]
  exact hg.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable


lemma integrable_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hC x)

lemma condExp_pair (n : ℕ) (g : BanditHistory k n × (Fin k × ℝ) → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : ∀ z, |g z| ≤ C) :
    (banditTrajMeasure ν π)[fun ω => g (banditTrajPrefix k n ω, ω n) | banditFiltration k n]
      =ᵐ[banditTrajMeasure ν π]
      fun ω => ∫ y, g (banditTrajPrefix k n ω, y)
        ∂(banditStepKernel ν π n (banditTrajPrefix k n ω)) := by
  have hmeasF : Measurable (fun ω : ℕ → Fin k × ℝ => g (banditTrajPrefix k n ω, ω n)) :=
    hg.comp (measurable_pair n)
  have hintF : Integrable (fun ω : ℕ → Fin k × ℝ => g (banditTrajPrefix k n ω, ω n))
      (banditTrajMeasure ν π) := integrable_of_bdd _ _ hmeasF C (fun ω => hC _)
  set φ : BanditHistory k n → ℝ := fun h => ∫ y, g (h, y) ∂(banditStepKernel ν π n h) with hφ
  have hφm : Measurable φ := hg.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hφb : ∀ h, |φ h| ≤ C := by
    intro h
    have := norm_integral_le_of_norm_le_const (μ := banditStepKernel ν π n h) (f := fun y => g (h, y))
      (C := C) (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC (h, y))
    simpa [hφ, Real.norm_eq_abs] using this
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((banditFiltration k).le n) hintF
    (fun s _ _ => ?_) (fun s hs _ => ?_) ?_).symm
  · exact (integrable_of_bdd _ _ (hφm.comp measurable_banditTrajPrefix) C
      (fun ω => hφb _)).integrableOn
  · obtain ⟨B, hB, rfl⟩ := hs
    have hset : MeasurableSet (banditTrajPrefix k n ⁻¹' B) := measurable_banditTrajPrefix hB
    set G : BanditHistory k n × (Fin k × ℝ) → ℝ := fun z => B.indicator (fun _ => (1 : ℝ)) z.1 * g z with hG
    have hGm : Measurable G := (measurable_const.indicator hB |>.comp measurable_fst).mul hg
    have hGb : ∀ z, |G z| ≤ C := by
      intro z
      by_cases h : z.1 ∈ B
      · simpa [hG, h] using hC z
      · have := abs_nonneg (g z)
        have := hC z
        simp [hG, h]
        linarith
    have key := integral_pair ν π n G hGm
      (integrable_of_bdd _ _ (hGm.comp (measurable_pair n)) C (fun ω => hGb _))
    rw [← integral_indicator hset, ← integral_indicator hset]
    have e1 : (banditTrajPrefix k n ⁻¹' B).indicator (fun ω => g (banditTrajPrefix k n ω, ω n)) =
        fun ω => G (banditTrajPrefix k n ω, ω n) := by
      funext ω
      by_cases h : banditTrajPrefix k n ω ∈ B
      · simp [hG, h]
      · simp [hG, h]
    have e2 : (banditTrajPrefix k n ⁻¹' B).indicator (fun ω => φ (banditTrajPrefix k n ω)) =
        fun ω => ∫ y, G (banditTrajPrefix k n ω, y)
          ∂(banditStepKernel ν π n (banditTrajPrefix k n ω)) := by
      funext ω
      by_cases h : banditTrajPrefix k n ω ∈ B
      · simp [hG, hφ, h]
      · simp [hG, hφ, h]
    rw [e1, e2, key]
  · have hsm : StronglyMeasurable[banditFiltration k n]
        (fun ω => φ (banditTrajPrefix k n ω)) :=
      (hφm.comp (comap_measurable (banditTrajPrefix k n))).stronglyMeasurable
    exact hsm.aestronglyMeasurable


lemma integral_step (n : ℕ) (h : BanditHistory k n) (Φ : Fin k × ℝ → ℝ) (hΦ : Measurable Φ)
    (C : ℝ) (hC : ∀ z, |Φ z| ≤ C) :
    ∫ y, Φ y ∂(banditStepKernel ν π n h) =
      ∫ a, ∫ x, Φ (a, x) ∂(ν.P a) ∂(π.select n h) := by
  unfold banditStepKernel
  rw [integral_compProd]
  · rfl
  · exact integrable_of_bdd _ _ hΦ C hC

end KeyLemma

end L11Aux

open L11Aux SeqRankAgg.Optimality

section LR

variable {m : ℕ} (M : CompModel m)

noncomputable def stp (θ : Fin m → ℝ) (y : Fin (numPairs m) × ℝ) : ℝ :=
  Real.log (M.f (pairOf m y.1) θ (decide (y.2 = 1)))

lemma measurable_stp (θ : Fin m → ℝ) : Measurable (stp M θ) := by
  have : stp M θ = fun y => if y.2 = 1 then Real.log (M.f (pairOf m y.1) θ true)
      else Real.log (M.f (pairOf m y.1) θ false) := by
    funext y; by_cases h : y.2 = 1 <;> simp [stp, h]
  rw [this]
  refine Measurable.ite (measurable_snd (measurableSet_singleton (1 : ℝ))) ?_ ?_
  · exact (measurable_of_countable
      (fun a : Fin (numPairs m) => Real.log (M.f (pairOf m a) θ true))).comp measurable_fst
  · exact (measurable_of_countable
      (fun a : Fin (numPairs m) => Real.log (M.f (pairOf m a) θ false))).comp measurable_fst

lemma loglik_eq {n : ℕ} (h : BanditHistory (numPairs m) n) (θ : Fin m → ℝ) :
    loglik M h θ = ∑ t, stp M θ (h t) := rfl

lemma measurable_loglik (n : ℕ) (θ : Fin m → ℝ) :
    Measurable (fun h : BanditHistory (numPairs m) n => loglik M h θ) := by
  simp only [loglik_eq]
  exact Finset.measurable_sum _ fun t _ => (measurable_stp M θ).comp (measurable_pi_apply t)

noncomputable def LRh (θ θ' : Fin m → ℝ) (n : ℕ) (h : BanditHistory (numPairs m) n) : ℝ :=
  Real.exp (loglik M h θ' - loglik M h θ)

noncomputable def rr (θ θ' : Fin m → ℝ) (y : Fin (numPairs m) × ℝ) : ℝ :=
  Real.exp (stp M θ' y - stp M θ y)

lemma measurable_LRh (θ θ' : Fin m → ℝ) (n : ℕ) : Measurable (LRh M θ θ' n) :=
  ((measurable_loglik M n θ').sub (measurable_loglik M n θ)).exp

lemma measurable_rr (θ θ' : Fin m → ℝ) : Measurable (rr M θ θ') :=
  ((measurable_stp M θ').sub (measurable_stp M θ)).exp

noncomputable def Bd (θ θ' : Fin m → ℝ) : ℝ :=
  ∑ a : Fin (numPairs m), ∑ b : Bool,
    |Real.log (M.f (pairOf m a) θ' b) - Real.log (M.f (pairOf m a) θ b)|

lemma stp_diff_le (θ θ' : Fin m → ℝ) (y : Fin (numPairs m) × ℝ) :
    |stp M θ' y - stp M θ y| ≤ Bd M θ θ' := by
  unfold stp Bd
  have h1 : |Real.log (M.f (pairOf m y.1) θ' (decide (y.2 = 1))) -
      Real.log (M.f (pairOf m y.1) θ (decide (y.2 = 1)))| ≤
      ∑ b : Bool, |Real.log (M.f (pairOf m y.1) θ' b) - Real.log (M.f (pairOf m y.1) θ b)| :=
    Finset.single_le_sum (f := fun b : Bool =>
      |Real.log (M.f (pairOf m y.1) θ' b) - Real.log (M.f (pairOf m y.1) θ b)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun a : Fin (numPairs m) => ∑ b : Bool,
      |Real.log (M.f (pairOf m a) θ' b) - Real.log (M.f (pairOf m a) θ b)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)

lemma LRh_pos (θ θ' : Fin m → ℝ) (n : ℕ) (h : BanditHistory (numPairs m) n) :
    0 < LRh M θ θ' n h := Real.exp_pos _

lemma LRh_le (θ θ' : Fin m → ℝ) (n : ℕ) (h : BanditHistory (numPairs m) n) :
    LRh M θ θ' n h ≤ Real.exp (n * Bd M θ θ') := by
  unfold LRh
  apply Real.exp_le_exp.mpr
  rw [loglik_eq, loglik_eq, ← Finset.sum_sub_distrib]
  calc ∑ t, (stp M θ' (h t) - stp M θ (h t)) ≤ ∑ t : Fin n, Bd M θ θ' :=
        Finset.sum_le_sum fun t _ => (le_abs_self _).trans (stp_diff_le M θ θ' _)
    _ = n * Bd M θ θ' := by simp

lemma rr_le (θ θ' : Fin m → ℝ) (y : Fin (numPairs m) × ℝ) :
    rr M θ θ' y ≤ Real.exp (Bd M θ θ') :=
  Real.exp_le_exp.mpr ((le_abs_self _).trans (stp_diff_le M θ θ' y))

lemma LR_succ (θ θ' : Fin m → ℝ) (n : ℕ) (ω : ℕ → Fin (numPairs m) × ℝ) :
    LRh M θ θ' (n + 1) (banditTrajPrefix _ (n + 1) ω) =
      LRh M θ θ' n (banditTrajPrefix _ n ω) * rr M θ θ' (ω n) := by
  unfold LRh rr
  rw [← Real.exp_add]
  congr 1
  rw [loglik_eq, loglik_eq, loglik_eq, loglik_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [banditTrajPrefix, Fin.coe_castSucc, Fin.val_last]
  ring

lemma integral_rr_arm (θ θ' : Fin m → ℝ) (a : Fin (numPairs m)) :
    ∫ x, rr M θ θ' (a, x) ∂(M.armLaw θ a) = 1 := by
  haveI := M.armProb θ a
  set fT := M.f (pairOf m a) θ true
  set fF := M.f (pairOf m a) θ false
  set gT := M.f (pairOf m a) θ' true
  set gF := M.f (pairOf m a) θ' false
  have hfT : 0 < fT := M.pos _ _ _
  have hfF : 0 < fF := M.pos _ _ _
  have hs : fT + fF = 1 := M.sum_one _ _
  have hs' : gT + gF = 1 := M.sum_one _ _
  have e : (fun x => rr M θ θ' (a, x)) =
      fun x => gF / fF + (gT / fT - gF / fF) * Set.indicator {1} (fun _ => (1 : ℝ)) x := by
    funext x
    unfold rr stp
    by_cases h : x = 1
    · simp only [h, decide_true, Set.indicator_of_mem (Set.mem_singleton (1 : ℝ))]
      rw [Real.exp_sub, Real.exp_log (M.pos _ _ _), Real.exp_log (M.pos _ _ _)]
      ring
    · have : x ∉ ({1} : Set ℝ) := h
      simp only [h, decide_false, Set.indicator_of_notMem this]
      rw [Real.exp_sub, Real.exp_log (M.pos _ _ _), Real.exp_log (M.pos _ _ _)]
      ring
  rw [e, integral_add (integrable_const _), integral_const, integral_const_mul,
    integral_indicator (measurableSet_singleton _)]
  · simp only [setIntegral_const, smul_eq_mul, mul_one, probReal_univ, one_smul]
    rw [Measure.real, M.armLaw_one, ENNReal.toReal_ofReal hfT.le]
    have hfF' : fF = 1 - fT := by linarith
    have hgF' : gF = 1 - gT := by linarith
    rw [hfF', hgF']
    have : (1 - fT) ≠ 0 := by linarith
    field_simp
    ring
  · exact ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton _)).const_mul _

lemma integral_rr_step (θ θ' : Fin m → ℝ) (A : BanditPolicy (numPairs m)) (n : ℕ)
    (h : BanditHistory (numPairs m) n) :
    ∫ y, rr M θ θ' y ∂(banditStepKernel (bandit M θ) A n h) = 1 := by
  rw [integral_step (bandit M θ) A n h (rr M θ θ') (measurable_rr M θ θ')
    (Real.exp (Bd M θ θ')) (fun z => by
      rw [abs_of_pos (show 0 < rr M θ θ' z from Real.exp_pos _)]; exact rr_le M θ θ' z)]
  have : ∀ a, ∫ x, rr M θ θ' (a, x) ∂((bandit M θ).P a) = 1 := fun a =>
    integral_rr_arm M θ θ' a
  simp only [this, integral_const, smul_eq_mul, mul_one, probReal_univ]

lemma martingale_LR (θ θ' : Fin m → ℝ) (A : BanditPolicy (numPairs m)) :
    Martingale (fun n ω => LRh M θ θ' n (banditTrajPrefix _ n ω)) (banditFiltration _)
      (banditTrajMeasure (bandit M θ) A) := by
  have hint : ∀ n, Integrable (fun ω => LRh M θ θ' n (banditTrajPrefix _ n ω))
      (banditTrajMeasure (bandit M θ) A) := fun n =>
    integrable_of_bdd _ _ ((measurable_LRh M θ θ' n).comp measurable_banditTrajPrefix)
      (Real.exp (n * Bd M θ θ')) (fun ω => by
        rw [abs_of_pos (LRh_pos M θ θ' n _)]; exact LRh_le M θ θ' n _)
  refine martingale_nat ?_ hint fun n => ?_
  · intro n
    exact ((measurable_LRh M θ θ' n).comp
      (comap_measurable (banditTrajPrefix (numPairs m) n))).stronglyMeasurable
  · have e : (fun ω => LRh M θ θ' (n + 1) (banditTrajPrefix _ (n + 1) ω)) =
        fun ω => (fun z : BanditHistory (numPairs m) n × (Fin (numPairs m) × ℝ) =>
          LRh M θ θ' n z.1 * rr M θ θ' z.2) (banditTrajPrefix _ n ω, ω n) := by
      funext ω; exact LR_succ M θ θ' n ω
    rw [e]
    have hc := condExp_pair (bandit M θ) A n
      (fun z : BanditHistory (numPairs m) n × (Fin (numPairs m) × ℝ) =>
          LRh M θ θ' n z.1 * rr M θ θ' z.2)
      (((measurable_LRh M θ θ' n).comp measurable_fst).mul
        ((measurable_rr M θ θ').comp measurable_snd))
      (Real.exp (n * Bd M θ θ') * Real.exp (Bd M θ θ')) (fun z => by
        rw [abs_of_pos (mul_pos (LRh_pos M θ θ' n _) (show 0 < rr M θ θ' z.2 from Real.exp_pos _))]
        exact mul_le_mul (LRh_le M θ θ' n _) (rr_le M θ θ' _) (Real.exp_pos _).le
          (Real.exp_pos _).le)
    refine (hc.trans (Filter.Eventually.of_forall fun ω => ?_)).symm
    simp only
    rw [integral_const_mul, integral_rr_step, mul_one]

end LR

theorem solution {m : ℕ} (hm : 1 ≤ m) (M : CompModel m)
    (ρ : (Fin m → ℝ) → ℝ≥0∞)
    (hA1 : A1 ρ) (hA2 : A2 ρ) (hA3 : A3 M ρ)
    (hA4 : A4 M ρ) (hA5 : A5 ρ) (hA7 : A7 M ρ)
    (θ θ' : Fin m → ℝ) (hne : θ' ≠ θ)
    (A : BanditAlgorithm.BanditPolicy (numPairs m))
    (T : Trajectory m → ℕ∞) (hT : BanditAlgorithm.IsBanditStoppingTime T)
    (τ : ℕ) (threshold : ℝ) (hthreshold : 0 < threshold) :
    BanditAlgorithm.banditTrajMeasure (bandit M θ) A
      {ω | let n := (min (T ω) (τ : ℕ∞)).untopD τ
        threshold ≤ loglikTraj M n ω θ' - loglikTraj M n ω θ} ≤
      ENNReal.ofReal (Real.exp (-threshold)) := by
  set μ := BanditAlgorithm.banditTrajMeasure (bandit M θ) A
  set F : ℕ → (ℕ → Fin (numPairs m) × ℝ) → ℝ :=
    fun n ω => LRh M θ θ' n (banditTrajPrefix _ n ω) with hF
  have hmart : Martingale F (banditFiltration _) μ := martingale_LR M θ θ' A
  set ε : NNReal := ⟨Real.exp threshold, (Real.exp_pos _).le⟩ with hε
  have hmax := maximal_ineq hmart.submartingale
    (fun n ω => (LRh_pos M θ θ' n _).le) (ε := ε) τ
  set S := {ω | (ε : ℝ) ≤ (Finset.range (τ + 1)).sup' Finset.nonempty_range_add_one
      fun k => F k ω} with hS
  have hsub : {ω | let n := (min (T ω) (τ : ℕ∞)).untopD τ
        threshold ≤ loglikTraj M n ω θ' - loglikTraj M n ω θ} ⊆ S := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    have hle : (min (T ω) (τ : ℕ∞)).untopD τ ≤ τ := by
      generalize T ω = t
      induction t using ENat.recTopCoe with
      | top => simp
      | coe k =>
        by_cases hk : k ≤ τ
        · rw [min_eq_left (by exact_mod_cast hk)]; simpa using hk
        · rw [min_eq_right (by exact_mod_cast (le_of_not_ge hk))]; simp
    show (ε : ℝ) ≤ _
    refine le_trans ?_ (Finset.le_sup' (fun k => F k ω)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
    show Real.exp threshold ≤ Real.exp _
    exact Real.exp_le_exp.mpr hω
  have hint1 : ∫ ω, F τ ω ∂μ = 1 := by
    have h0 := hmart.setIntegral_eq (Nat.zero_le τ) (MeasurableSet.univ)
    simp only [Measure.restrict_univ] at h0
    rw [← h0]
    simp [hF, LRh, loglik]
  have hSle : ∫ ω in S, F τ ω ∂μ ≤ 1 := by
    rw [← hint1]
    apply setIntegral_le_integral (hmart.integrable τ)
    exact Filter.Eventually.of_forall fun ω => (LRh_pos M θ θ' τ _).le
  have hμS : (ε : ℝ≥0∞) * μ S ≤ 1 := by
    refine hmax.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hSle
  calc μ _ ≤ μ S := measure_mono hsub
    _ ≤ (ε : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact hμS
    _ = ENNReal.ofReal (Real.exp (-threshold)) := by
        rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
        congr 1
        rw [hε]; exact (ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le).symm
