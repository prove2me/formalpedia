-- Prove2me | solution 1 for NegativeDP.Switching.InH_ge
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:20:51.735637+00:00
-- url     : https://prove2.me/submissions/cc5ae13b-96db-420e-ba31-36928f0c7a0e

import Definitions.hex_a4.hex_16.Def_NegativeDP_Switching_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan)

namespace NegativeDP.Switching

variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

lemma measurable_stepLoss (P : Problem S A) (ρ : Plan (S := S) (A := A)) (n : ℕ) :
    Measurable (stepLoss P ρ n) := by
  haveI := P.q_markov
  haveI := ρ.κ_markov n
  have h1 : Measurable (fun p : S × A => ∫⁻ t, ENNReal.ofReal (-P.r (p.1, p.2, t)) ∂P.q p) := by
    refine Measurable.lintegral_kernel_prod_right
      (f := fun (p : S × A) (t : S) => ENNReal.ofReal (-P.r (p.1, p.2, t))) ?_
    exact ENNReal.measurable_ofReal.comp (P.r_measurable.comp (by fun_prop)).neg
  have h2 : Measurable (fun x : Hist S A n × A =>
      ∫⁻ t, ENNReal.ofReal (-P.r (x.1.2, x.2, t)) ∂P.q (x.1.2, x.2)) :=
    h1.comp (by fun_prop)
  exact Measurable.lintegral_kernel_prod_right (κ := ρ.κ n)
    (f := fun h a => ∫⁻ t, ENNReal.ofReal (-P.r (h.2, a, t)) ∂P.q (h.2, a)) h2

lemma stepLoss_congr (P : Problem S A) (ρ ρ' : Plan (S := S) (A := A)) (n : ℕ)
    (h : Hist S A n) (hκ : ρ.κ n h = ρ'.κ n h) : stepLoss P ρ n h = stepLoss P ρ' n h := by
  simp only [stepLoss, hκ]

lemma map_congr_apply {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (κ₁ κ₂ : Kernel X Y) (f : Y → Z) (a : X) (H : κ₁ a = κ₂ a) :
    κ₁.map f a = κ₂.map f a := by
  by_cases hf : Measurable f
  · rw [Kernel.map_apply _ hf, Kernel.map_apply _ hf, H]
  · rw [Kernel.map_of_not_measurable _ hf, Kernel.map_of_not_measurable _ hf]

lemma stepKernel_congr (P : Problem S A) (ρ ρ' : Plan (S := S) (A := A)) (n : ℕ)
    (h : Hist S A n) (hκ : ρ.κ n h = ρ'.κ n h) :
    stepKernel P ρ n h = stepKernel P ρ' n h := by
  have := ρ.κ_markov n
  have := ρ'.κ_markov n
  have := P.q_markov
  have : IsMarkovKernel (nextKernel P n) := by unfold nextKernel; infer_instance
  simp only [stepKernel]
  apply map_congr_apply
  ext s hs
  rw [Kernel.compProd_apply hs, Kernel.compProd_apply hs, Kernel.prod_apply,
    Kernel.prod_apply, hκ]

lemma contKernel_succ_lintegral (P : Problem S A) (ρ : Plan (S := S) (A := A)) :
    ∀ (k : ℕ) (f : (m : ℕ) → Hist S A m → ℝ≥0∞), (∀ m, Measurable (f m)) →
    ∀ (n : ℕ) (h : Hist S A n),
    ∫⁻ h', f (n + (k + 1)) h' ∂contKernel P ρ n (k + 1) h =
      ∫⁻ h1, (∫⁻ h', f (n + 1 + k) h' ∂contKernel P ρ (n + 1) k h1) ∂stepKernel P ρ n h := by
  intro k
  induction k with
  | zero =>
    intro f hf n h
    show ∫⁻ h', f (n + 1) h' ∂(stepKernel P ρ n ∘ₖ Kernel.id) h =
      ∫⁻ h1, (∫⁻ h', f (n + 1) h' ∂(Kernel.id : Kernel (Hist S A (n + 1)) _) h1)
        ∂stepKernel P ρ n h
    rw [Kernel.comp_id]
    congr 1
    funext h1
    rw [Kernel.id_apply, lintegral_dirac' _ (hf _)]
  | succ k ih =>
    intro f hf n h
    have hg : ∀ m, Measurable (fun x : Hist S A m => ∫⁻ y, f (m + 1) y ∂stepKernel P ρ m x) :=
      fun m => (hf (m + 1)).lintegral_kernel
    have e1 : ∫⁻ h', f (n + (k + 1 + 1)) h' ∂contKernel P ρ n (k + 1 + 1) h
        = ∫⁻ h'', (∫⁻ y, f (n + (k + 1) + 1) y ∂stepKernel P ρ (n + (k + 1)) h'')
            ∂contKernel P ρ n (k + 1) h :=
      Kernel.lintegral_comp (stepKernel P ρ (n + (k + 1))) (contKernel P ρ n (k + 1)) h
        (hf (n + (k + 1) + 1))
    rw [e1]
    refine (ih (fun m x => ∫⁻ y, f (m + 1) y ∂stepKernel P ρ m x) hg n h).trans ?_
    congr 1
    funext h1
    exact (Kernel.lintegral_comp (stepKernel P ρ (n + 1 + k)) (contKernel P ρ (n + 1) k) h1
      (hf (n + 1 + k + 1))).symm

/-- The continuation loss: `contReturn = -U`. -/
noncomputable def U (P : Problem S A) (ρ : Plan (S := S) (A := A)) (n : ℕ)
    (h : Hist S A n) : ℝ≥0∞ :=
  ∑' k : ℕ, ∫⁻ h', stepLoss P ρ (n + k) h' ∂contKernel P ρ n k h

lemma contReturn_eq (P : Problem S A) (ρ : Plan (S := S) (A := A)) (n : ℕ) (h : Hist S A n) :
    contReturn P ρ n h = -((U P ρ n h : ℝ≥0∞) : EReal) := rfl

lemma measurable_U (P : Problem S A) (ρ : Plan (S := S) (A := A)) (n : ℕ) :
    Measurable (U P ρ n) :=
  Measurable.ennreal_tsum fun k => (measurable_stepLoss P ρ (n + k)).lintegral_kernel

lemma U_rec (P : Problem S A) (ρ : Plan (S := S) (A := A)) (n : ℕ) (h : Hist S A n) :
    U P ρ n h = stepLoss P ρ n h + ∫⁻ h1, U P ρ (n + 1) h1 ∂stepKernel P ρ n h := by
  unfold U
  rw [tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · show ∫⁻ h', stepLoss P ρ n h' ∂(Kernel.id : Kernel (Hist S A n) _) h = _
    rw [Kernel.id_apply, lintegral_dirac' _ (measurable_stepLoss P ρ n)]
  · rw [lintegral_tsum (fun k => ((measurable_stepLoss P ρ (n + 1 + k)).lintegral_kernel).aemeasurable)]
    congr 1
    funext k
    exact contKernel_succ_lintegral P ρ k (stepLoss P ρ) (measurable_stepLoss P ρ) n h

lemma contKernel_start (P : Problem S A) (ρ : Plan (S := S) (A := A)) (s : S) :
    ∀ (k : ℕ) (f : (m : ℕ) → Hist S A m → ℝ≥0∞), (∀ m, Measurable (f m)) →
    ∫⁻ h', f (0 + k) h' ∂contKernel P ρ 0 k (Hist.start s) =
      ∫⁻ h', f k h' ∂historyLaw P ρ s k := by
  intro k
  induction k with
  | zero =>
    intro f hf
    show ∫⁻ h', f 0 h' ∂(Kernel.id : Kernel (Hist S A 0) _) (Hist.start s) =
      ∫⁻ h', f 0 h' ∂(Measure.dirac (Hist.start s))
    rw [Kernel.id_apply]
  | succ k ih =>
    intro f hf
    have hg : ∀ m, Measurable (fun x : Hist S A m => ∫⁻ y, f (m + 1) y ∂stepKernel P ρ m x) :=
      fun m => (hf (m + 1)).lintegral_kernel
    have e1 : ∫⁻ h', f (0 + (k + 1)) h' ∂contKernel P ρ 0 (k + 1) (Hist.start s)
        = ∫⁻ h'', (∫⁻ y, f (0 + k + 1) y ∂stepKernel P ρ (0 + k) h'')
            ∂contKernel P ρ 0 k (Hist.start s) :=
      Kernel.lintegral_comp (stepKernel P ρ (0 + k)) (contKernel P ρ 0 k) (Hist.start s)
        (hf (0 + k + 1))
    rw [e1]
    refine (ih (fun m x => ∫⁻ y, f (m + 1) y ∂stepKernel P ρ m x) hg).trans ?_
    show ∫⁻ x, (∫⁻ y, f (k + 1) y ∂stepKernel P ρ k x) ∂historyLaw P ρ s k =
      ∫⁻ h', f (k + 1) h' ∂(historyLaw P ρ s k).bind (stepKernel P ρ k)
    rw [Measure.lintegral_bind (stepKernel P ρ k).measurable.aemeasurable
      (hf (k + 1)).aemeasurable]

lemma telescope (P : Problem S A) (π : Plan (S := S) (A := A)) (s : S)
    (W : (n : ℕ) → Hist S A n → ℝ≥0∞) (hW : ∀ n, Measurable (W n))
    (hstep : ∀ n h, stepLoss P π n h + ∫⁻ h1, W (n + 1) h1 ∂stepKernel P π n h ≤ W n h) :
    ∀ N, (∑ j ∈ Finset.range N, stageLoss P π s j) + ∫⁻ h, W N h ∂historyLaw P π s N
      ≤ W 0 (Hist.start s) := by
  intro N
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    show ∫⁻ h, W 0 h ∂Measure.dirac (Hist.start s) ≤ _
    rw [lintegral_dirac' _ (hW 0)]
  | succ N ih =>
    refine le_trans ?_ ih
    rw [Finset.sum_range_succ, add_assoc]
    refine add_le_add le_rfl ?_
    show ∫⁻ h, stepLoss P π N h ∂historyLaw P π s N +
        ∫⁻ h, W (N + 1) h ∂(historyLaw P π s N).bind (stepKernel P π N) ≤ _
    rw [Measure.lintegral_bind (stepKernel P π N).measurable.aemeasurable (hW _).aemeasurable,
      ← lintegral_add_left (measurable_stepLoss P π N)]
    exact lintegral_mono (fun h => hstep N h)

lemma I_eq (P : Problem S A) (ρ : Plan (S := S) (A := A)) (s : S) :
    I P ρ s = -((U P ρ 0 (Hist.start s) : ℝ≥0∞) : EReal) := by
  have : ∑' n, stageLoss P ρ s n = U P ρ 0 (Hist.start s) :=
    tsum_congr fun k => (contKernel_start P ρ s k (stepLoss P ρ) (measurable_stepLoss P ρ)).symm
  show -((∑' n, stageLoss P ρ s n : ℝ≥0∞) : EReal) = _
  rw [this]

end NegativeDP.Switching

namespace NegativeDP.Switching
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan)
variable {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

lemma r9_lintegral_step (P : Problem S A) (π : Plan (S := S) (A := A)) (n : ℕ)
    (F : Hist S A (n + 1) → ℝ≥0∞) (hF : Measurable F) (h : Hist S A n) :
    ∫⁻ h', F h' ∂stepKernel P π n h =
      ∫⁻ a, ∫⁻ t, F (Hist.snoc h a t) ∂P.q (h.2, a) ∂π.κ n h := by
  haveI := π.κ_markov n
  haveI := P.q_markov
  haveI : IsMarkovKernel (nextKernel P n) := by unfold nextKernel; infer_instance
  have hs : Measurable (fun x : (Hist S A n × A) × S => Hist.snoc x.1.1 x.1.2 x.2) := by
    unfold Hist.snoc
    fun_prop
  have hG := hF.comp hs
  have hi : Measurable (fun x : Hist S A n × A =>
      ∫⁻ t, F (Hist.snoc x.1 x.2 t) ∂nextKernel P n x) :=
    hG.lintegral_kernel_prod_right'
  calc
    _ = ∫⁻ x, F (Hist.snoc x.1.1 x.1.2 x.2)
        ∂((Kernel.id ×ₖ π.κ n) ⊗ₖ (nextKernel P n).comap Prod.snd measurable_snd) h :=
      Kernel.lintegral_map _ hs h hF
    _ = ∫⁻ ha, ∫⁻ t, F (Hist.snoc ha.1 ha.2 t)
        ∂nextKernel P n ha ∂(Kernel.id ×ₖ π.κ n) h := by
      simpa only [Kernel.comap_apply, Function.comp_apply] using
        Kernel.lintegral_compProd (Kernel.id ×ₖ π.κ n)
          ((nextKernel P n).comap Prod.snd measurable_snd) h hG
    _ = ∫⁻ a, ∫⁻ t, F (Hist.snoc h a t) ∂nextKernel P n (h, a) ∂π.κ n h :=
      Kernel.lintegral_id_prod hi _ h
    _ = _ := by
      simp only [nextKernel, Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]

lemma r9_step_loss (P : Problem S A) (π : Plan (S := S) (A := A)) (n : ℕ)
    (W : Hist S A (n + 1) → ℝ≥0∞) (hW : Measurable W) (h : Hist S A n) :
    stepOp P π n (fun h' => -(W h' : EReal)) h =
      -((stepLoss P π n h + ∫⁻ h', W h' ∂stepKernel P π n h : ℝ≥0∞) : EReal) := by
  haveI := π.κ_markov n
  haveI := P.q_markov
  have hm : Measurable (fun x : A × S => ENNReal.ofReal (-P.r (h.2, x.1, x.2))) :=
    ENNReal.measurable_ofReal.comp (P.r_measurable.comp (by fun_prop)).neg
  have hl : Measurable (fun a => ∫⁻ t, ENNReal.ofReal (-P.r (h.2, a, t)) ∂P.q (h.2, a)) := by
    let hk : Kernel A S := P.q.comap (fun a => (h.2, a)) (by fun_prop)
    haveI : IsMarkovKernel hk := by dsimp [hk]; infer_instance
    exact hm.lintegral_kernel_prod_right' (κ := hk)
  rw [r9_lintegral_step P π n W hW h]
  unfold stepOp stepLoss
  simp only [neg_neg, EReal.toENNReal_coe]
  have hh : ∀ a, (∫⁻ t, ENNReal.ofReal (-P.r (h.2, a, t)) +
      W (Hist.snoc h a t) ∂P.q (h.2, a)) =
      (∫⁻ t, ENNReal.ofReal (-P.r (h.2, a, t)) ∂P.q (h.2, a)) +
      ∫⁻ t, W (Hist.snoc h a t) ∂P.q (h.2, a) :=
    fun a => lintegral_add_left (hm.comp measurable_prodMk_left) _
  have houter := lintegral_congr hh (μ := π.κ n h)
  have hsplit := lintegral_add_left hl
    (fun a => ∫⁻ t, W (Hist.snoc h a t) ∂P.q (h.2, a)) (μ := π.κ n h)
  exact congrArg (fun z : ℝ≥0∞ => -(z : EReal)) (houter.trans hsplit)

lemma r9_cont_step (P : Problem S A) (π : Plan (S := S) (A := A)) (n : ℕ) (h : Hist S A n) :
    contReturn P π n h = stepOp P π n (contReturn P π (n + 1)) h := by
  change -(U P π n h : EReal) = stepOp P π n (fun h' => -(U P π (n + 1) h' : EReal)) h
  rw [r9_step_loss P π n _ (measurable_U P π (n + 1)), U_rec P π n h]

lemma r9_step_mono (P : Problem S A) (π : Plan (S := S) (A := A)) (n : ℕ)
    (w v : Hist S A (n + 1) → EReal) (hwv : w ≤ v) (h : Hist S A n) :
    stepOp P π n w h ≤ stepOp P π n v h := by
  unfold stepOp
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  apply lintegral_mono
  intro a
  apply lintegral_mono
  intro t
  exact add_le_add le_rfl (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hwv _)))

lemma r9_step_eq (P : Problem S A) (σ τ π : Plan (S := S) (A := A)) (hπ : IsSwitch P σ τ π)
    (n : ℕ) (h : Hist S A n) :
    (contReturn P τ n h < contReturn P σ n h →
      wmax P σ τ n h = stepOp P π n (contReturn P σ (n + 1)) h) ∧
    (¬ contReturn P τ n h < contReturn P σ n h →
      wmax P σ τ n h = stepOp P π n (contReturn P τ (n + 1)) h) := by
  constructor
  · intro hc
    rw [wmax, max_eq_left hc.le, r9_cont_step P σ n h]
    simp only [stepOp, hπ n h, if_pos hc]
  · intro hc
    rw [wmax, max_eq_right (le_of_not_gt hc), r9_cont_step P τ n h]
    simp only [stepOp, hπ n h, if_neg hc]

lemma r9_step_le (P : Problem S A) (σ τ π : Plan (S := S) (A := A)) (hπ : IsSwitch P σ τ π)
    (n : ℕ) (h : Hist S A n) :
    wmax P σ τ n h ≤ stepOp P π n (wmax P σ τ (n + 1)) h := by
  by_cases hc : contReturn P τ n h < contReturn P σ n h
  · rw [(r9_step_eq P σ τ π hπ n h).1 hc]
    exact r9_step_mono P π n _ _ (fun _ => le_max_left _ _) h
  · rw [(r9_step_eq P σ τ π hπ n h).2 hc]
    exact r9_step_mono P π n _ _ (fun _ => le_max_right _ _) h

lemma r9_wmax_loss (P : Problem S A) (σ τ : Plan (S := S) (A := A)) (n : ℕ) :
    wmax P σ τ n = fun h => -((min (U P σ n h) (U P τ n h) : ℝ≥0∞) : EReal) := by
  funext h
  by_cases hh : U P σ n h ≤ U P τ n h
  · rw [wmax, contReturn_eq, contReturn_eq, min_eq_left hh]
    exact max_eq_left (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hh))
  · rw [wmax, contReturn_eq, contReturn_eq, min_eq_right (le_of_not_ge hh)]
    exact max_eq_right (EReal.neg_le_neg_iff.mpr
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_of_not_ge hh)))

lemma r9_InH_mono_any (P : Problem S A) (π : Plan (S := S) (A := A)) (n : ℕ)
    (w v : Hist S A n → EReal) (hwv : w ≤ v) (s : S) : InH P π n w s ≤ InH P π n v s := by
  unfold InH
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  apply add_le_add le_rfl
  apply lintegral_mono
  intro h
  exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hwv h))

lemma r9_InH_step (P : Problem S A) (π : Plan (S := S) (A := A)) (n : ℕ)
    (W : Hist S A (n + 1) → ℝ≥0∞) (hW : Measurable W) (s : S) :
    InH P π n (stepOp P π n (fun h => -(W h : EReal))) s =
      InH P π (n + 1) (fun h => -(W h : EReal)) s := by
  unfold InH
  simp_rw [r9_step_loss P π n W hW, neg_neg, EReal.toENNReal_coe]
  rw [Finset.sum_range_succ, lintegral_add_left (measurable_stepLoss P π n)]
  rw [historyLaw, Measure.lintegral_bind (stepKernel P π n).measurable.aemeasurable hW.aemeasurable]
  simp only [stageLoss, add_assoc]
end NegativeDP.Switching

open NegativeDP.Switching

theorem solution {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : Problem S A) (σ τ π : Plan (S := S) (A := A)) (hπ : IsSwitch P σ τ π)
    (n : ℕ) (s : S) :
    max (I P σ s) (I P τ s) ≤ InH P π n (wmax P σ τ n) s := by
  have hz : InH P π 0 (wmax P σ τ 0) s = max (I P σ s) (I P τ s) := by
    calc
      _ = wmax P σ τ 0 (Hist.start s) := by
        rw [r9_wmax_loss]
        unfold InH
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, neg_neg,
          EReal.toENNReal_coe, historyLaw]
        rw [lintegral_dirac' _ ((measurable_U P σ 0).min (measurable_U P τ 0))]
      _ = _ := by rw [wmax, I_eq, I_eq]; rfl
  have hm : Monotone (fun k => InH P π k (wmax P σ τ k) s) := by
    apply monotone_nat_of_le_succ
    intro k
    calc
      InH P π k (wmax P σ τ k) s ≤ InH P π k (stepOp P π k (wmax P σ τ (k + 1))) s :=
        r9_InH_mono_any P π k _ _ (r9_step_le P σ τ π hπ k) s
      _ = InH P π (k + 1) (wmax P σ τ (k + 1)) s := by
        rw [r9_wmax_loss P σ τ (k + 1)]
        exact r9_InH_step P π k _ ((measurable_U P σ (k + 1)).min (measurable_U P τ (k + 1))) s
  rw [← hz]
  exact hm (Nat.zero_le n)
