-- Prove2me | solution 1 for OnlineGND.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T00:54:39.515245+00:00
-- url     : https://prove2.me/submissions/73e139b8-fc82-4e70-b013-9193b1930c1a

import Definitions.hex_5e.hex_65.Def_OnlineGND_Doubled
import Theorems.hex_f6.hex_2a.Thm_OnlineGND_theorem_6
import Theorems.hex_a0.hex_e2.Thm_OnlineGND_lemma_1
import Theorems.hex_55.hex_67.Thm_OnlineGND_opt_J_le_two_opt_I

namespace OnlineGND

variable {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ}

theorem liftSet_injective : Function.Injective (liftSet : Finset E → Finset (E × Bool)) := by
  intro p p' h
  ext e
  have := congrArg (fun s => (e, false) ∈ s) h
  simpa [liftSet] using this

theorem liftReq_injective : Function.Injective (liftReq : Request E → Request (E × Bool)) := by
  rintro ⟨R, w⟩ ⟨R', w'⟩ h
  simp only [liftReq, Request.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hR : R = R' := (Finset.image_injective liftSet_injective) h1
  have hw : w = w' := funext fun e => congrFun h2 (e, false)
  subst hR hw; rfl

theorem sum_liftSet (p : Finset E) (d : E × Bool → ℝ) :
    ∑ x ∈ liftSet p, d x = ∑ e ∈ p, (d (e, false) + d (e, true)) := by
  simp [liftSet, Finset.sum_product, Fintype.sum_bool, add_comm]

/-- The lifted oracle for 𝒥. -/
noncomputable def liftO (O : Request E → (E → ℝ) → Finset E) :
    Request (E × Bool) → (E × Bool → ℝ) → Finset (E × Bool) := fun r d => by
  classical
  exact if h : ∃ r0, liftReq r0 = r then
    liftSet (O h.choose (fun e => d (e, false) + d (e, true))) else ∅

theorem liftO_liftReq (O : Request E → (E → ℝ) → Finset E) (r : Request E) (d : E × Bool → ℝ) :
    liftO O (liftReq r) d = liftSet (O r (fun e => d (e, false) + d (e, true))) := by
  have h : ∃ r0, liftReq r0 = liftReq r := ⟨r, rfl⟩
  have hc : h.choose = r := liftReq_injective h.choose_spec
  simp only [liftO, dif_pos h, hc]

theorem liftO_approx (τ : ℝ) (reqs : Fin N → Request E) (O : Request E → (E → ℝ) → Finset E)
    (hO : IsApproxOracle τ reqs O) :
    IsApproxOracle τ (fun i => liftReq (reqs i)) (liftO O) := by
  intro i d hd
  rw [liftO_liftReq]
  have hd' : ∀ e, 0 ≤ d (e, false) + d (e, true) := fun e => add_nonneg (hd _) (hd _)
  obtain ⟨h1, h2⟩ := hO i _ hd'
  refine ⟨Finset.mem_image_of_mem _ h1, ?_⟩
  intro p hp
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  rw [sum_liftSet, sum_liftSet]
  exact h2 p0 hp0

theorem load_lift (reqs : Fin N → Request E) (S : Fin N → Finset E) (x : E × Bool) :
    load (fun i => liftReq (reqs i)) (fun i => liftSet (S i)) x = load reqs S x.1 := by
  simp [load, liftReq, liftSet]

theorem powerAlg_lift (σ ξ α : E → ℝ) (τ : ℝ) (O : Request E → (E → ℝ) → Finset E)
    (reqs : Fin N → Request E) (i : Fin N) :
    powerAlg (cJ σ ξ α) (alphaJ α) (rhoStar τ (alphaJ α)) (liftO O) (fun i => liftReq (reqs i)) i
      = liftSet (dosAlg σ ξ α τ O reqs i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    unfold powerAlg dosAlg
    rw [onlineReplies, onlineReplies]
    rw [liftO_liftReq]
    unfold powerAlg dosAlg at ih
    congr 3
    funext e
    congr 2 <;>
    · funext x
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j < i
      · rw [dif_pos hj, dif_pos hj, ih j hj]
        simp only [liftSet, Finset.mem_product, Finset.mem_univ, and_true, liftReq]
        congr
      · rw [dif_neg hj, dif_neg hj]

omit [DecidableEq E] in
theorem alphaMax_alphaJ (α : E → ℝ) : alphaMax (alphaJ α) = alphaMax α := by
  unfold alphaMax
  apply le_antisymm
  · rw [Finset.fold_max_le]
    refine ⟨(Finset.le_fold_max _).2 (Or.inl le_rfl), ?_⟩
    rintro ⟨e, b⟩ -
    cases b
    · exact (Finset.le_fold_max _).2 (Or.inl le_rfl)
    · exact (Finset.le_fold_max _).2 (Or.inr ⟨e, Finset.mem_univ _, le_rfl⟩)
  · rw [Finset.fold_max_le]
    refine ⟨(Finset.le_fold_max _).2 (Or.inl le_rfl), ?_⟩
    intro e _
    exact (Finset.le_fold_max _).2 (Or.inr ⟨(e, true), Finset.mem_univ _, le_rfl⟩)

omit [DecidableEq E] in
theorem le_qMax1 (σ ξ α : E → ℝ) (e : E) : max (qPar σ ξ α e) 1 ≤ qMax1 σ ξ α := by
  unfold qMax1
  exact max_le ((Finset.le_fold_max _).2 (Or.inr ⟨e, Finset.mem_univ _, le_rfl⟩))
    ((Finset.le_fold_max _).2 (Or.inl le_rfl))

theorem load_zero_or_one_le (reqs : Fin N → Request E) (hw : ∀ i e, 1 ≤ (reqs i).w e)
    (S : Fin N → Finset E) (e : E) : load reqs S e = 0 ∨ 1 ≤ load reqs S e := by
  unfold load
  by_cases h : ∃ i, e ∈ S i
  · obtain ⟨i, hi⟩ := h
    right
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ (if e ∈ S j then (reqs j).w e else 0) := by
      intro j _; split_ifs
      · linarith [hw j e]
      · exact le_rfl
    have := Finset.single_le_sum hnn (Finset.mem_univ i)
    simp only [hi, if_true] at this
    linarith [hw i e]
  · left
    push Not at h
    exact Finset.sum_eq_zero fun j _ => by simp [h j]

end OnlineGND

open OnlineGND in
theorem solution {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ} (σ ξ α : E → ℝ)
    (hσ : ∀ e, 0 ≤ σ e) (hξ : ∀ e, 0 < ξ e) (hα : ∀ e, 1 ≤ α e) (reqs : Fin N → Request E)
    (hw : ∀ i e, 1 ≤ (reqs i).w e) (τ : ℝ) (hτ : 1 ≤ τ) (O : Request E → (E → ℝ) → Finset E)
    (hO : IsApproxOracle τ reqs O) (sol : Fin N → Finset E) (hsol : IsReplyProfile reqs sol) :
    IsReplyProfile reqs (dosAlg σ ξ α τ O reqs) ∧
      ∑ e, dosCost σ ξ α e (load reqs (dosAlg σ ξ α τ O reqs) e) ≤
        4 * (qMax1 σ ξ α * τ + (Real.exp 1 * τ * alphaMax α) ^ alphaMax α) *
          ∑ e, dosCost σ ξ α e (load reqs sol e) := by
  have hq0 : ∀ e, 0 ≤ qPar σ ξ α e := fun e =>
    Real.rpow_nonneg (div_nonneg (hσ e) (hξ e).le) _
  have hcJ : ∀ x, 0 ≤ cJ σ ξ α x := by
    rintro ⟨e, b⟩
    cases b
    · exact mul_nonneg (hξ e).le (Real.rpow_nonneg (hq0 e) _)
    · exact (hξ e).le
  have hαJ : ∀ x, 1 ≤ alphaJ α x := by
    rintro ⟨e, b⟩
    cases b
    · exact le_rfl
    · exact hα e
  have hwJ : ∀ i x, 1 ≤ (liftReq (reqs i)).w x := fun i x => hw i x.1
  obtain ⟨hopt1, hopt2⟩ := opt_J_le_two_opt_I σ ξ α hσ hξ hα reqs hw sol hsol
  obtain ⟨h6a, -, -, -, h6e⟩ := theorem_6 (cJ σ ξ α) (alphaJ α) hcJ hαJ
    (fun i => liftReq (reqs i)) hwJ τ hτ (liftO O) (liftO_approx τ reqs O hO) _ hopt1
  have hpa : powerAlg (cJ σ ξ α) (alphaJ α) (rhoStar τ (alphaJ α)) (liftO O)
      (fun i => liftReq (reqs i)) = fun i => liftSet (dosAlg σ ξ α τ O reqs i) :=
    funext (powerAlg_lift σ ξ α τ O reqs)
  rw [hpa] at h6a h6e
  rw [alphaMax_alphaJ] at h6e
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (h6a i)
    rwa [liftSet_injective hpe] at hp
  set A := load reqs (dosAlg σ ξ α τ O reqs) with hAdef
  have hAJ : load (fun i => liftReq (reqs i)) (fun i => liftSet (dosAlg σ ξ α τ O reqs i)) =
      fun x => A x.1 := funext (load_lift reqs _)
  rw [hAJ] at h6e
  have hA01 : ∀ e, A e = 0 ∨ 1 ≤ A e := load_zero_or_one_le reqs hw _
  have hA0 : ∀ e, 0 ≤ A e := fun e => by rcases hA01 e with h | h <;> linarith
  set q1 := qMax1 σ ξ α
  have hq1 : 1 ≤ q1 := (Finset.le_fold_max _).2 (Or.inl le_rfl)
  set Lc := costL (cJ σ ξ α) (alphaJ α) (fun x => A x.1)
  set Hc := costH (cJ σ ξ α) (alphaJ α) (fun x => A x.1)
  set OPT := ∑ e, dosCost σ ξ α e (load reqs sol e)
  set K := (Real.exp 1 * τ * alphaMax α) ^ alphaMax α
  have hstep1 : ∑ e, dosCost σ ξ α e (A e) ≤
      ∑ e, (q1 * (cJ σ ξ α (e, false) * A e) + cJ σ ξ α (e, true) * A e ^ alphaJ α (e, true)) := by
    refine Finset.sum_le_sum fun e _ => ?_
    have h1 := (lemma_1 σ ξ α e (hσ e) (hξ e) (hα e) (A e) (hA01 e)).2.1
    have hm := le_qMax1 σ ξ α e
    have hc0 : 0 ≤ cJ σ ξ α (e, false) * A e := mul_nonneg (hcJ _) (hA0 e)
    simp only [cJ, alphaJ] at hc0 ⊢
    nlinarith [mul_le_mul_of_nonneg_right hm hc0]
  have hstep2 : ∑ e, (q1 * (cJ σ ξ α (e, false) * A e) + cJ σ ξ α (e, true) * A e ^ alphaJ α (e, true))
      ≤ q1 * Lc + Hc := by
    simp only [Lc, Hc, costL, costH, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
      Fintype.sum_prod_type, Fintype.sum_bool]
    refine Finset.sum_le_sum fun e _ => ?_
    have hc0 : 0 ≤ cJ σ ξ α (e, true) * A e := mul_nonneg (hcJ _) (hA0 e)
    by_cases he : α e = 1
    · simp only [alphaJ, he, if_true, ne_eq, not_true_eq_false, if_false, add_zero, Real.rpow_one]
      nlinarith
    · simp [alphaJ, he]
  have hL0 : 0 ≤ Lc := Finset.sum_nonneg fun x _ => mul_nonneg (hcJ x) (hA0 x.1)
  have hH0 : 0 ≤ Hc := Finset.sum_nonneg fun x _ =>
    mul_nonneg (hcJ x) (Real.rpow_nonneg (hA0 x.1) _)
  have hτ0 : 0 < τ := by linarith
  have hαM : 1 ≤ alphaMax α := (Finset.le_fold_max _).2 (Or.inl le_rfl)
  have hK0 : 0 < K := Real.rpow_pos_of_pos
    (mul_pos (mul_pos (Real.exp_pos 1) hτ0) (by linarith)) _
  have hsplit : q1 * Lc + Hc = q1 * τ * (Lc / τ) + K * (Hc / K) := by
    field_simp
  have hab : Lc / τ + Hc / K ≤ 4 * OPT := by linarith
  have ha0 : 0 ≤ Lc / τ := div_nonneg hL0 hτ0.le
  have hb0 : 0 ≤ Hc / K := div_nonneg hH0 hK0.le
  have hq1τ : 0 ≤ q1 * τ := by nlinarith
  calc ∑ e, dosCost σ ξ α e (A e) ≤ q1 * Lc + Hc := hstep1.trans hstep2
    _ = q1 * τ * (Lc / τ) + K * (Hc / K) := hsplit
    _ ≤ (q1 * τ + K) * (Lc / τ + Hc / K) := by nlinarith
    _ ≤ (q1 * τ + K) * (4 * OPT) := mul_le_mul_of_nonneg_left hab (by linarith)
    _ = 4 * (q1 * τ + K) * OPT := by ring
