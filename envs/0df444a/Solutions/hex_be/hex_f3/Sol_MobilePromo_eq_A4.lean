-- Prove2me | solution 1 for MobilePromo.eq_A4
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:12:06.926859+00:00
-- url     : https://prove2.me/submissions/61dd4cd0-4320-4f1f-8d00-125f9fbab818

import Definitions.hex_f3.hex_9c.Def_MobilePromo_Assumption1
import Definitions.hex_ea.hex_a0.Def_MobilePromo_V

set_option autoImplicit false

open MobilePromo Set
open scoped BigOperators

private theorem exists_minF_bid {M : Model} (h1 : Assumption1 M) (l : Fin M.L)
    (α : ℝ) {g : Param (M.n l)} (hg : g ∈ M.Γ₀ l) :
    ∃ b ∈ M.B, minF M l α g = f M l b α g ∧
      ∀ b' ∈ M.B, f M l b α g ≤ f M l b' α g := by
  have hp : ContinuousOn (M.p l g) M.B := by
    apply (h1.contDiffOn l).continuousOn.comp (f := fun b : ℝ => (g, b))
    · exact (continuous_const.prodMk continuous_id).continuousOn
    · exact fun b hb => ⟨M.Γ₀_subset l hg, hb⟩
  have hf : ContinuousOn (fun b => f M l b α g) M.B :=
    hp.mul ((continuous_id.sub continuous_const).sub continuous_const).continuousOn
  obtain ⟨b, hb, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr M.bmin_lt_bmax.le) hf
  refine ⟨b, hb, ?_, fun b' hb' => hmin hb'⟩
  change sInf ((fun b' => f M l b' α g) '' M.B) = f M l b α g
  apply IsLeast.csInf_eq
  exact ⟨⟨b, hb, rfl⟩, fun _ ⟨b', hb', heq⟩ => heq ▸ hmin hb'⟩

private theorem abs_minF_sub_le {M : Model} (h1 : Assumption1 M) (l : Fin M.L)
    {α α' D : ℝ} {g g' : Param (M.n l)} (hg : g ∈ M.Γ₀ l) (hg' : g' ∈ M.Γ₀ l)
    (h : ∀ b ∈ M.B, |f M l b α g - f M l b α' g'| ≤ D) :
    |minF M l α g - minF M l α' g'| ≤ D := by
  obtain ⟨b, hb, hEq, hMin⟩ := exists_minF_bid h1 l α hg
  obtain ⟨b', hb', hEq', hMin'⟩ := exists_minF_bid h1 l α' hg'
  rw [hEq, hEq', abs_le]
  exact ⟨(neg_le_of_abs_le (h b hb)).trans (sub_le_sub_left (hMin' b hb) _),
    (sub_le_sub_right (hMin b' hb') _).trans (le_of_abs_le (h b' hb'))⟩

private theorem abs_weighted_sum_le (M : Model) {a : Fin M.L → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (ha : ∀ l, |a l| ≤ D) : |∑ l, M.q l * a l| ≤ D := by
  calc
    _ ≤ ∑ l, |M.q l * a l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, M.q l * D := by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul, abs_of_nonneg (M.q_pos l).le]
      exact mul_le_mul_of_nonneg_left (ha l) (M.q_pos l).le
    _ = (∑ l, M.q l) * D := (Finset.sum_mul ..).symm
    _ ≤ D := by simpa only [one_mul] using mul_le_mul_of_nonneg_right M.q_sum_le hD

private theorem exists_win_curve_bound (M : Model) (h1 : Assumption1 M) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (g g' : M.ParamVec), g ∈ M.Gamma0 → g' ∈ M.Gamma0 →
      ∀ l, ∀ b ∈ M.B, |M.p l (g l) b - M.p l (g' l) b| ≤ P * ‖g - g'‖ := by
  classical
  have hlocal (l : Fin M.L) : ∃ P : NNReal,
      LipschitzOnWith P (fun z : Param (M.n l) × ℝ => M.p l z.1 z.2) (M.Γ₀ l ×ˢ M.B) := by
    have hp : ContDiffOn ℝ 1 (fun z : Param (M.n l) × ℝ => M.p l z.1 z.2)
        (M.Γ₀ l ×ˢ M.B) :=
      ((h1.contDiffOn l).of_le (by norm_num)).mono (Set.prod_mono (M.Γ₀_subset l) Subset.rfl)
    exact hp.exists_lipschitzOnWith one_ne_zero ((M.convex_Γ₀ l).prod (convex_Icc _ _))
      ((M.isCompact_Γ₀ l).prod isCompact_Icc)
  choose P hP using hlocal
  refine ⟨∑ l, (P l : ℝ), Finset.sum_nonneg (fun l _ => (P l).coe_nonneg), ?_⟩
  intro g g' hg hg' l b hb
  have h := (hP l).dist_le_mul (g l, b) ⟨hg l, hb⟩ (g' l, b) ⟨hg' l, hb⟩
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at h
  have hproj : dist (g l) (g' l) ≤ ‖g - g'‖ := by
    rw [← dist_eq_norm]
    exact PiLp.dist_apply_le g g' l
  exact h.trans ((mul_le_mul_of_nonneg_left hproj (P l).coe_nonneg).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => (P i).coe_nonneg) (Finset.mem_univ l)) (norm_nonneg _)))

/-- Inequality (A-4) of Feng, Dawande, Janakiraman, and Qi. -/
theorem solution (M : Model) (h1 : Assumption1 M) :
    ∃ K₉ : ℝ, 0 < K₉ ∧ ∀ {T : ℕ} (S : Season T) (t : ℕ), 1 ≤ t → t ≤ T + 1 →
      ∀ (c : Fin S.m → ℕ), ∀ γ ∈ M.Gamma0, ∀ γ' ∈ M.Gamma0,
        |V M S γ t c - V M S γ' t c| ≤ ((2 * K₉ + 1) ^ (T + 1 - t) - 1) * ‖γ - γ'‖ := by
  obtain ⟨P, hP, hp⟩ := exists_win_curve_bound M h1
  let C := M.bmax + M.e
  have hC : 0 ≤ C := add_nonneg (M.bmin_pos.trans M.bmin_lt_bmax).le
    (M.bmin_pos.trans M.bmin_lt_e).le
  have hbid {b : ℝ} (hb : b ∈ M.B) : |b - M.e| ≤ C := by
    have hb₀ := M.bmin_pos.le.trans hb.1
    have he₀ := (M.bmin_pos.trans M.bmin_lt_e).le
    exact abs_le.mpr ⟨by dsimp [C]; linarith [hb.2], by dsimp [C]; linarith [hb.2]⟩
  have hprob {γ : M.ParamVec} (hγ : γ ∈ M.Gamma0) (l : Fin M.L) {b : ℝ} (hb : b ∈ M.B) :
      |M.p l (γ l) b| ≤ 1 := by
    rw [abs_of_pos (h1.pos l (γ l) (hγ l) b hb)]
    exact (h1.lt_one l (γ l) (hγ l) b hb).le
  let base := 3 + C * P
  have hbase : (3 : ℝ) ≤ base := le_add_of_nonneg_right (mul_nonneg hC hP)
  have hbase₁ : (1 : ℝ) ≤ base := le_trans (by norm_num) hbase
  refine ⟨1 + C * P / 2, by linarith [mul_nonneg hC hP], ?_⟩
  intro T S t _ _ c γ hγ γ' hγ'
  have hbaseEq : 2 * (1 + C * P / 2) + 1 = base := by dsimp [base]; ring
  rw [hbaseEq]
  let H (r : ℕ) := C * ((3 : ℝ) ^ r - 1) / 2
  have hH (r : ℕ) : H (r + 1) = H r + C * (3 : ℝ) ^ r := by
    dsimp [H]
    rw [pow_succ]
    ring
  have hmargin {r : ℕ} {b x y : ℝ} (hb : b ∈ M.B) (hx : |x| ≤ H r) (hy : |y| ≤ H r) :
      |b - M.e - (x - y)| ≤ C * (3 : ℝ) ^ r := by
    calc
      _ ≤ |b - M.e| + |x - y| := abs_sub _ _
      _ ≤ C + (|x| + |y|) := add_le_add (hbid hb) (abs_sub _ _)
      _ ≤ C + (H r + H r) := add_le_add_right (add_le_add hx hy) C
      _ = C * (3 : ℝ) ^ r := by dsimp [H]; ring
  -- Bound the magnitude of a continuation value using only the remaining horizon.
  have hvalue (g : M.ParamVec) (hg : g ∈ M.Gamma0) (r : ℕ) (a : Fin S.m → ℕ) :
      |Vgo M S g r a| ≤ H r := by
    induction r generalizing a with
    | zero => simp [Vgo, H]
    | succ r ih =>
      rw [Vgo, hH]
      by_cases ha : (S.activeSet (T - r) a).Nonempty
      · rw [if_pos ha]
        apply (abs_add_le _ _).trans
        refine add_le_add ?_ (ih a) |>.trans_eq (add_comm _ _)
        apply abs_weighted_sum_le M (mul_nonneg hC (by positivity))
        intro l
        let α := Vgo M S g r a - Vgo M S g r (S.afterWin (T - r) a)
        obtain ⟨b, hb, hEq, _⟩ := exists_minF_bid h1 l α (hg l)
        change |minF M l α (g l)| ≤ _
        rw [hEq, f, abs_mul]
        simpa only [one_mul] using mul_le_mul (hprob hg l hb)
          (hmargin hb (ih a) (ih (S.afterWin (T - r) a))) (abs_nonneg _) zero_le_one
      · rw [if_neg ha]
        exact (ih a).trans (le_add_of_nonneg_right (mul_nonneg hC (by positivity)))
  let d := ‖γ - γ'‖
  let E (r : ℕ) := (base ^ r - 1) * d
  have hE (r : ℕ) : 0 ≤ E r := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hbase₁)) (norm_nonneg _)
  have hstep (r : ℕ) : 3 * E r + C * P * (3 : ℝ) ^ r * d ≤ E (r + 1) := by
    have hpow : (3 : ℝ) ^ r ≤ base ^ r := pow_le_pow_left₀ (by norm_num) hbase r
    have hscaled := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hP)) (show 0 ≤ d from norm_nonneg _)
    dsimp only [E]
    rw [pow_succ]
    change _ ≤ (base ^ r * (3 + C * P) - 1) * d
    linarith [show 0 ≤ d from norm_nonneg _]
  change |Vgo M S γ (T + 1 - t) c - Vgo M S γ' (T + 1 - t) c| ≤ E (T + 1 - t)
  generalize T + 1 - t = r
  induction r generalizing c with
  | zero => simp [Vgo, E]
  | succ r ih =>
    rw [Vgo, Vgo]
    by_cases hc : (S.activeSet (T - r) c).Nonempty
    · rw [if_pos hc, if_pos hc]
      let w := S.afterWin (T - r) c
      let α := Vgo M S γ r c - Vgo M S γ r w
      let α' := Vgo M S γ' r c - Vgo M S γ' r w
      have hα : |α - α'| ≤ 2 * E r := by
        have heq : α - α' = (Vgo M S γ r c - Vgo M S γ' r c) -
            (Vgo M S γ r w - Vgo M S γ' r w) := by dsimp [α, α']; ring
        rw [heq, two_mul]
        exact (abs_sub _ _).trans (add_le_add (ih c) (ih w))
      let D := P * d * (C * (3 : ℝ) ^ r) + 2 * E r
      have hD : 0 ≤ D := by
        dsimp only [D]
        exact add_nonneg (mul_nonneg (mul_nonneg hP (norm_nonneg _)) (mul_nonneg hC (by positivity)))
          (mul_nonneg (by norm_num) (hE r))
      have hmin (l : Fin M.L) : |minF M l α (γ l) - minF M l α' (γ' l)| ≤ D := by
        apply abs_minF_sub_le h1 l (hγ l) (hγ' l)
        intro b hb
        have hs : f M l b α (γ l) - f M l b α' (γ' l) =
            (M.p l (γ l) b - M.p l (γ' l) b) * (b - M.e - α') -
              M.p l (γ l) b * (α - α') := by unfold f; ring
        rw [hs]
        apply (abs_sub _ _).trans
        rw [abs_mul, abs_mul]
        refine add_le_add ?_ ?_
        · exact mul_le_mul (hp γ γ' hγ hγ' l b hb)
            (hmargin hb (hvalue γ' hγ' r c) (hvalue γ' hγ' r w))
            (abs_nonneg _) (mul_nonneg hP (norm_nonneg _))
        · simpa only [one_mul] using mul_le_mul (hprob hγ l hb) hα (abs_nonneg _) zero_le_one
      change |((∑ l, M.q l * minF M l α (γ l)) + Vgo M S γ r c) -
        ((∑ l, M.q l * minF M l α' (γ' l)) + Vgo M S γ' r c)| ≤ _
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      apply (abs_add_le _ _).trans
      calc
        _ ≤ D + E r := add_le_add (abs_weighted_sum_le M hD hmin) (ih c)
        _ = 3 * E r + C * P * (3 : ℝ) ^ r * d := by dsimp only [D]; ring
        _ ≤ _ := hstep r
    · rw [if_neg hc, if_neg hc]
      refine (ih c).trans (?_ : E r ≤ E (r + 1))
      apply le_trans _ (hstep r)
      have hprod : 0 ≤ C * P * (3 : ℝ) ^ r * d := by positivity
      linarith [hE r]
