-- Prove2me | solution 1 for ReverseLogisticsNEBS.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T20:18:33.122065+00:00
-- url     : https://prove2.me/submissions/0d88e73b-2c0d-434e-81a1-201b34fd0e6c

import Mathlib
import Definitions.hex_7f.hex_9c.Def_ReverseLogisticsNEBS_Sched
import Theorems.hex_e8.hex_2e.Thm_ReverseLogisticsNEBS_corollary_1

open MeasureTheory ProbabilityTheory ReverseLogisticsNEBS

private lemma gamma_antitone {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model N Ω) (hM : M.Standing) (t : ℕ) (ω : Ω) {u v : ℝ} (huv : u ≤ v) :
    M.gamma t ω v ≤ M.gamma t ω u := by
  have : IsMarkovKernel (M.κ t) := hM.markov t
  have : IsProbabilityMeasure (M.κ t ω) := inferInstance
  have hint : ∀ c : ℝ, Integrable (fun z : ℝ × Ω => max (z.1 - c) 0) (M.κ t ω) := fun c => by
    have hd := hM.demand_integrable t ω
    exact (hd.sub (integrable_const c)).sup (integrable_const 0)
  have hmono : ∫ z, max (z.1 - v) 0 ∂(M.κ t ω) ≤ ∫ z, max (z.1 - u) 0 ∂(M.κ t ω) := by
    apply integral_mono (hint v) (hint u)
    intro z
    exact max_le_max_right 0 (by linarith)
  have hcoef : 0 ≤ M.p + M.Hext 0 := by
    unfold Model.Hext
    split_ifs with h
    · linarith [hM.p_nonneg, hM.H_nonneg ⟨0, h⟩]
    · linarith [hM.p_nonneg]
  unfold Model.gamma
  have hmul : (M.p + M.Hext 0) * ∫ z, max (z.1 - v) 0 ∂(M.κ t ω) ≤
      (M.p + M.Hext 0) * ∫ z, max (z.1 - u) 0 ∂(M.κ t ω) :=
    mul_le_mul_of_nonneg_left hmono hcoef
  linarith

private lemma feasOrig_imp_feasRelax {N : ℕ} {y : Fin N → ℝ} {s : Sched N}
    (hs : Sched.FeasOrig y s) : Sched.FeasRelax y s := by
  refine ⟨hs.1, fun i j hij => ?_⟩
  have h1 := hs.2 i j hij
  have h2 := hs.1.2.2.2.2.1 j
  linarith

private lemma feasRelax_monotone_Y {N : ℕ} {y : Fin N → ℝ} {s : Sched N}
    (hs : Sched.FeasRelax y s) : Monotone s.Y := by
  have hstep : ∀ (i j : Fin N), i.val = j.val + 1 → s.Y j ≤ s.Y i := fun i j hij =>
    (hs.2 i j hij).trans (hs.1.2.2.2.2.2 i)
  intro a b hab
  have hle : ∀ d : ℕ, ∀ (k : Fin N) (hk : k.val + d < N),
      s.Y k ≤ s.Y ⟨k.val + d, hk⟩ := by
    intro d
    induction d with
    | zero => intro k _; exact le_rfl
    | succ d ih =>
      intro k hk
      have hk1 : k.val + d < N := by omega
      exact (ih k hk1).trans (hstep ⟨k.val + d + 1, hk⟩ ⟨k.val + d, hk1⟩ rfl)
  have hab' : a.val ≤ b.val := hab
  have hEq : b = ⟨a.val + (b.val - a.val), by omega⟩ := Fin.ext (show b.val = a.val + (b.val - a.val) by omega)
  rw [hEq]
  exact hle (b.val - a.val) a (by omega)

private lemma feasRelax_monotone_nextState {N : ℕ} {y : Fin N → ℝ} {s : Sched N}
    (hs : Sched.FeasRelax y s) (d : ℝ) : Monotone (Model.nextState s d) := by
  intro a b hab
  have hY := feasRelax_monotone_Y hs hab
  unfold Model.nextState
  linarith

private def liftToOrig {N : ℕ} (s : Sched N) : Sched N where
  YE := s.YE
  YR := fun j => min (s.YE j) (s.Y j)
  Y := s.Y

private lemma liftToOrig_feasOrig {N : ℕ} {y : Fin N → ℝ} {s : Sched N}
    (hs : Sched.FeasRelax y s) : Sched.FeasOrig y (liftToOrig s) := by
  rcases hs with ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
  have hYR_le : ∀ j, s.YR j ≤ (liftToOrig s).YR j := fun j => le_min (h5 j) (h6 j)
  refine ⟨⟨h1, h2, fun j hj => (h3 j hj).trans (hYR_le j),
    fun i j hij => (h4 i j hij).trans (hYR_le i),
    fun j => min_le_left _ _, fun j => min_le_right _ _⟩, ?_⟩
  intro i j hij
  have hYi : s.Y j ≤ (liftToOrig s).YR i := (h7 i j hij).trans (hYR_le i)
  have hEi : s.YE j ≤ (liftToOrig s).YR i := (h4 i j hij).trans (hYR_le i)
  change s.Y j ≤ (liftToOrig s).YR i - (s.YE j - min (s.YE j) (s.Y j))
  rcases le_total (s.YE j) (s.Y j) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

private lemma liftToOrig_stageObj_le {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model N Ω) (hM : M.Standing) (hcR : M.RevRegNonneg) (t : ℕ)
    (F : Ω → (Fin N → ℝ) → ℝ) (ω : Ω) {y : Fin N → ℝ} {s : Sched N}
    (hs : Sched.FeasRelax y s) :
    M.stageObj t F ω (liftToOrig s) ≤ M.stageObj t F ω s := by
  have hYR_le : ∀ j, s.YR j ≤ (liftToOrig s).YR j := fun j =>
    le_min (hs.1.2.2.2.2.1 j) (hs.1.2.2.2.2.2 j)
  unfold Model.stageObj
  have hgamma : M.gamma t ω (firstLoc (liftToOrig s).YR) ≤ M.gamma t ω (firstLoc s.YR) := by
    apply gamma_antitone M hM t ω
    unfold firstLoc
    split_ifs with h
    · exact hYR_le ⟨0, h⟩
    · exact le_rfl
  have hsum : ∑ j, (M.cE j * (liftToOrig s).YE j + M.c j * (liftToOrig s).Y j -
      M.cR j * (liftToOrig s).YR j) ≤
      ∑ j, (M.cE j * s.YE j + M.c j * s.Y j - M.cR j * s.YR j) := by
    apply Finset.sum_le_sum
    intro j _
    have hmul : M.cR j * s.YR j ≤ M.cR j * (liftToOrig s).YR j :=
      mul_le_mul_of_nonneg_left (hYR_le j) (hcR j)
    change M.cE j * s.YE j + M.c j * s.Y j - M.cR j * (liftToOrig s).YR j ≤ _
    linarith
  have hnext : ∀ d, Model.nextState (liftToOrig s) d = Model.nextState s d := fun _ => rfl
  simp only [hnext]
  linarith

private lemma feasRelax_unidir_imp_feasOrig {N : ℕ} {y : Fin N → ℝ} {s : Sched N}
    (hs : Sched.FeasRelax y s)
    (hu : ∀ j : Fin N, j.val + 1 < N → Sched.UnidirAt y s j) :
    Sched.FeasOrig y s := by
  refine ⟨hs.1, fun i j hij => ?_⟩
  have hjlt : j.val + 1 < N := by omega
  rcases hu j hjlt with ⟨_, hY⟩ | hR
  · have hE := hs.1.2.2.2.1 i j hij
    linarith
  · have hY := hs.2 i j hij
    linarith

private lemma cE_pos_of_lt {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model N Ω) (hM : M.Standing) (j : Fin N) (hj : j.val + 1 < N) :
    0 < M.cE j := by
  unfold Model.cE
  linarith [hM.k_pos j, hM.k_le_kE j, hM.kR_pos j hj]

theorem solution {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (M : Model N Ω) (hM : M.Standing) (hcR : M.RevRegNonneg)
    (T : ℕ) (f fr : ℕ → Ω → (Fin N → ℝ) → ℝ) (hf : M.SolvesDP T Sched.FeasOrig f)
    (hfr : M.SolvesDP T Sched.FeasRelax fr)
    (hT : ∀ ω (y : Fin N → ℝ), Monotone y → f (T + 1) ω y = fr (T + 1) ω y) :
    (∀ t, 1 ≤ t → t ≤ T + 1 → ∀ ω (y : Fin N → ℝ), Monotone y → f t ω y = fr t ω y) ∧
    ((∀ j : Fin N, j.val + 1 < N → 0 < M.cR j) →
      ∀ t, 1 ≤ t → t ≤ T → ∀ ω (y : Fin N → ℝ), Monotone y → ∀ s : Sched N,
        M.IsOptimalDecision t (f (t + 1)) (Sched.FeasOrig y) ω s ↔
          M.IsOptimalDecision t (fr (t + 1)) (Sched.FeasRelax y) ω s) := by
  have heq : ∀ k, k ≤ T → ∀ ω (y : Fin N → ℝ), Monotone y →
      f (T + 1 - k) ω y = fr (T + 1 - k) ω y := by
    intro k
    induction k with
    | zero =>
      intro _ ω y hy
      simpa using hT ω y hy
    | succ k ih =>
      intro hk ω y hy
      set t := T - k
      have ht1 : 1 ≤ t := by omega
      have htT : t ≤ T := by omega
      have ht_eq : T + 1 - (k + 1) = t := by omega
      have ht1_eq : T + 1 - k = t + 1 := by omega
      rw [ht_eq]
      have hnext_eq : ∀ ω' (y' : Fin N → ℝ), Monotone y' → f (t + 1) ω' y' = fr (t + 1) ω' y' := by
        rw [← ht1_eq]; exact ih (by omega)
      have hci_iff : ∀ s, Sched.FeasRelax y s →
          (M.ContIntegrable t (f (t + 1)) ω s ↔ M.ContIntegrable t (fr (t + 1)) ω s) := by
        intro s hs
        unfold Model.ContIntegrable
        have hfun : (fun z : ℝ × Ω => f (t + 1) z.2 (Model.nextState s z.1)) =
            (fun z : ℝ × Ω => fr (t + 1) z.2 (Model.nextState s z.1)) := by
          funext z
          exact hnext_eq z.2 (Model.nextState s z.1) (feasRelax_monotone_nextState hs z.1)
        rw [hfun]
      have hobj_eq : ∀ s, Sched.FeasRelax y s →
          M.stageObj t (f (t + 1)) ω s = M.stageObj t (fr (t + 1)) ω s := by
        intro s hs
        unfold Model.stageObj
        have hfun : (fun z : ℝ × Ω => f (t + 1) z.2 (Model.nextState s z.1)) =
            (fun z : ℝ × Ω => fr (t + 1) z.2 (Model.nextState s z.1)) := by
          funext z
          exact hnext_eq z.2 (Model.nextState s z.1) (feasRelax_monotone_nextState hs z.1)
        rw [hfun]
      rcases hf t ht1 htT ω y hy with ⟨sO, hsO_opt, hf_val⟩
      rcases hfr t ht1 htT ω y hy with ⟨sR, hsR_opt, hfr_val⟩
      have hfr_le_f : fr t ω y ≤ f t ω y := by
        have hsO_rel : Sched.FeasRelax y sO := feasOrig_imp_feasRelax hsO_opt.1
        have hsO_ci : M.ContIntegrable t (fr (t + 1)) ω sO :=
          (hci_iff sO hsO_rel).mp hsO_opt.2.1
        have hle := hsR_opt.2.2 sO hsO_rel hsO_ci
        rw [← hobj_eq sO hsO_rel] at hle
        linarith
      have hf_le_fr : f t ω y ≤ fr t ω y := by
        let sL := liftToOrig sR
        have hsL_orig : Sched.FeasOrig y sL := liftToOrig_feasOrig hsR_opt.1
        have hsL_rel : Sched.FeasRelax y sL := feasOrig_imp_feasRelax hsL_orig
        have hsL_ci_r : M.ContIntegrable t (fr (t + 1)) ω sL := hsR_opt.2.1
        have hsL_ci : M.ContIntegrable t (f (t + 1)) ω sL :=
          (hci_iff sL hsL_rel).mpr hsL_ci_r
        have hle1 := hsO_opt.2.2 sL hsL_orig hsL_ci
        have hle2 := liftToOrig_stageObj_le M hM hcR t (fr (t + 1)) ω hsR_opt.1
        rw [hobj_eq sL hsL_rel] at hle1
        linarith
      exact le_antisymm hf_le_fr hfr_le_f
  have hpart_b : ∀ t, 1 ≤ t → t ≤ T + 1 → ∀ ω (y : Fin N → ℝ), Monotone y →
      f t ω y = fr t ω y := by
    intro t ht1 htT1 ω y hy
    have hEq : T + 1 - (T + 1 - t) = t := by omega
    rw [← hEq]
    exact heq (T + 1 - t) (by omega) ω y hy
  refine ⟨hpart_b, ?_⟩
  intro hcR_pos t ht1 htT ω y hy s
  have hnext_eq : ∀ ω' (y' : Fin N → ℝ), Monotone y' → f (t + 1) ω' y' = fr (t + 1) ω' y' :=
    hpart_b (t + 1) (by omega) (by omega)
  have hci_iff : ∀ s', Sched.FeasRelax y s' →
      (M.ContIntegrable t (f (t + 1)) ω s' ↔ M.ContIntegrable t (fr (t + 1)) ω s') := by
    intro s' hs'
    unfold Model.ContIntegrable
    have hfun : (fun z : ℝ × Ω => f (t + 1) z.2 (Model.nextState s' z.1)) =
        (fun z : ℝ × Ω => fr (t + 1) z.2 (Model.nextState s' z.1)) := by
      funext z
      exact hnext_eq z.2 (Model.nextState s' z.1) (feasRelax_monotone_nextState hs' z.1)
    rw [hfun]
  have hobj_eq : ∀ s', Sched.FeasRelax y s' →
      M.stageObj t (f (t + 1)) ω s' = M.stageObj t (fr (t + 1)) ω s' := by
    intro s' hs'
    unfold Model.stageObj
    have hfun : (fun z : ℝ × Ω => f (t + 1) z.2 (Model.nextState s' z.1)) =
        (fun z : ℝ × Ω => fr (t + 1) z.2 (Model.nextState s' z.1)) := by
      funext z
      exact hnext_eq z.2 (Model.nextState s' z.1) (feasRelax_monotone_nextState hs' z.1)
    rw [hfun]
  constructor
  · intro hsO
    have hsR : Sched.FeasRelax y s := feasOrig_imp_feasRelax hsO.1
    refine ⟨hsR, (hci_iff s hsR).mp hsO.2.1, fun s' hs'_rel hs'_ci => ?_⟩
    let sL := liftToOrig s'
    have hsL_orig : Sched.FeasOrig y sL := liftToOrig_feasOrig hs'_rel
    have hsL_rel : Sched.FeasRelax y sL := feasOrig_imp_feasRelax hsL_orig
    have hsL_ci : M.ContIntegrable t (f (t + 1)) ω sL := (hci_iff sL hsL_rel).mpr hs'_ci
    have hle1 := hsO.2.2 sL hsL_orig hsL_ci
    have hle2 := liftToOrig_stageObj_le M hM hcR t (fr (t + 1)) ω hs'_rel
    rw [hobj_eq s hsR, hobj_eq sL hsL_rel] at hle1
    exact hle1.trans hle2
  · intro hsR
    have hunidir : ∀ j : Fin N, j.val + 1 < N → Sched.UnidirAt y s j := fun j hj =>
      corollary_1 M hM t (fr (t + 1)) ω y hy s hsR j (cE_pos_of_lt M hM j hj) (hcR_pos j hj)
    have hsO : Sched.FeasOrig y s := feasRelax_unidir_imp_feasOrig hsR.1 hunidir
    refine ⟨hsO, (hci_iff s hsR.1).mpr hsR.2.1, fun s' hs'_orig hs'_ci => ?_⟩
    have hs'_rel : Sched.FeasRelax y s' := feasOrig_imp_feasRelax hs'_orig
    have hle := hsR.2.2 s' hs'_rel ((hci_iff s' hs'_rel).mp hs'_ci)
    rw [← hobj_eq s hsR.1, ← hobj_eq s' hs'_rel] at hle
    exact hle
