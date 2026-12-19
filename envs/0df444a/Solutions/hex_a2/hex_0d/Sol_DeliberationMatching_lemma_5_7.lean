-- Prove2me | solution 1 for DeliberationMatching.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:17:17.15115+00:00
-- url     : https://prove2.me/submissions/d1b6f200-7553-4592-809d-697771691cef

import Mathlib
import Definitions.hex_c6.hex_63.Def_DeliberationMatching_MassMatching

set_option autoImplicit false

open DeliberationMatching

open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

private def valid (l r S : V → ℝ) (w : ℝ) (μ : V → V → ℝ) : Prop :=
  (∀ u v, 0 ≤ μ u v) ∧ (∀ u, ∑ v, μ u v ≤ l u) ∧ (∀ v, ∑ u, μ u v ≤ r v) ∧
  (∀ u v, S u + S v < 0 → μ u v = 0) ∧ (∑ u, ∑ v, μ u v) = w

private def price (K : ℝ) (S : V → ℝ) (u v : V) : ℝ := -(K - S u) * (K - S v)

private def value (K : ℝ) (S : V → ℝ) (μ : V → V → ℝ) : ℝ :=
  ∑ u, ∑ v, μ u v * price K S u v

private lemma best_exists {l r S : V → ℝ} {w : ℝ} (K : ℝ) (μ : V → V → ℝ)
    (hμ : valid l r S w μ) : ∃ M, valid l r S w M ∧
    ∀ M', valid l r S w M' → value K S M' ≤ value K S M := by
  let s := {M | valid l r S w M}
  have hs : IsClosed s := by
    simp only [s, valid, Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun u => isClosed_iInter fun v =>
      isClosed_le continuous_const (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_iInter fun u => isClosed_le (by fun_prop) continuous_const) ?_
    refine IsClosed.inter (isClosed_iInter fun v => isClosed_le (by fun_prop) continuous_const) ?_
    refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
    exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  have hb : s ⊆ Set.Icc 0 (fun u _ => l u) := by
    intro M h
    change valid l r S w M at h
    exact ⟨h.1, fun u v => (Finset.single_le_sum (f := M u) (fun j _ => h.1 u j)
      (Finset.mem_univ v)).trans (h.2.1 u)⟩
  have hc := isCompact_Icc.of_isClosed_subset hs hb
  obtain ⟨M,hm,ho⟩ := hc.exists_isMaxOn ⟨μ, hμ⟩ (f := value K S) (by unfold value; fun_prop)
  exact ⟨M,hm,fun _ h => ho h⟩

private def atom (a b : V) (d : ℝ) (u v : V) : ℝ := if u = a then if v = b then d else 0 else 0

private lemma row_atom (a b : V) (d : ℝ) (i : V) :
    ∑ j, atom a b d i j = if i = a then d else 0 := by
  by_cases hi : i = a <;> simp [atom, hi]

private lemma col_atom (a b : V) (d : ℝ) (j : V) :
    ∑ i, atom a b d i j = if j = b then d else 0 := by simp [atom]

private lemma total_atom (a b : V) (d : ℝ) : ∑ i, ∑ j, atom a b d i j = d := by
  simp only [row_atom]; simp

private lemma val_add (K : ℝ) (S : V → ℝ) (μ ν : V → V → ℝ) :
    value K S (μ + ν) = value K S μ + value K S ν := by
  simp only [value, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma val_sub (K : ℝ) (S : V → ℝ) (μ ν : V → V → ℝ) :
    value K S (μ - ν) = value K S μ - value K S ν := by
  simp only [value, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma val_atom (K : ℝ) (S : V → ℝ) (a b : V) (d : ℝ) :
    value K S (atom a b d) = d * price K S a b := by
  simp [value, atom, ite_mul, Finset.sum_ite_irrel]

private lemma full_row {l r S : V → ℝ} {w K : ℝ} (hK : ∀ i, S i < K)
    (M : V → V → ℝ) (h : valid l r S w M)
    (opt : ∀ N, valid l r S w N → value K S N ≤ value K S M)
    (u a : V) (hu : S a < S u) (ha : 0 < ∑ v, M a v) : ∑ v, M u v = l u := by
  by_contra hne
  have slack := lt_of_le_of_ne (h.2.1 u) hne
  obtain ⟨v, hv⟩ : ∃ v, 0 < M a v := by
    by_contra! hn
    exact ha.not_ge (Finset.sum_nonpos fun i _ => hn i)
  have fav : 0 ≤ S a + S v := le_of_not_gt fun h' => hv.ne' (h.2.2.2.1 a v h')
  let d := min (l u - ∑ j, M u j) (M a v)
  have hd : 0 < d := lt_min (sub_pos.mpr slack) hv
  have hd₁ : d ≤ l u - ∑ j, M u j := min_le_left _ _
  have hd₂ : d ≤ M a v := min_le_right _ _
  let N := M + atom u v d - atom a v d
  have hn : valid l r S w N := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i j
      have hnn : 0 ≤ atom u v d i j := by unfold atom; split_ifs <;> linarith
      have hle : atom a v d i j ≤ M i j := by
        unfold atom; split_ifs with he hf
        · subst i; subst j; exact hd₂
        all_goals exact h.1 i j
      change 0 ≤ M i j + atom u v d i j - atom a v d i j
      linarith only [hnn, hle]
    · intro i
      simp only [N, Pi.sub_apply, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, row_atom]
      split_ifs with he hf hg
      · subst i; linarith [h.2.1 u]
      · subst i; linarith
      all_goals linarith [h.2.1 i]
    · intro j
      simp only [N, Pi.sub_apply, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, col_atom,
        add_sub_cancel_right]
      exact h.2.2.1 j
    · intro i j hij
      simp only [N, Pi.sub_apply, Pi.add_apply, h.2.2.2.1 i j hij, atom]
      split_ifs <;> subst_vars <;> linarith
    · simp only [N, Pi.sub_apply, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        total_atom, h.2.2.2.2, add_sub_cancel_right]
  have bad := opt N hn
  simp only [N, val_sub, val_add, val_atom] at bad
  unfold price at bad
  linarith only [bad, mul_pos hd (mul_pos (sub_pos.mpr hu) (sub_pos.mpr (hK v)))]

private lemma reverse_valid {l r S : V → ℝ} {w : ℝ} {M : V → V → ℝ} (h : valid l r S w M) :
    valid r l S w (fun u v => M v u) := by
  exact ⟨fun u v => h.1 v u, h.2.2.1, h.2.1, fun u v h' => h.2.2.2.1 v u (by rwa [add_comm]),
    Finset.sum_comm.trans h.2.2.2.2⟩

private lemma reverse_val (K : ℝ) (S : V → ℝ) (M : V → V → ℝ) :
    value K S (fun u v => M v u) = value K S M := by
  unfold value
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold price; ring

private lemma no_crossing {l r S : V → ℝ} {w K : ℝ}
    (M : V → V → ℝ) (h : valid l r S w M)
    (opt : ∀ N, valid l r S w N → value K S N ≤ value K S M)
    (u v a b : V) (hu : 0 < M u v) (ha : 0 < M a b) (hx : S a < S u) : S v ≤ S b := by
  by_contra! hy
  have hu' : u ≠ a := fun h' => hx.ne (congrArg S h'.symm)
  have hv' : v ≠ b := fun h' => hy.ne (congrArg S h'.symm)
  have fav : 0 ≤ S a + S b := le_of_not_gt fun h' => ha.ne' (h.2.2.2.1 a b h')
  let d := min (M u v) (M a b)
  have hd : 0 < d := lt_min hu ha
  have hd₁ : d ≤ M u v := min_le_left _ _
  have hd₂ : d ≤ M a b := min_le_right _ _
  let N := M + atom u b d + atom a v d - atom u v d - atom a b d
  have hn : valid l r S w N := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i j
      have hnn (x y : V) : 0 ≤ atom x y d i j := by unfold atom; split_ifs <;> linarith
      have hle : atom u v d i j + atom a b d i j ≤ M i j := by
        by_cases hi : i = u
        · subst i
          by_cases hj : j = v
          · subst j; simpa [atom, hu'] using hd₁
          · simpa [atom, hu', hj] using h.1 u j
        by_cases hi' : i = a
        · subst i
          by_cases hj : j = b
          · subst j; simpa [atom, hi] using hd₂
          · simpa [atom, hi, hj] using h.1 a j
        simpa [atom, hi, hi'] using h.1 i j
      simp only [N, Pi.add_apply, Pi.sub_apply]
      linarith only [hnn u b, hnn a v, hle]
    · intro i
      simp only [N, Pi.sub_apply, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, row_atom]
      linarith only [h.2.1 i]
    · intro j
      simp only [N, Pi.sub_apply, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, col_atom]
      linarith only [h.2.2.1 j]
    · intro i j hij
      have hz (x y : V) (hh : 0 ≤ S x + S y) : atom x y d i j = 0 := by
        unfold atom; split_ifs <;> subst_vars <;> linarith
      simp only [N, Pi.sub_apply, Pi.add_apply, h.2.2.2.1 i j hij,
        hz u b (by linarith), hz a v (by linarith), hz u v (by linarith), hz a b fav, add_zero, sub_zero]
    · simp only [N, Pi.sub_apply, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        total_atom, h.2.2.2.2, add_sub_cancel_right]
  have bad := opt N hn
  simp only [N, val_sub, val_add, val_atom, price] at bad
  linarith only [bad, mul_pos hd (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))]

private lemma extend {l r S : V → ℝ} {w : ℝ} {M : V → V → ℝ} (h : valid l r S w M) :
    ∃ N : V → V → ℝ, (∀ u v, M u v ≤ N u v) ∧
      (∀ u, ∑ v, N u v ≤ l u) ∧ (∀ v, ∑ u, N u v ≤ r v) ∧
      ∑ u, ∑ v, N u v = min (∑ i, l i) (∑ j, r j) := by
  let a := fun i => l i - ∑ j, M i j
  let b := fun j => r j - ∑ i, M i j
  have ha (i) : 0 ≤ a i := sub_nonneg.mpr (h.2.1 i)
  have hb (j) : 0 ≤ b j := sub_nonneg.mpr (h.2.2.1 j)
  let x := ∑ i, a i
  let y := ∑ j, b j
  have hx : 0 ≤ x := Finset.sum_nonneg fun i _ => ha i
  have hy : 0 ≤ y := Finset.sum_nonneg fun j _ => hb j
  have ex : x = (∑ i, l i) - w := by unfold x a; rw [Finset.sum_sub_distrib, h.2.2.2.2]
  have ey : y = (∑ j, r j) - w := by
    unfold y b; rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun j i => M i j), h.2.2.2.2]
  let d := max x y
  have hd : 0 ≤ d := hx.trans (le_max_left _ _)
  have le (a z : ℝ) (ha : 0 ≤ a) (hz : z ≤ d) : a * z / d ≤ a := by
    rcases hd.eq_or_lt with he | he
    · rw [← he, div_zero]; exact ha
    exact (div_le_iff₀ he).mpr (mul_le_mul_of_nonneg_left hz ha)
  refine ⟨fun i j => M i j + a i * b j / d, fun i j => le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (ha i) (hb j)) hd), ?_, ?_, ?_⟩
  · intro i
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hh := le (a i) y (ha i) (le_max_right x y)
    unfold a y at hh; unfold a; linarith
  · intro j
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, mul_comm]
    have hh := le (b j) x (hb j) (le_max_left x y)
    unfold b x at hh; unfold b; linarith
  · have eq : x * y / d = min x y := by
      rcases le_total x y with hxy|hyx
      · rw [min_eq_left hxy, show d = y from max_eq_right hxy]
        rcases hy.eq_or_lt with he | he
        · have : x = 0 := by linarith
          rw [this, zero_mul, zero_div]
        rw [mul_div_cancel_right₀ _ he.ne']
      · rw [min_eq_right hyx, show d = x from max_eq_left hyx, mul_comm]
        rcases hx.eq_or_lt with he | he
        · have : y = 0 := by linarith
          rw [this, zero_mul, zero_div]
        rw [mul_div_cancel_right₀ _ he.ne']
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.sum_mul, h.2.2.2.2]
    change w + x * y / d = _
    rw [eq, ex, ey, min_sub_sub_right]
    ring

private lemma prefix_optimum (ρ S : V → ℝ) (μ : V → V → ℝ)
    (hμ : IsOptimalMassMatching ρ S (fixedTies ρ) μ) :
    ∃ ν, IsOptimalMassMatching ρ S (fixedTies ρ) ν ∧
      winMass S (fixedTies ρ) ν = winMass S (fixedTies ρ) μ ∧ HasPrefixProperty ρ S ν := by
  let l := firstMass ρ S (fixedTies ρ)
  let r := secondMass ρ S (fixedTies ρ)
  let w := winMass S (fixedTies ρ) μ
  let F := fun u v => μ u v * favFrac S (fixedTies ρ) u v
  have hf (u v) : 0 ≤ F u v ∧ F u v ≤ μ u v := by
    have := hμ.1.1 u v
    simp only [F, favFrac, fixedTies]
    split_ifs <;> simp [this]
  have hF : valid l r S w F := by
    refine ⟨fun u v => (hf u v).1, fun u => (Finset.sum_le_sum fun v _ => (hf u v).2).trans
      (hμ.1.2.1 u), fun v => (Finset.sum_le_sum fun u _ => (hf u v).2).trans (hμ.1.2.2.1 v), ?_, rfl⟩
    intro u v hneg
    simp [F, favFrac, hneg.not_gt, hneg.ne]
  let K := supNormOn Finset.univ S + 1
  have hK (u : V) : S u < K := by
    have h := Finset.le_sup (f := fun j => ‖S j‖₊) (Finset.mem_univ u)
    have hb : |S u| ≤ supNormOn Finset.univ S := by
      simpa [Real.norm_eq_abs] using (show (‖S u‖₊ : ℝ) ≤ supNormOn Finset.univ S from h)
    unfold K; linarith [le_abs_self (S u)]
  obtain ⟨M,hm,hopt⟩ := best_exists K F hF
  obtain ⟨N,hN,hl,hr,ht⟩ := extend hm
  have hn (u v) := (hm.1 u v).trans (hN u v)
  have matchN : IsMassMatching ρ S (fixedTies ρ) N := ⟨hn,hl,hr,ht⟩
  let G := fun u v => N u v * favFrac S (fixedTies ρ) u v
  have hle (u v) : M u v ≤ G u v := by
    rcases lt_or_ge (S u + S v) 0 with h|h
    · rw [hm.2.2.2.1 u v h]; simp [G, favFrac, h.not_gt, h.ne]
    rcases h.eq_or_lt with he|he
    · simpa [G, favFrac, fixedTies, ← he] using hN u v
    · simpa [G, favFrac, he] using hN u v
  have heq : (∑ u, ∑ v, M u v) = ∑ u, ∑ v, G u v := by
    refine le_antisymm (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hle u v) ?_
    rw [hm.2.2.2.2]
    exact hμ.2 N matchN
  have hwin : winMass S (fixedTies ρ) N = w := heq.symm.trans hm.2.2.2.2
  have he : M = G := by
    funext u v
    have he' := (Finset.sum_eq_sum_iff_of_le (fun i _ => Finset.sum_le_sum
      (fun j _ => hle i j))).mp heq u (Finset.mem_univ u)
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle u j)).mp he' v (Finset.mem_univ v)
  refine ⟨N, ⟨matchN, fun ν hν => (hμ.2 ν hν).trans_eq hwin.symm⟩, hwin, ?_⟩
  have rev : ∀ N, valid r l S w N → value K S N ≤ value K S (fun u v => M v u) := by
    intro P hp
    have hh := hopt _ (reverse_valid hp)
    exact (reverse_val K S P).symm.trans_le (hh.trans_eq (reverse_val K S M).symm)
  have hrow := full_row hK M hm hopt
  have hcol := full_row hK _ (reverse_valid hm) rev
  have hcross := no_crossing M hm hopt
  rw [he] at hrow hcol hcross
  exact ⟨hrow,hcol,hcross⟩

end

theorem solution {V : Type} [Fintype V] (ρ : V → ℝ) (hρ : IsMassDistribution ρ) (X Y : V → ℝ) :
    (∀ μ, IsOptimalMassMatching ρ X (fixedTies ρ) μ →
      ∃ μ', IsOptimalMassMatching ρ X (fixedTies ρ) μ' ∧
        winMass X (fixedTies ρ) μ' = winMass X (fixedTies ρ) μ ∧ HasPrefixProperty ρ X μ') ∧
    (∀ ν, IsOptimalMassMatching ρ Y (fixedTies ρ) ν →
      ∃ ν', IsOptimalMassMatching ρ Y (fixedTies ρ) ν' ∧
        winMass Y (fixedTies ρ) ν' = winMass Y (fixedTies ρ) ν ∧ HasPrefixProperty ρ Y ν') :=
  ⟨prefix_optimum ρ X, prefix_optimum ρ Y⟩
