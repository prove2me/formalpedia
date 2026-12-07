-- Prove2me | solution 1 for DistortedCondExp.tower_of_eq_3_12
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T17:52:41.015042+00:00
-- url     : https://prove2.me/submissions/c7b98cbc-4a6d-4223-b5ab-f59feceaea6a

import Mathlib
import Definitions.hex_f3.hex_71.Def_DistortedCondExp_Distortion
import Definitions.hex_cc.hex_c3.Def_DistortedCondExp_Tree
import Definitions.hex_b3.hex_04.Def_DistortedCondExp_Dynamic
import Theorems.hex_4f.hex_f0.Thm_DistortedCondExp_q_mem_Ioo
import Theorems.hex_a9.hex_e0.Thm_DistortedCondExp_lemma_3_3

open MeasureTheory Set
open DistortedCondExp

private lemma lev_le {N : ℕ} (i : ℕ) (ω : Path N) : lev i ω ≤ i := by
  unfold lev
  calc (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true).card
      ≤ (Finset.univ.filter fun m : Fin N => (m : ℕ) < i).card := by
        apply Finset.card_le_card
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact hm.1
    _ = ((Finset.univ.filter fun m : Fin N => (m : ℕ) < i).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range i).card := by
        apply Finset.card_le_card
        intro m hm
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨k, hk, rfl⟩
        exact Finset.mem_range.mpr hk
    _ = i := Finset.card_range i

private lemma X_eq_iff_lev_eq {N : ℕ} {x p : ℕ → ℕ → ℝ} (htree : IsBinomialTree N x p)
    {i : ℕ} (hi : i ≤ N) (ω₁ ω₂ : Path N) :
    X x i ω₁ = X x i ω₂ ↔ lev i ω₁ = lev i ω₂ := by
  constructor
  · intro h
    exact (htree.1 i hi).injOn (lev_le i ω₁) (lev_le i ω₂) h
  · intro h
    simp [X, h]

private lemma pathWeight_pos {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) (ω : Path N) :
    0 < pathWeight r ω := by
  unfold pathWeight
  apply Finset.prod_pos
  intro m _
  have hrm := hr m.1 (lev m.1 ω) (lev_le m.1 ω) m.2
  split_ifs
  · exact hrm.1
  · linarith

private lemma prob_pos_of_mem {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1)
    {A : Set (Path N)} {ω₀ : Path N} (hω₀ : ω₀ ∈ A) :
    0 < prob r A := by
  classical
  unfold prob
  apply Finset.sum_pos
  · intro ω _
    exact pathWeight_pos hr ω
  · exact ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₀⟩⟩

private def truncPath {N : ℕ} (i : ℕ) (ω : Path N) : Path N :=
  fun m => if (m : ℕ) < i then ω m else false

private lemma lev_truncPath {N : ℕ} (i : ℕ) (ω : Path N) :
    lev i (truncPath i ω) = lev i ω := by
  unfold lev truncPath
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hm, h⟩
    rw [if_pos hm] at h
    exact ⟨hm, h⟩
  · rintro ⟨hm, h⟩
    exact ⟨hm, by rw [if_pos hm]; exact h⟩

private lemma truncPath_idem {N : ℕ} (i : ℕ) (ω : Path N) :
    truncPath i (truncPath i ω) = truncPath i ω := by
  funext m
  simp only [truncPath]
  split_ifs <;> rfl

private lemma mem_histAtom_self {N : ℕ} (i : ℕ) (ω : Path N) :
    ω ∈ histAtom i ω := fun _ _ => rfl

private lemma cexp_node_eq_const {N : ℕ} {x p r : ℕ → ℕ → ℝ}
    (htree : IsBinomialTree N x p)
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1)
    {i : ℕ} (hi : i ≤ N) (f : Path N → ℝ) (c : ℝ) (ω₀ : Path N)
    (hconst : ∀ ω : Path N, X x i ω = X x i ω₀ → cexp r f (histAtom i ω) = c) :
    cexp r f {ω' : Path N | X x i ω' = X x i ω₀} = c := by
  classical
  let A : Set (Path N) := {ω' : Path N | X x i ω' = X x i ω₀}
  let S : Finset (Path N) := Finset.univ.filter (fun ω' => ω' ∈ A)
  let T : Finset (Path N) := S.image (truncPath i)
  have hfiber : ∀ π ∈ T,
      S.filter (fun ω' => truncPath i ω' = π) =
        Finset.univ.filter (fun ω' => ω' ∈ histAtom i π) := by
    intro π hπ
    rcases Finset.mem_image.mp hπ with ⟨ω₁, hω₁, rfl⟩
    have hω₁A : X x i ω₁ = X x i ω₀ := (Finset.mem_filter.mp hω₁).2
    ext ω'
    dsimp only [S]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change (X x i ω' = X x i ω₀ ∧ truncPath i ω' = truncPath i ω₁) ↔
      ∀ m : Fin N, (m : ℕ) < i → ω' m = truncPath i ω₁ m
    constructor
    · rintro ⟨_, htr⟩ m hm
      have := congrFun htr m
      simpa [truncPath, hm] using this
    · intro hha
      have htr : truncPath i ω' = truncPath i ω₁ := by
        funext m
        simp only [truncPath]
        split_ifs with hm
        · have := hha m hm
          simpa [truncPath, hm] using this
        · rfl
      refine ⟨?_, htr⟩
      rw [X_eq_iff_lev_eq htree hi, ← lev_truncPath i ω', htr, lev_truncPath i ω₁]
      exact (X_eq_iff_lev_eq htree hi _ _).mp hω₁A
  have hnum : ∑ ω' ∈ S, pathWeight r ω' * f ω' = c * prob r A := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := truncPath i) (t := T)
      (fun ω' hω' => Finset.mem_image_of_mem _ hω')]
    have hterm : ∀ π ∈ T,
        ∑ ω' ∈ S.filter (fun ω' => truncPath i ω' = π), pathWeight r ω' * f ω' =
          c * prob r (histAtom i π) := by
      intro π hπ
      rw [hfiber π hπ]
      rcases Finset.mem_image.mp hπ with ⟨ω₁, hω₁, rfl⟩
      have hω₁A : X x i ω₁ = X x i ω₀ := (Finset.mem_filter.mp hω₁).2
      have hπA : X x i (truncPath i ω₁) = X x i ω₀ := by
        rw [X_eq_iff_lev_eq htree hi, lev_truncPath]
        exact (X_eq_iff_lev_eq htree hi _ _).mp hω₁A
      have hc := hconst (truncPath i ω₁) hπA
      have hp : prob r (histAtom i (truncPath i ω₁)) ≠ 0 :=
        ne_of_gt (prob_pos_of_mem hr (mem_histAtom_self i _))
      unfold cexp at hc
      exact (div_eq_iff hp).mp hc
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    unfold prob
    change ∑ π ∈ T, ∑ ω' ∈ Finset.univ.filter (fun ω' => ω' ∈ histAtom i π), pathWeight r ω' =
      ∑ ω' ∈ S, pathWeight r ω'
    rw [← Finset.sum_fiberwise_of_maps_to (g := truncPath i) (t := T)
      (fun ω' hω' => Finset.mem_image_of_mem _ hω')]
    apply Finset.sum_congr rfl
    intro π hπ
    rw [hfiber π hπ]
  have hpA : prob r A ≠ 0 := ne_of_gt (prob_pos_of_mem hr (ω₀ := ω₀) (by simp [A]))
  unfold cexp
  change (∑ ω' ∈ S, pathWeight r ω' * f ω') / prob r A = c
  rw [hnum, mul_div_cancel_right₀ c hpA]

private lemma uAux_nonneg {N : ℕ} {x q : ℕ → ℕ → ℝ} {g : ℝ → ℝ}
    (hq : ∀ i j, j ≤ i → i < N → 0 < q i j ∧ q i j < 1)
    (hg : ∀ y, 0 ≤ g y) {n : ℕ} (hn : n ≤ N) :
    ∀ d, d ≤ n → ∀ j, j ≤ n - d → 0 ≤ uAux x q g n d j := by
  intro d
  induction d with
  | zero =>
    intro _ j _
    exact hg (x n j)
  | succ d ih =>
    intro hd j hj
    simp only [uAux]
    have hqstep := hq (n - (d + 1)) j hj (by omega)
    have h1 : 0 ≤ uAux x q g n d (j + 1) := ih (by omega) (j + 1) (by omega)
    have h2 : 0 ≤ uAux x q g n d j := ih (by omega) j (by omega)
    have hq1 : 0 ≤ q (n - (d + 1)) j := le_of_lt hqstep.1
    have hq2 : 0 ≤ 1 - q (n - (d + 1)) j := by linarith [hqstep.2]
    exact add_nonneg (mul_nonneg hq1 h1) (mul_nonneg hq2 h2)

private lemma uAux_comp {x q : ℕ → ℕ → ℝ} {g h : ℝ → ℝ} {s t : ℕ} (hst : s ≤ t)
    (hh : ∀ j, j ≤ s → h (x s j) = uLemma x q g t s j) :
    ∀ d, d ≤ s → ∀ j, j ≤ s - d → uAux x q h s d j = uAux x q g t ((t - s) + d) j := by
  intro d
  induction d with
  | zero =>
    intro _ j hj
    simpa [uAux, uLemma] using hh j hj
  | succ d ih =>
    intro hd j hj
    have hidx : t - ((t - s) + d + 1) = s - (d + 1) := by omega
    have hstep : (t - s) + (d + 1) = ((t - s) + d) + 1 := by omega
    rw [hstep]
    simp only [uAux]
    rw [hidx, ih (by omega) (j + 1) (by omega), ih (by omega) j (by omega)]

private lemma uLemma_comp {x q : ℕ → ℕ → ℝ} {g h : ℝ → ℝ} {r s t : ℕ}
    (hrs : r ≤ s) (hst : s ≤ t)
    (hh : ∀ j, j ≤ s → h (x s j) = uLemma x q g t s j)
    {j : ℕ} (hj : j ≤ r) :
    uLemma x q h s r j = uLemma x q g t r j := by
  unfold uLemma
  have h := uAux_comp hst hh (s - r) (by omega) j (by omega)
  have heq : (t - s) + (s - r) = t - r := by omega
  rwa [heq] at h

private noncomputable def pwlInterp (a b : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => b 0
  | k + 1, y =>
      if y ≤ a k then pwlInterp a b k y
      else if y ≤ a (k + 1) then b k + (y - a k) / (a (k + 1) - a k) * (b (k + 1) - b k)
      else b (k + 1)

private lemma pwlInterp_props (a b : ℕ → ℝ) (s : ℕ)
    (ha : StrictMonoOn a (Iic s))
    (hb : ∀ j j', j ≤ j' → j' ≤ s → b j ≤ b j') :
    ∀ k, k ≤ s →
      Continuous (pwlInterp a b k) ∧
      Monotone (pwlInterp a b k) ∧
      (∀ y, b 0 ≤ pwlInterp a b k y ∧ pwlInterp a b k y ≤ b k) ∧
      (∀ y, a k ≤ y → pwlInterp a b k y = b k) ∧
      (∀ j, j ≤ k → pwlInterp a b k (a j) = b j) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨continuous_const, monotone_const, fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ => rfl, ?_⟩
    intro j hj
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    rfl
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨hcont_k, hmono_k, hbdd_k, htail_k, hval_k⟩
    have hak : a k < a (k + 1) := ha (show k ≤ s by omega) hk (Nat.lt_succ_self k)
    have hdenom : 0 < a (k + 1) - a k := sub_pos.mpr hak
    have hbk : b k ≤ b (k + 1) := hb k (k + 1) (Nat.le_succ k) hk
    let lin : ℝ → ℝ := fun y => b k + (y - a k) / (a (k + 1) - a k) * (b (k + 1) - b k)
    have hlin_cont : Continuous lin := by
      unfold lin
      fun_prop
    have hlin_ak : lin (a k) = b k := by
      simp [lin]
    have hlin_ak1 : lin (a (k + 1)) = b (k + 1) := by
      simp [lin, div_self (ne_of_gt hdenom)]
    have hlin_mono : Monotone lin := by
      intro y₁ y₂ hy
      unfold lin
      have hdiff : 0 ≤ b (k + 1) - b k := sub_nonneg.mpr hbk
      have hdiv : (y₁ - a k) / (a (k + 1) - a k) ≤ (y₂ - a k) / (a (k + 1) - a k) :=
        div_le_div_of_nonneg_right (sub_le_sub_right hy (a k)) (le_of_lt hdenom)
      linarith [mul_le_mul_of_nonneg_right hdiv hdiff]
    have hlin_ge : ∀ y, a k ≤ y → b k ≤ lin y := by
      intro y hy
      rw [← hlin_ak]
      exact hlin_mono hy
    have hlin_le : ∀ y, y ≤ a (k + 1) → lin y ≤ b (k + 1) := by
      intro y hy
      rw [← hlin_ak1]
      exact hlin_mono hy
    have hcont_right : Continuous (fun y => if y ≤ a (k + 1) then lin y else b (k + 1)) :=
      Continuous.if_le hlin_cont continuous_const continuous_id continuous_const
        (fun y hy => by rw [hy, hlin_ak1])
    have hcont : Continuous (pwlInterp a b (k + 1)) := by
      change Continuous (fun y => if y ≤ a k then pwlInterp a b k y
        else if y ≤ a (k + 1) then lin y else b (k + 1))
      refine Continuous.if_le hcont_k hcont_right continuous_id continuous_const ?_
      intro y hy
      rw [hy, hval_k k le_rfl, if_pos (le_of_lt hak), hlin_ak]
    have hmono : Monotone (pwlInterp a b (k + 1)) := by
      intro y₁ y₂ hy
      change (if y₁ ≤ a k then pwlInterp a b k y₁
        else if y₁ ≤ a (k + 1) then lin y₁ else b (k + 1)) ≤
        (if y₂ ≤ a k then pwlInterp a b k y₂
        else if y₂ ≤ a (k + 1) then lin y₂ else b (k + 1))
      by_cases h1 : y₁ ≤ a k
      · rw [if_pos h1]
        by_cases h2 : y₂ ≤ a k
        · rw [if_pos h2]
          exact hmono_k hy
        · rw [if_neg h2]
          by_cases h2' : y₂ ≤ a (k + 1)
          · rw [if_pos h2']
            exact le_trans (hbdd_k y₁).2 (hlin_ge y₂ (le_of_not_ge h2))
          · rw [if_neg h2']
            exact le_trans (hbdd_k y₁).2 hbk
      · rw [if_neg h1]
        have h2 : ¬ y₂ ≤ a k := fun h => h1 (le_trans hy h)
        rw [if_neg h2]
        by_cases h1' : y₁ ≤ a (k + 1)
        · rw [if_pos h1']
          by_cases h2' : y₂ ≤ a (k + 1)
          · rw [if_pos h2']
            exact hlin_mono hy
          · rw [if_neg h2']
            exact hlin_le y₁ h1'
        · rw [if_neg h1']
          have h2' : ¬ y₂ ≤ a (k + 1) := fun h => h1' (le_trans hy h)
          rw [if_neg h2']
    have hbdd : ∀ y, b 0 ≤ pwlInterp a b (k + 1) y ∧ pwlInterp a b (k + 1) y ≤ b (k + 1) := by
      intro y
      change b 0 ≤ (if y ≤ a k then pwlInterp a b k y
        else if y ≤ a (k + 1) then lin y else b (k + 1)) ∧
        (if y ≤ a k then pwlInterp a b k y
        else if y ≤ a (k + 1) then lin y else b (k + 1)) ≤ b (k + 1)
      have hb0k : b 0 ≤ b k := hb 0 k (Nat.zero_le k) (by omega)
      split_ifs with h1 h2
      · exact ⟨(hbdd_k y).1, le_trans (hbdd_k y).2 hbk⟩
      · exact ⟨le_trans hb0k (hlin_ge y (le_of_not_ge h1)), hlin_le y h2⟩
      · exact ⟨le_trans hb0k hbk, le_rfl⟩
    have htail : ∀ y, a (k + 1) ≤ y → pwlInterp a b (k + 1) y = b (k + 1) := by
      intro y hy
      change (if y ≤ a k then pwlInterp a b k y
        else if y ≤ a (k + 1) then lin y else b (k + 1)) = b (k + 1)
      rw [if_neg (by linarith)]
      split_ifs with h2
      · have heq : y = a (k + 1) := le_antisymm h2 hy
        rw [heq, hlin_ak1]
      · rfl
    have hval : ∀ j, j ≤ k + 1 → pwlInterp a b (k + 1) (a j) = b j := by
      intro j hj
      by_cases hjk : j ≤ k
      · have hle : a j ≤ a k := by
          rcases eq_or_lt_of_le hjk with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (ha (show j ≤ s by omega) (show k ≤ s by omega) hlt)
        change (if a j ≤ a k then pwlInterp a b k (a j)
          else if a j ≤ a (k + 1) then lin (a j) else b (k + 1)) = b j
        rw [if_pos hle]
        exact hval_k j hjk
      · have hj' : j = k + 1 := by omega
        subst hj'
        exact htail (a (k + 1)) le_rfl
    exact ⟨hcont, hmono, hbdd, htail, hval⟩

theorem solution (N : ℕ) (x p : ℕ → ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (htree : IsBinomialTree N x p) (hφ : ∀ n, 1 ≤ n → n ≤ N → IsDistortion (φ n))
    (h314 : Cond314 N x p φ)
    (Φ : ℕ → ℕ → ℝ → ℝ → ℝ) (hΦ : IsDynamicDistortion N Φ) (h312 : Satisfies312 N x p φ Φ) :
    IsTimeConsistent N x p Φ := by
  have _ := hΦ
  intro r s t hrs hst htN g hg ω
  let q := qPlus N x p φ
  have hq : ∀ i j, j ≤ i → i < N → 0 < q i j ∧ q i j < 1 :=
    q_mem_Ioo N x p φ htree hφ h314
  have hL33_t := lemma_3_3 N x p φ htree hφ h314 g hg t (by omega) htN
  -- Interpolate u_s on nodes x_{s,0} < ... < x_{s,s} into a function h ∈ ℐ
  let u_s : ℕ → ℝ := fun j => uLemma x q g t s j
  have hu_s_mono : ∀ j j', j ≤ j' → j' ≤ s → u_s j ≤ u_s j' :=
    hL33_t.1 s (by omega)
  have hu_s_nonneg : 0 ≤ u_s 0 :=
    uAux_nonneg hq hg.2.2.1 htN (t - s) (by omega) 0 (by omega)
  let h : ℝ → ℝ := pwlInterp (x s) u_s s
  have hprops := pwlInterp_props (x s) u_s s (htree.1 s (by omega)) hu_s_mono s le_rfl
  have hh_InI : InI h := by
    refine ⟨hprops.1, hprops.2.1, fun y => le_trans hu_s_nonneg (hprops.2.2.1 y).1, ?_⟩
    exact ⟨u_s s, by rintro _ ⟨y, rfl⟩; exact (hprops.2.2.1 y).2⟩
  have hh_val : ∀ j, j ≤ s → h (x s j) = uLemma x q g t s j := hprops.2.2.2.2
  -- Step 1: condE s t (g ∘ X t) = h ∘ X s pointwise
  have hinner : condE x p Φ s t (fun ω' : Path N => g (X x t ω')) = fun ω' : Path N => h (X x s ω') := by
    funext ω'
    rw [h312 s t hst htN g hg ω']
    have hcexp_s : cexp q (fun ω'' => g (X x t ω'')) {ω'' : Path N | X x s ω'' = X x s ω'} =
        uLemma x q g t s (lev s ω') := by
      apply cexp_node_eq_const htree hq (by omega)
      intro ω₁ hω₁
      rw [hL33_t.2 s (by omega) ω₁]
      rw [(X_eq_iff_lev_eq htree (by omega) ω₁ ω').mp hω₁]
    rw [hcexp_s, X, hh_val (lev s ω') (lev_le s ω')]
  -- Step 2: evaluate RHS via h312 and lemma_3_3 for (s, h)
  rw [hinner, h312 r s hrs (by omega) h hh_InI ω, h312 r t (by omega) htN g hg ω]
  have hL33_s := lemma_3_3 N x p φ htree hφ h314 h hh_InI s (by omega) (by omega)
  have hlhs : cexp q (fun ω' => g (X x t ω')) {ω' : Path N | X x r ω' = X x r ω} =
      uLemma x q g t r (lev r ω) := by
    apply cexp_node_eq_const htree hq (by omega)
    intro ω₁ hω₁
    rw [hL33_t.2 r (by omega) ω₁]
    rw [(X_eq_iff_lev_eq htree (by omega) ω₁ ω).mp hω₁]
  have hrhs : cexp q (fun ω' => h (X x s ω')) {ω' : Path N | X x r ω' = X x r ω} =
      uLemma x q h s r (lev r ω) := by
    apply cexp_node_eq_const htree hq (by omega)
    intro ω₁ hω₁
    rw [hL33_s.2 r (by omega) ω₁]
    rw [(X_eq_iff_lev_eq htree (by omega) ω₁ ω).mp hω₁]
  rw [hlhs, hrhs]
  exact (uLemma_comp (by omega) (by omega) hh_val (lev_le r ω)).symm
