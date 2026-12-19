-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.theorem_A_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:23:35.258258+00:00
-- url     : https://prove2.me/submissions/1c030f15-b4b4-4457-b54c-e39025459236

import Mathlib
import Definitions.hex_4d.hex_66.Def_SingleSampleCombPI_XOS_Supplement_Transfer

open SingleSampleCombPI.XOS SingleSampleCombPI.XOS.Supplement

open ComplementFreeCA.XOSGreedy

private noncomputable abbrev H := SingleSampleCombPI.XOS.Supplement.harmonic

private lemma hsucc (n : ℕ) : H (n+1) = H n + 1 / (n + 1 : ℝ) := by
  unfold H SingleSampleCombPI.XOS.Supplement.harmonic
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma hcast (n : ℕ) : H n = (_root_.harmonic n : ℝ) := by
  induction n with
  | zero => simp [H, SingleSampleCombPI.XOS.Supplement.harmonic]
  | succ n ih => rw [hsucc, ih, harmonic_succ]; push_cast; rw [one_div]

private lemma hmono : Monotone H := by
  apply monotone_nat_of_le_succ
  intro n
  rw [hsucc]
  exact le_add_of_nonneg_right (by positivity)

private lemma hnn (n : ℕ) : 0 ≤ H n := by
  simpa [H, SingleSampleCombPI.XOS.Supplement.harmonic] using hmono (Nat.zero_le n)

private lemma charge {a b : ℕ} (h : a ≤ b) {d v : ℝ} (hd : 0 ≤ d) (hv : b*d ≤ v) :
    ((b:ℝ)-a)*d + H a * v ≤ H b * v := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [Nat.cast_succ] at hv ⊢
    have e : d ≤ 1 / (b+1:ℝ) * v := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
      exact hv
    rw [hsucc]
    linarith [ih (by linarith)]

private lemma priceBundle {m : ℕ} (v : BundleValue m) (hv : BundleSubadditive v)
    (U : Finset (Fin m)) :
    ∃ p : Fin m → ℝ, (∀ j, 0 ≤ p j) ∧ (∀ j ∉ U, p j = 0) ∧
      v U ≤ ∑ j ∈ U, p j ∧ ∀ T ⊆ U, (∑ j ∈ T, p j) ≤ H T.card * v T := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : U.Nonempty
    · let F := U.powerset.filter Finset.Nonempty
      have hf : U ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), h⟩
      obtain ⟨A, ha, hmin⟩ := Finset.exists_min_image F (fun T => v T / T.card) ⟨U, hf⟩
      obtain ⟨ha', ha0⟩ := Finset.mem_filter.mp ha
      have hau := Finset.mem_powerset.mp ha'
      let d := v A / A.card
      have hd : 0 ≤ d := div_nonneg (hv.1.2.1 _) (Nat.cast_nonneg _)
      obtain ⟨p, hp, hs, hlo, hup⟩ := ih _ (Finset.sdiff_ssubset hau ha0)
      let q := fun j => if j ∈ A then d else p j
      have eq (T : Finset (Fin m)) : (∑ j ∈ T, q j) = ((T ∩ A).card : ℝ) * d + ∑ j ∈ T \ A, p j := by
        rw [← Finset.sum_inter_add_sum_sdiff T A]
        congr 1
        · calc
            _ = ∑ _j ∈ T ∩ A, d := Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_inter.mp hj).2
            _ = _ := by simp
        · exact Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_sdiff.mp hj).2
      refine ⟨q, fun j => by unfold q; split <;> [exact hd; exact hp j], ?_, ?_, ?_⟩
      · intro j hj
        exact (if_neg (mt (@hau j) hj)).trans (hs j (mt (@Finset.sdiff_subset _ _ U A j) hj))
      · have hn : 0 < (A.card:ℝ) := by exact_mod_cast ha0.card_pos
        rw [eq, Finset.inter_eq_right.mpr hau, show (A.card:ℝ)*d = v A by exact mul_div_cancel₀ _ hn.ne']
        have hv' := hv.2 (U \ A) A
        rw [Finset.sdiff_union_of_subset hau] at hv'
        linarith
      · intro T hT
        by_cases ht : T.Nonempty
        · have hta : T \ A ⊆ U \ A := by
            intro j hj
            exact Finset.mem_sdiff.mpr ⟨hT (Finset.mem_sdiff.mp hj).1, (Finset.mem_sdiff.mp hj).2⟩
          have h1 := (hup _ hta).trans (mul_le_mul_of_nonneg_left (hv.1.2.2 Finset.sdiff_subset) (hnn _))
          have ht' : 0 < (T.card:ℝ) := by exact_mod_cast ht.card_pos
          have h2 : (T.card:ℝ) * d ≤ v T := (le_div_iff₀' ht').mp
            (hmin T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, ht⟩))
          have h3 := charge (Finset.card_le_card (Finset.sdiff_subset (s := T) (t := A))) hd h2
          have h4 : ((T \ A).card:ℝ) + (T ∩ A).card = T.card := by
            exact_mod_cast Finset.card_sdiff_add_card_inter T A
          rw [eq, show ((T ∩ A).card:ℝ) = T.card - ((T \ A).card:ℝ) by linarith]
          exact (add_le_add_right h1 _).trans h3
        · rw [Finset.not_nonempty_iff_eq_empty.mp ht]; simp [hv.1.1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => 0, by simp, by simp, by simp [hv.1.1], by simp [hv.1.1]⟩

private lemma approxs {m : ℕ} (hpos : 0 < H m) (v : BundleValue m) (hv : BundleSubadditive v) :
    ∃ w : BundleValue m, BundleXOS w ∧ ∀ U, v U / H m ≤ w U ∧ w U ≤ v U := by
  classical
  choose p hn hs hlo hup using priceBundle v hv
  let q := fun (U : Finset (Fin m)) j => p U j / H m
  let E : XOSExpr m := {
    clauses := Finset.univ.image q
    nonempty := Finset.univ_nonempty.image _
    nonneg := by
      intro f hf j
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hf
      exact div_nonneg (hn U j) hpos.le }
  refine ⟨E.val, ⟨E, fun _ => rfl⟩, ?_⟩
  intro U
  have atU : q U ∈ E.clauses := Finset.mem_image.mpr ⟨U, Finset.mem_univ _, rfl⟩
  constructor
  · apply le_trans _ (Finset.le_sup' (fun w => ∑ j ∈ U, w j) atU)
    unfold q
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hlo U) hpos.le
  · apply Finset.sup'_le
    intro w hw
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hw
    unfold q
    rw [← Finset.sum_div, div_le_iff₀ hpos, mul_comm]
    have e : (∑ j ∈ U ∩ T, p T j) = ∑ j ∈ U, p T j := Finset.sum_subset
      Finset.inter_subset_left (fun j hj h => hs T j fun ht => h (Finset.mem_inter.mpr ⟨hj, ht⟩))
    rw [← e]
    exact (hup T _ Finset.inter_subset_right).trans (mul_le_mul
      (hmono (by simpa using Finset.card_le_univ (U ∩ T)))
      (hv.1.2.2 Finset.inter_subset_left) (hv.1.2.1 _) hpos.le)

private lemma optApprox {n m : ℕ} (r s : Fin n → BundleValue m)
    (hpos : 0 < H m) (h : ∀ i U, r i U / H m ≤ s i U) :
    bundleOpt r / H m ≤ bundleOpt s := by
  classical
  let A := Finset.univ.filter (fun x : Fin n → Finset (Fin m) => bundleFeasible x)
  have hn : (fun _ => ∅) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => by simp⟩
  obtain ⟨x, hx, hm⟩ := Finset.exists_max_image A (fun x => ∑ i, r i (x i)) ⟨_, hn⟩
  have hr : bundleOpt r = ∑ i, r i (x i) := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨x, (Finset.mem_filter.mp hx).2, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  rw [hr, Finset.sum_div]
  refine le_trans (Finset.sum_le_sum fun i _ => h i (x i)) ?_
  apply le_csSup _ (show (∑ i, s i (x i)) ∈ {z | ∃ y, bundleFeasible y ∧ z = ∑ i, s i (y i)}
    from ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩)
  exact (Set.finite_range (fun y : Fin n → Finset (Fin m) => ∑ i, s i (y i))).bddAbove.mono
    (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)

private lemma transformRun {n m : ℕ} (T : BundleValue m → BundleValue m) (S : BundlePolicy n m)
    (ω : S.Ω) (s r : Fin n → BundleValue m) (ρ : Equiv.Perm (Fin n)) :
    bundleRun (transformPolicy T S) ω s r ρ = bundleRun S ω (T ∘ s) (T ∘ r) ρ := by
  funext i
  simp [bundleRun, transformPolicy, prefixOf, List.map_map, Function.comp_def]

private lemma transfer {n m : ℕ} (T : BundleValue m → BundleValue m)
    (hT : ∀ v, BundleSubadditive v → BundleXOS (T v) ∧
      ∀ U, v U / H m ≤ T v U ∧ T v U ≤ v U)
    (hpos : 0 < H m) (α : ℝ) (hα : 0 ≤ α) (S : BundlePolicy n m) (hS : S.Guarantee BundleXOS α) :
    (transformPolicy T S).Guarantee BundleSubadditive (α / H m) := by
  constructor
  · intro ω s r ρ hs hr
    change bundleFeasible (bundleRun (transformPolicy T S) ω s r ρ)
    rw [transformRun T S ω s r ρ]
    exact hS.1 _ _ _ _ (fun i => (hT _ (hs i)).1) (fun i => (hT _ (hr i)).1)
  intro V hV ρ
  let W := fun i k => T (V i k)
  let s := fun (c : Fin n → Bool) i => (gogPair (V i) (c i)).1
  let r := fun (c : Fin n → Bool) i => (gogPair (V i) (c i)).2
  have es (c : Fin n → Bool) : (fun i => (gogPair (W i) (c i)).1) = T ∘ s c := by
    funext i; simp only [Function.comp_apply, W, s, gogPair]; cases c i <;> rfl
  have er (c : Fin n → Bool) : (fun i => (gogPair (W i) (c i)).2) = T ∘ r c := by
    funext i; simp only [Function.comp_apply, W, r, gogPair]; cases c i <;> rfl
  have hr (c : Fin n → Bool) (i) : BundleSubadditive (r c i) := by
    unfold r gogPair; cases c i <;> exact hV _ _
  have goal := hS.2 W (fun i k => (hT _ (hV i k)).1) ρ
  refine le_trans ?_ (goal.trans ?_)
  · unfold avg
    rw [mul_left_comm, mul_left_comm (ENNReal.ofReal α)]
    apply mul_le_mul_right
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [er, ← ENNReal.ofReal_mul (div_nonneg hα hpos.le), ← ENNReal.ofReal_mul hα,
      div_mul_eq_mul_div, mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (optApprox (r c) (T ∘ r c) hpos (fun i U => ((hT _ (hr c i)).2 U).1)) hα)
  · apply MeasureTheory.lintegral_mono
    intro ω
    apply mul_le_mul_right
    refine Finset.sum_le_sum fun c _ => ?_
    have eq : ∀ i, (gogPair (W i) (c i)).2 = T (r c i) := fun i => congrFun (er c) i
    dsimp only
    rw [transformRun T S ω (s c) (r c) ρ, es, er]
    apply ENNReal.ofReal_le_ofReal
    apply Finset.sum_le_sum
    intro i _
    rw [eq i]
    exact ((hT _ (hr c i)).2 _).2

theorem solution (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (hα : α ∈ Set.Icc 0 1)
    (S : (n : ℕ) → BundlePolicy n m)
    (hS : ∀ n, (S n).Guarantee BundleXOS α) :
    ∃ T : BundleValue m → BundleValue m,
      (∀ v, BundleSubadditive v → BundleXOS (T v) ∧
        ∀ U, v U / SingleSampleCombPI.XOS.Supplement.harmonic m ≤ T v U ∧ T v U ≤ v U) ∧
      (∀ n, (transformPolicy T (S n)).Guarantee BundleSubadditive (α/SingleSampleCombPI.XOS.Supplement.harmonic m)) ∧
      (3 ≤ m → α/(2*Real.log m) ≤ α/SingleSampleCombPI.XOS.Supplement.harmonic m) := by
  classical
  have hp : 0 < H m := by
    rw [hcast]
    exact_mod_cast (_root_.harmonic_pos (Nat.ne_of_gt hm))
  have ex : ∀ v : BundleValue m, ∃ w : BundleValue m, BundleSubadditive v →
      BundleXOS w ∧ ∀ U, v U / H m ≤ w U ∧ w U ≤ v U := by
    intro v
    by_cases hv : BundleSubadditive v
    · obtain ⟨w, hw⟩ := approxs hp v hv
      exact ⟨w, fun _ => hw⟩
    exact ⟨v, fun h => (hv h).elim⟩
  choose T hT using ex
  refine ⟨T, hT, fun n => transfer T hT hp α hα.1 (S n) (hS n), ?_⟩
  intro hm3
  have hl : 1 ≤ Real.log m := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hm3))
  apply div_le_div_of_nonneg_left hα.1 hp
  change H m ≤ _
  rw [hcast]
  linarith [harmonic_le_one_add_log m]
