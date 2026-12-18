-- Prove2me | solution 1 for QMA2ClassicalSep.Main.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:51:06.004556+00:00
-- url     : https://prove2.me/submissions/3f9301db-31ef-475d-bd6a-3318089f966c

import Definitions.hex_65.hex_ce.Def_QMA2ClassicalSep_Main_HardDist

open QMA2ClassicalSep.Main

namespace L52

open Finset

/-- exponential moment of the occupation number of a value `I` for a uniformly random map -/
theorem moment_identity {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (I : Y) (t : ℝ) :
    ∑ f : X → Y, t ^ (univ.filter (fun x => f x = I)).card =
      ((Fintype.card Y : ℝ) - 1 + t) ^ Fintype.card X := by
  have h1 : ∀ f : X → Y, t ^ (univ.filter (fun x => f x = I)).card =
      ∏ x, (if f x = I then t else 1) := by
    intro f
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp only [h1]
  rw [← Fintype.prod_sum (fun (_ : X) (y : Y) => if y = I then t else 1)]
  have hsum : ∑ y : Y, (if y = I then t else 1) = (Fintype.card Y : ℝ) - 1 + t := by
    rw [show (fun y => if y = I then t else (1 : ℝ)) = (fun y => (if y = I then t - 1 else 0) + 1) by
      funext y; split_ifs <;> ring]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [hsum, Finset.prod_const, Finset.card_univ]

theorem upper_tail_count {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (I : Y) (t a : ℝ) (ht : 1 ≤ t) :
    ((univ.filter (fun f : X → Y => a < ((univ.filter (fun x => f x = I)).card : ℝ))).card : ℝ) *
      t ^ a ≤ ((Fintype.card Y : ℝ) - 1 + t) ^ Fintype.card X := by
  rw [← moment_identity]
  have ht0 : 0 ≤ t := by linarith
  calc ((univ.filter (fun f : X → Y => a < ((univ.filter (fun x => f x = I)).card : ℝ))).card : ℝ) *
        t ^ a = ∑ f ∈ univ.filter (fun f : X → Y => a < ((univ.filter (fun x => f x = I)).card : ℝ)),
          t ^ a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ f ∈ univ.filter (fun f : X → Y => a < ((univ.filter (fun x => f x = I)).card : ℝ)),
          t ^ (univ.filter (fun x => f x = I)).card := by
        refine Finset.sum_le_sum (fun f hf => ?_)
        rw [Finset.mem_filter] at hf
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le ht hf.2.le
    _ ≤ ∑ f : X → Y, t ^ (univ.filter (fun x => f x = I)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => pow_nonneg ht0 _)

theorem lower_tail_count {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (I : Y) (s a : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ((univ.filter (fun f : X → Y => ((univ.filter (fun x => f x = I)).card : ℝ) < a)).card : ℝ) *
      s ^ a ≤ ((Fintype.card Y : ℝ) - 1 + s) ^ Fintype.card X := by
  rw [← moment_identity]
  calc ((univ.filter (fun f : X → Y => ((univ.filter (fun x => f x = I)).card : ℝ) < a)).card : ℝ) *
        s ^ a = ∑ f ∈ univ.filter (fun f : X → Y => ((univ.filter (fun x => f x = I)).card : ℝ) < a),
          s ^ a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ f ∈ univ.filter (fun f : X → Y => ((univ.filter (fun x => f x = I)).card : ℝ) < a),
          s ^ (univ.filter (fun x => f x = I)).card := by
        refine Finset.sum_le_sum (fun f hf => ?_)
        rw [Finset.mem_filter] at hf
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hf.2.le
    _ ≤ ∑ f : X → Y, s ^ (univ.filter (fun x => f x = I)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => pow_nonneg hs0.le _)

theorem pow_le_exp_mul (K : ℝ) (hK : 0 < K) (c : ℝ) (hc : -K ≤ c) (n : ℕ) :
    (K + c) ^ n ≤ K ^ n * Real.exp (c * (n / K)) := by
  have h1 : K + c = K * (1 + c / K) := by field_simp
  have h2 : 0 ≤ 1 + c / K := by
    have : -1 ≤ c / K := by rw [le_div_iff₀ hK]; linarith
    linarith
  rw [h1, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK.le n)
  calc (1 + c / K) ^ n ≤ (Real.exp (c / K)) ^ n := by
        apply pow_le_pow_left₀ h2
        have := Real.add_one_le_exp (c / K)
        linarith
    _ = Real.exp (c * (n / K)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

theorem log_bound_upper : eps0 + eps0 ^ 2 / 3 ≤ (1 + eps0) * Real.log (1 + eps0) := by
  have h := Real.le_log_one_add_of_nonneg (x := eps0) (by norm_num [eps0])
  have h2 : eps0 + eps0 ^ 2 / 3 ≤ (1 + eps0) * (2 * eps0 / (eps0 + 2)) := by
    norm_num [eps0]
  have h3 : (0 : ℝ) ≤ 1 + eps0 := by norm_num [eps0]
  calc eps0 + eps0 ^ 2 / 3 ≤ (1 + eps0) * (2 * eps0 / (eps0 + 2)) := h2
    _ ≤ (1 + eps0) * Real.log (1 + eps0) := mul_le_mul_of_nonneg_left h h3

theorem log_bound_lower : -eps0 + eps0 ^ 2 / 3 ≤ (1 - eps0) * Real.log (1 - eps0) := by
  have habs : |eps0| < 1 := by rw [abs_of_pos (by norm_num [eps0])]; norm_num [eps0]
  have h := Real.abs_log_sub_add_sum_range_le habs 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  rw [abs_of_pos (by norm_num [eps0] : (0 : ℝ) < eps0)] at h
  have h4 := (abs_le.mp h).1
  have hl : -eps0 - eps0 ^ 2 / 2 - eps0 ^ 3 / (1 - eps0) ≤ Real.log (1 - eps0) := by
    norm_num at h4 ⊢
    linarith
  have h2 : -eps0 + eps0 ^ 2 / 3 ≤ (1 - eps0) * (-eps0 - eps0 ^ 2 / 2 - eps0 ^ 3 / (1 - eps0)) := by
    norm_num [eps0]
  have h3 : (0 : ℝ) ≤ 1 - eps0 := by norm_num [eps0]
  calc -eps0 + eps0 ^ 2 / 3 ≤ (1 - eps0) * (-eps0 - eps0 ^ 2 / 2 - eps0 ^ 3 / (1 - eps0)) := h2
    _ ≤ (1 - eps0) * Real.log (1 - eps0) := mul_le_mul_of_nonneg_left hl h3

theorem upper_tail {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (I : Y) (μ : ℝ) (hY : 0 < Fintype.card Y)
    (hμ : (Fintype.card X : ℝ) / (Fintype.card Y : ℝ) = μ) (hμ0 : 0 < μ) :
    ((univ.filter (fun f : X → Y =>
        (1 + eps0) * μ < ((univ.filter (fun x => f x = I)).card : ℝ))).card : ℝ) ≤
      Real.exp (-(eps0 ^ 2 * μ) / 3) * (Fintype.card Y : ℝ) ^ Fintype.card X := by
  have hK : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hY
  have h1 := upper_tail_count (X := X) I (1 + eps0) ((1 + eps0) * μ) (by norm_num [eps0])
  have h2 := pow_le_exp_mul (Fintype.card Y : ℝ) hK eps0 (by
    have : (0 : ℝ) ≤ eps0 := by norm_num [eps0]
    linarith) (Fintype.card X)
  rw [hμ] at h2
  have h2' : ((Fintype.card Y : ℝ) - 1 + (1 + eps0)) ^ Fintype.card X =
      ((Fintype.card Y : ℝ) + eps0) ^ Fintype.card X := by ring_nf
  rw [h2'] at h1
  have key := h1.trans h2
  have ht : (0 : ℝ) < 1 + eps0 := by norm_num [eps0]
  rw [Real.rpow_def_of_pos ht] at key
  have hle : eps0 * μ - Real.log (1 + eps0) * ((1 + eps0) * μ) ≤ -(eps0 ^ 2 * μ) / 3 := by
    have := log_bound_upper
    nlinarith
  set c := ((univ.filter (fun f : X → Y =>
        (1 + eps0) * μ < ((univ.filter (fun x => f x = I)).card : ℝ))).card : ℝ)
  have hc : c ≤ (Fintype.card Y : ℝ) ^ Fintype.card X *
      Real.exp (eps0 * μ - Real.log (1 + eps0) * ((1 + eps0) * μ)) := by
    rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
    exact key
  calc c ≤ (Fintype.card Y : ℝ) ^ Fintype.card X *
      Real.exp (eps0 * μ - Real.log (1 + eps0) * ((1 + eps0) * μ)) := hc
    _ ≤ (Fintype.card Y : ℝ) ^ Fintype.card X * Real.exp (-(eps0 ^ 2 * μ) / 3) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (pow_nonneg hK.le _)
    _ = Real.exp (-(eps0 ^ 2 * μ) / 3) * (Fintype.card Y : ℝ) ^ Fintype.card X := by ring

theorem lower_tail {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (I : Y) (μ : ℝ) (hY : 0 < Fintype.card Y)
    (hμ : (Fintype.card X : ℝ) / (Fintype.card Y : ℝ) = μ) (hμ0 : 0 < μ) :
    ((univ.filter (fun f : X → Y =>
        ((univ.filter (fun x => f x = I)).card : ℝ) < (1 - eps0) * μ)).card : ℝ) ≤
      Real.exp (-(eps0 ^ 2 * μ) / 3) * (Fintype.card Y : ℝ) ^ Fintype.card X := by
  have hK : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hY
  have hK1 : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hY
  have h1 := lower_tail_count (X := X) I (1 - eps0) ((1 - eps0) * μ) (by norm_num [eps0])
    (by norm_num [eps0])
  have h2 := pow_le_exp_mul (Fintype.card Y : ℝ) hK (-eps0) (by
    have : eps0 ≤ 1 := by norm_num [eps0]
    linarith) (Fintype.card X)
  rw [hμ] at h2
  have h2' : ((Fintype.card Y : ℝ) - 1 + (1 - eps0)) ^ Fintype.card X =
      ((Fintype.card Y : ℝ) + -eps0) ^ Fintype.card X := by ring_nf
  rw [h2'] at h1
  have key := h1.trans h2
  have ht : (0 : ℝ) < 1 - eps0 := by norm_num [eps0]
  rw [Real.rpow_def_of_pos ht] at key
  have hle : -eps0 * μ - Real.log (1 - eps0) * ((1 - eps0) * μ) ≤ -(eps0 ^ 2 * μ) / 3 := by
    have := log_bound_lower
    nlinarith
  set c := ((univ.filter (fun f : X → Y =>
        ((univ.filter (fun x => f x = I)).card : ℝ) < (1 - eps0) * μ)).card : ℝ)
  have hc : c ≤ (Fintype.card Y : ℝ) ^ Fintype.card X *
      Real.exp (-eps0 * μ - Real.log (1 - eps0) * ((1 - eps0) * μ)) := by
    rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
    exact key
  calc c ≤ (Fintype.card Y : ℝ) ^ Fintype.card X *
      Real.exp (-eps0 * μ - Real.log (1 - eps0) * ((1 - eps0) * μ)) := hc
    _ ≤ (Fintype.card Y : ℝ) ^ Fintype.card X * Real.exp (-(eps0 ^ 2 * μ) / 3) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (pow_nonneg hK.le _)
    _ = Real.exp (-(eps0 ^ 2 * μ) / 3) * (Fintype.card Y : ℝ) ^ Fintype.card X := by ring

theorem card_filter_fst {A B : Type*} [Fintype A] [Fintype B] (P : A → Prop) [DecidablePred P] :
    (univ.filter (fun θ : A × B => P θ.1)).card = (univ.filter P).card * Fintype.card B := by
  have : univ.filter (fun θ : A × B => P θ.1) = (univ.filter P) ×ˢ (univ : Finset B) := by
    ext ⟨a, b⟩; simp
  rw [this, Finset.card_product, Finset.card_univ]

theorem card_filter_snd {A B : Type*} [Fintype A] [Fintype B] (P : B → Prop) [DecidablePred P] :
    (univ.filter (fun θ : A × B => P θ.2)).card = Fintype.card A * (univ.filter P).card := by
  have : univ.filter (fun θ : A × B => P θ.2) = (univ : Finset A) ×ˢ (univ.filter P) := by
    ext ⟨a, b⟩; simp
  rw [this, Finset.card_product, Finset.card_univ]

theorem card_lpair (k : ℕ) : (Fintype.card (LPair k) : ℝ) = KK k := by
  simp [LPair, Lbl, KK, Fintype.card_prod, Fintype.card_fin]
  ring

theorem mu_eq (k : ℕ) :
    (Fintype.card (Coord (3 * k)) : ℝ) / (Fintype.card (LPair k) : ℝ) = mu k := by
  rw [card_lpair]
  simp only [Coord, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, KK, mu]
  push_cast
  have h : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  field_simp
  ring

theorem classA_eq {k : ℕ} (θ : Labeling k) (I : LPair k) :
    classA θ I = (univ.filter (fun x => θ.1 x = I)).card := by
  unfold classA
  congr 1

theorem classB_eq {k : ℕ} (θ : Labeling k) (I : LPair k) :
    classB θ I = (univ.filter (fun x => θ.2 x = I)).card := by
  unfold classB
  congr 1

theorem part1 (k : ℕ) :
    probLabeling (k := k) (fun θ => ¬ InThetaSize θ) ≤
      4 * KK k * Real.exp (-(eps0 ^ 2 * mu k) / 3) := by
  classical
  set μ := mu k with hμdef
  set n := Fintype.card (Coord (3 * k))
  set K := Fintype.card (LPair k)
  have hK : 0 < K := Fintype.card_pos
  have hμ0 : 0 < μ := by simp only [hμdef, mu]; positivity
  have hμ := mu_eq k
  -- the four failure events for a label pair `I`
  let UA : LPair k → Finset (Labeling k) := fun I =>
    univ.filter (fun θ => (1 + eps0) * μ < ((univ.filter (fun x => θ.1 x = I)).card : ℝ))
  let LA : LPair k → Finset (Labeling k) := fun I =>
    univ.filter (fun θ => ((univ.filter (fun x => θ.1 x = I)).card : ℝ) < (1 - eps0) * μ)
  let UB : LPair k → Finset (Labeling k) := fun I =>
    univ.filter (fun θ => (1 + eps0) * μ < ((univ.filter (fun x => θ.2 x = I)).card : ℝ))
  let LB : LPair k → Finset (Labeling k) := fun I =>
    univ.filter (fun θ => ((univ.filter (fun x => θ.2 x = I)).card : ℝ) < (1 - eps0) * μ)
  have hsub : univ.filter (fun θ : Labeling k => ¬ InThetaSize θ) ⊆
      univ.biUnion (fun I => UA I ∪ LA I ∪ UB I ∪ LB I) := by
    intro θ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, InThetaSize, not_forall] at hθ
    obtain ⟨I, hI⟩ := hθ
    rw [classA_eq, classB_eq] at hI
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, UA, LA, UB, LB,
      Finset.mem_filter]
    refine ⟨I, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcon
    exact hI ⟨h2, h1, h4, h3⟩
  set e := Real.exp (-(eps0 ^ 2 * μ) / 3) with he
  have hKn : (Fintype.card (Coord (3 * k) → LPair k) : ℝ) = (K : ℝ) ^ n := by
    rw [Fintype.card_fun]; push_cast; rfl
  have hpow : (0 : ℝ) ≤ (K : ℝ) ^ n := by positivity
  have hUA : ∀ I, ((UA I).card : ℝ) ≤ e * (K : ℝ) ^ n * (K : ℝ) ^ n := by
    intro I
    have h : (UA I).card = (univ.filter (fun f : Coord (3 * k) → LPair k => (1 + eps0) * μ < ((univ.filter (fun x => f x = I)).card : ℝ))).card *
        Fintype.card (Coord (3 * k) → LPair k) :=
      card_filter_fst (A := Coord (3 * k) → LPair k) (B := Coord (3 * k) → LPair k)
        (fun f : Coord (3 * k) → LPair k => (1 + eps0) * μ < ((univ.filter (fun x => f x = I)).card : ℝ))
    have hT := upper_tail (X := Coord (3 * k)) (Y := LPair k) I μ hK hμ hμ0
    rw [h]; push_cast; rw [hKn]
    exact mul_le_mul_of_nonneg_right hT hpow
  have hLA : ∀ I, ((LA I).card : ℝ) ≤ e * (K : ℝ) ^ n * (K : ℝ) ^ n := by
    intro I
    have h : (LA I).card = (univ.filter (fun f : Coord (3 * k) → LPair k => ((univ.filter (fun x => f x = I)).card : ℝ) < (1 - eps0) * μ)).card *
        Fintype.card (Coord (3 * k) → LPair k) :=
      card_filter_fst (A := Coord (3 * k) → LPair k) (B := Coord (3 * k) → LPair k)
        (fun f : Coord (3 * k) → LPair k => ((univ.filter (fun x => f x = I)).card : ℝ) < (1 - eps0) * μ)
    have hT := lower_tail (X := Coord (3 * k)) (Y := LPair k) I μ hK hμ hμ0
    rw [h]; push_cast; rw [hKn]
    exact mul_le_mul_of_nonneg_right hT hpow
  have hUB : ∀ I, ((UB I).card : ℝ) ≤ e * (K : ℝ) ^ n * (K : ℝ) ^ n := by
    intro I
    have h : (UB I).card = Fintype.card (Coord (3 * k) → LPair k) *
        (univ.filter (fun f : Coord (3 * k) → LPair k => (1 + eps0) * μ < ((univ.filter (fun x => f x = I)).card : ℝ))).card :=
      card_filter_snd (A := Coord (3 * k) → LPair k) (B := Coord (3 * k) → LPair k)
        (fun f : Coord (3 * k) → LPair k => (1 + eps0) * μ < ((univ.filter (fun x => f x = I)).card : ℝ))
    have hT := upper_tail (X := Coord (3 * k)) (Y := LPair k) I μ hK hμ hμ0
    rw [h]; push_cast; rw [hKn]
    nlinarith
  have hLB : ∀ I, ((LB I).card : ℝ) ≤ e * (K : ℝ) ^ n * (K : ℝ) ^ n := by
    intro I
    have h : (LB I).card = Fintype.card (Coord (3 * k) → LPair k) *
        (univ.filter (fun f : Coord (3 * k) → LPair k => ((univ.filter (fun x => f x = I)).card : ℝ) < (1 - eps0) * μ)).card :=
      card_filter_snd (A := Coord (3 * k) → LPair k) (B := Coord (3 * k) → LPair k)
        (fun f : Coord (3 * k) → LPair k => ((univ.filter (fun x => f x = I)).card : ℝ) < (1 - eps0) * μ)
    have hT := lower_tail (X := Coord (3 * k)) (Y := LPair k) I μ hK hμ hμ0
    rw [h]; push_cast; rw [hKn]
    nlinarith
  have hcard : ((univ.filter (fun θ : Labeling k => ¬ InThetaSize θ)).card : ℝ) ≤
      ∑ I : LPair k, (4 * e * (K : ℝ) ^ n * (K : ℝ) ^ n) := by
    have h1 : (univ.filter (fun θ : Labeling k => ¬ InThetaSize θ)).card ≤
        ∑ I : LPair k, ((UA I).card + (LA I).card + (UB I).card + (LB I).card) := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum (fun I _ => ?_)
      refine (Finset.card_union_le _ _).trans ?_
      refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) _
      exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    calc ((univ.filter (fun θ : Labeling k => ¬ InThetaSize θ)).card : ℝ)
        ≤ ((∑ I : LPair k, ((UA I).card + (LA I).card + (UB I).card + (LB I).card) : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ = ∑ I : LPair k, (((UA I).card : ℝ) + (LA I).card + (UB I).card + (LB I).card) := by
          push_cast; rfl
      _ ≤ ∑ I : LPair k, (4 * e * (K : ℝ) ^ n * (K : ℝ) ^ n) := by
          refine Finset.sum_le_sum (fun I _ => ?_)
          linarith [hUA I, hLA I, hUB I, hLB I]
  have hLab : (Fintype.card (Labeling k) : ℝ) = (K : ℝ) ^ n * (K : ℝ) ^ n := by
    rw [Fintype.card_prod]; push_cast; rw [hKn]
  unfold probLabeling
  rw [hLab, div_le_iff₀ (by positivity)]
  have hfin : (∑ I : LPair k, (4 * e * (K : ℝ) ^ n * (K : ℝ) ^ n)) =
      4 * KK k * e * ((K : ℝ) ^ n * (K : ℝ) ^ n) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← card_lpair]; ring
  rw [← hfin]
  refine le_trans (le_of_eq ?_) hcard
  congr 2
  exact Finset.filter_congr_decidable _ _ _

theorem part2 (k : ℕ) : ∀ θ : Labeling k, InThetaSize θ → ∀ x : HVtx k,
    (1 - eps0) ^ 2 * mu k ^ 2 ≤ ((blockOf θ x).card : ℝ) := by
  classical
  intro θ hθ x
  let T : Finset (HVtx k) := (univ.filter (fun yA => θ.1 yA = θ.1 x.1)) ×ˢ
    (univ.filter (fun yB => θ.2 yB = θ.2 x.2))
  have hT : T ⊆ blockOf θ x := by
    intro y hy
    simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hlab : labels θ y = labels θ x := by
      simp only [labels, hy.1, hy.2]
    unfold blockOf
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold SameBlock
    by_cases hx : FourDistinct θ x
    · left
      refine ⟨hx, ?_, ?_⟩
      · unfold FourDistinct at hx ⊢
        rw [hlab]; exact hx
      · unfold labelSet
        rw [hlab]
    · right
      refine ⟨hx, ?_⟩
      unfold FourDistinct at hx ⊢
      rw [hlab]; exact hx
  have hcardT : (T.card : ℝ) = (classA θ (θ.1 x.1) : ℝ) * (classB θ (θ.2 x.2) : ℝ) := by
    simp only [T, Finset.card_product, classA_eq, classB_eq]
    push_cast; ring
  obtain ⟨hA1, -, -, -⟩ := hθ (θ.1 x.1)
  obtain ⟨-, -, hB1, -⟩ := hθ (θ.2 x.2)
  have hpos : (0 : ℝ) ≤ (1 - eps0) * mu k := by
    unfold mu eps0; positivity
  have h1 : (1 - eps0) ^ 2 * mu k ^ 2 ≤ (T.card : ℝ) := by
    rw [hcardT]
    calc (1 - eps0) ^ 2 * mu k ^ 2 = ((1 - eps0) * mu k) * ((1 - eps0) * mu k) := by ring
      _ ≤ (classA θ (θ.1 x.1) : ℝ) * (classB θ (θ.2 x.2) : ℝ) :=
        mul_le_mul hA1 hB1 hpos (le_trans hpos hA1)
  calc (1 - eps0) ^ 2 * mu k ^ 2 ≤ (T.card : ℝ) := h1
    _ ≤ ((blockOf θ x).card : ℝ) := by exact_mod_cast Finset.card_le_card hT

end L52

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    probLabeling (k := k) (fun θ => ¬ InThetaSize θ) ≤
        4 * KK k * Real.exp (-(eps0 ^ 2 * mu k) / 3) ∧
      ∀ θ : Labeling k, InThetaSize θ → ∀ x : HVtx k,
        (1 - eps0) ^ 2 * mu k ^ 2 ≤ ((blockOf θ x).card : ℝ) :=
  ⟨L52.part1 k, L52.part2 k⟩
