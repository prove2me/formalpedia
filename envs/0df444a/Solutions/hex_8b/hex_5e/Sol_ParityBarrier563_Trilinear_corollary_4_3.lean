-- Prove2me | solution 1 for ParityBarrier563.Trilinear.corollary_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:49:43.743049+00:00
-- url     : https://prove2.me/submissions/d797e9db-6556-41d7-97c2-ad0e05c8073c

import Mathlib
import Definitions.hex_2d.hex_73.Def_ParityBarrier563_Trilinear_Correlation

set_option autoImplicit false

open MeasureTheory

namespace ParityBarrier563.Trilinear.C43Aux

open ParityBarrier563.Trilinear

theorem avg_sum {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (f : Fin m → RealFn V) :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

theorem isCNF_true {V : Type} [Fintype V] [DecidableEq V] (b : ℕ) :
    IsCNF b (fun _ : V → Bool => true) := by
  refine ⟨∅, by simp, by simp, ?_⟩
  intro x; simp

noncomputable def toSet {V : Type} [Fintype V] [DecidableEq V] {N : ℕ}
    (f : Fin N → Option (V → Bool)) : Finset (V → Bool) :=
  Finset.univ.filter (fun x => ∃ i, f i = some x)

theorem card_small {V : Type} [Fintype V] [DecidableEq V] (N : ℕ) :
    ((Finset.univ : Finset (Finset (V → Bool))).filter (fun S => S.card ≤ N)).card ≤
      (2 ^ Fintype.card V + 1) ^ N := by
  classical
  have hsub : (Finset.univ : Finset (Finset (V → Bool))).filter (fun S => S.card ≤ N) ⊆
      (Finset.univ : Finset (Fin N → Option (V → Bool))).image toSet := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun i => if h : i.val < S.card then some (S.equivFin.symm ⟨i.val, h⟩).val else none, ?_⟩
    ext x
    simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : i.val < S.card
      · simp only [h, dite_true, Option.some.injEq] at hi
        rw [← hi]; exact (S.equivFin.symm _).2
      · simp [h] at hi
    · intro hx
      let j := S.equivFin ⟨x, hx⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.2 hS⟩, ?_⟩
      have h : j.val < S.card := j.2
      simp only [h, dite_true, Option.some.injEq]
      have : (⟨j.val, h⟩ : Fin S.card) = j := rfl
      rw [this]; simp [j]
  calc _ ≤ ((Finset.univ : Finset (Fin N → Option (V → Bool))).image toSet).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin N → Option (V → Bool))).card := Finset.card_image_le
    _ = (2 ^ Fintype.card V + 1) ^ N := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]

theorem card_small_real {V : Type} [Fintype V] [DecidableEq V] (L : ℝ) (hL : 0 ≤ L) :
    (((Finset.univ : Finset (Finset (V → Bool))).filter
        (fun S => (S.card : ℝ) ≤ L)).card : ℝ) ≤
      (2 : ℝ) ^ (((Fintype.card V : ℝ) + 1) * L) := by
  classical
  set N := ⌊L⌋₊
  have heq : (Finset.univ : Finset (Finset (V → Bool))).filter (fun S => (S.card : ℝ) ≤ L) =
      (Finset.univ : Finset (Finset (V → Bool))).filter (fun S => S.card ≤ N) := by
    apply Finset.filter_congr
    intro S _
    exact (Nat.le_floor_iff hL).symm
  rw [heq]
  have h1 := card_small (V := V) N
  have h2 : ((2 ^ Fintype.card V + 1) ^ N : ℕ) ≤ (2 ^ (Fintype.card V + 1)) ^ N := by
    apply Nat.pow_le_pow_left
    rw [pow_succ]; have := Nat.one_le_two_pow (n := Fintype.card V); omega
  have h3 : ((((2 ^ (Fintype.card V + 1)) ^ N : ℕ)) : ℝ) =
      (2 : ℝ) ^ (((Fintype.card V : ℝ) + 1) * (N : ℝ)) := by
    rw [Real.rpow_mul (by norm_num)]
    have : ((Fintype.card V : ℝ) + 1) = ((Fintype.card V + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast, Real.rpow_natCast]
    push_cast; ring
  have h4 : (2 : ℝ) ^ (((Fintype.card V : ℝ) + 1) * (N : ℝ)) ≤
      (2 : ℝ) ^ (((Fintype.card V : ℝ) + 1) * L) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left (Nat.floor_le hL) (by positivity)
  calc _ ≤ ((((2 ^ (Fintype.card V + 1)) ^ N : ℕ)) : ℝ) := by
        exact_mod_cast le_trans h1 h2
    _ ≤ _ := by rw [h3]; exact h4

end ParityBarrier563.Trilinear.C43Aux

open ParityBarrier563.Trilinear ParityBarrier563.Trilinear.C43Aux

theorem solution (V : Type) [Fintype V] [DecidableEq V] (b : ℕ) (κ L : ℝ)
    (hb : 1 ≤ b) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hL : 1 ≤ L)
    (hdec : HasClosureDecomp b V ((2 : ℝ) ^ (κ * Fintype.card V)) L)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ψ : Ω → RealFn V) (hψm : ∀ x, Measurable fun ω => ψ ω x)
    (hψ : ∀ ω x, ψ ω x ∈ Set.Icc (-1 : ℝ) 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hJ : ∀ J : BoolFn V, μ.real {ω | ε < |avg (fun x => ψ ω x * ind J x)|} ≤ δ) :
    μ.real {ω | ¬ corr b (ψ ω) ≤ (2 : ℝ) ^ (κ * Fintype.card V) * ε} ≤
      (2 : ℝ) ^ (((Fintype.card V : ℝ) + 1) * L) * δ := by
  classical
  set 𝒮 := (Finset.univ : Finset (Finset (V → Bool))).filter (fun S => (S.card : ℝ) ≤ L)
  have hsub : {ω | ¬ corr b (ψ ω) ≤ (2 : ℝ) ^ (κ * Fintype.card V) * ε} ⊆
      ⋃ S ∈ 𝒮, {ω | ε < |avg (fun x => ψ ω x * ind (closure b S) x)|} := by
    intro ω hω
    by_contra hnot
    apply hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    unfold corr
    apply csSup_le
    · exact ⟨_, Set.mem_image_of_mem _ (show (fun _ : V → Bool => true) ∈ {J | IsCNF b J} from
        isCNF_true b)⟩
    · rintro r ⟨J, hJc, rfl⟩
      obtain ⟨m, S, hm, hS, hsum⟩ := hdec J hJc
      have hrw : (fun x => ψ ω x * ind J x) =
          (fun x => ∑ i, ψ ω x * ind (closure b (S i)) x) := by
        funext x; rw [hsum x, Finset.mul_sum]
      show |avg (fun x => ψ ω x * ind J x)| ≤ _
      rw [hrw, avg_sum]
      calc |∑ i, avg (fun x => ψ ω x * ind (closure b (S i)) x)|
          ≤ ∑ i, |avg (fun x => ψ ω x * ind (closure b (S i)) x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, ε := by
            apply Finset.sum_le_sum
            intro i _
            apply hnot (S i)
            simp only [𝒮, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hS i
        _ = m * ε := by simp
        _ ≤ (2 : ℝ) ^ (κ * Fintype.card V) * ε := mul_le_mul_of_nonneg_right hm hε.le
  calc μ.real {ω | ¬ corr b (ψ ω) ≤ (2 : ℝ) ^ (κ * Fintype.card V) * ε}
      ≤ μ.real (⋃ S ∈ 𝒮, {ω | ε < |avg (fun x => ψ ω x * ind (closure b S) x)|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ 𝒮, μ.real {ω | ε < |avg (fun x => ψ ω x * ind (closure b S) x)|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ 𝒮, δ := Finset.sum_le_sum (fun S _ => hJ _)
    _ = (𝒮.card : ℝ) * δ := by simp
    _ ≤ (2 : ℝ) ^ (((Fintype.card V : ℝ) + 1) * L) * δ :=
        mul_le_mul_of_nonneg_right (card_small_real L (by linarith)) hδ.le
