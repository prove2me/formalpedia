-- Prove2me | solution 1 for PGLandscape.Regularized.barrier_greedy_near_optimal
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T19:24:33.066437+00:00
-- url     : https://prove2.me/submissions/f1ea5645-b274-4d14-92ed-be7eebc402ac

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_de.hex_fc.Def_FoundationsML_ReinforcementLearning_PolicyValue
import Definitions.hex_83.hex_b8.Def_FoundationsML_ReinforcementLearning_QFunction
import Definitions.hex_18.hex_69.Def_PGLandscape_Regularized_Model
set_option autoImplicit false
open FoundationsML.ReinforcementLearning
open scoped ENNReal
namespace PGLandscape.Regularized

lemma occ_prop {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (π : S → I → ℝ) (hπ : IsPolicy π) (hP : IsTransitionKernel P)
    (s0 : S) (t : ℕ) :
    (∀ s, 0 ≤ OccupationDist π P s0 t s) ∧ ∑ s, OccupationDist π P s0 t s = 1 := by
  have hIT : ∀ s s', 0 ≤ InducedTransition π P s s' := fun s s' =>
    Finset.sum_nonneg (fun a _ => mul_nonneg ((hπ s).1 a) ((hP s a).1 s'))
  have hITs : ∀ s, ∑ s', InducedTransition π P s s' = 1 := by
    intro s
    unfold InducedTransition
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (hP s _).2, mul_one]
    exact (hπ s).2
  induction t with
  | zero =>
    refine ⟨fun s => by simp only [OccupationDist]; split_ifs <;> norm_num, ?_⟩
    simp [OccupationDist]
  | succ t ih =>
    refine ⟨fun s' => ?_, ?_⟩
    · simp only [OccupationDist]
      exact Finset.sum_nonneg (fun s _ => mul_nonneg (ih.1 s) (hIT s s'))
    · simp only [OccupationDist]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hITs, mul_one]
      exact ih.2

lemma occ_le_one {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (π : S → I → ℝ) (hπ : IsPolicy π) (hP : IsTransitionKernel P)
    (s0 : S) (t : ℕ) (s : S) : OccupationDist π P s0 t s ≤ 1 := by
  have h := occ_prop P π hπ hP s0 t
  rw [← h.2]
  exact Finset.single_le_sum (f := fun s => OccupationDist π P s0 t s) (fun s _ => h.1 s)
    (Finset.mem_univ s)

lemma occ_summable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (π : S → I → ℝ) (hπ : IsPolicy π)
    (hP : IsTransitionKernel P) (s0 s : S) :
    Summable (fun t : ℕ => γ ^ t * OccupationDist π P s0 t s) := by
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hγ0.le t)
    ((occ_prop P π hπ hP s0 t).1 s)) (fun t => ?_) (summable_geometric_of_lt_one hγ0.le hγ1)
  calc γ ^ t * OccupationDist π P s0 t s ≤ γ ^ t * 1 :=
        mul_le_mul_of_nonneg_left (occ_le_one P π hπ hP s0 t s) (pow_nonneg hγ0.le t)
    _ = γ ^ t := mul_one _



lemma occ_step {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (π : S → I → ℝ) (s s' : S) (t : ℕ) :
    OccupationDist π P s (t + 1) s' =
      ∑ u, InducedTransition π P s u * OccupationDist π P u t s' := by
  induction t generalizing s' with
  | zero =>
    simp only [OccupationDist]
    simp [mul_ite, Finset.sum_ite_eq', mul_comm]
  | succ t ih =>
    rw [OccupationDist]
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [OccupationDist]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring

lemma bellman {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (π : S → I → ℝ) (hπ : IsPolicy π) (hP : IsTransitionKernel P) (s : S) :
    PolicyValue π P gs γ s = ∑ i, π s i * QFunction π P gs γ s i := by
  set R := InducedReward π gs with hR
  have hsum : ∀ u, Summable (fun t : ℕ => γ ^ t * ∑ s', OccupationDist π P u t s' * R s') := by
    intro u
    simp_rw [Finset.mul_sum]
    refine summable_sum (fun s' _ => ?_)
    have := (occ_summable P γ hγ0 hγ1 π hπ hP u s').mul_right (R s')
    refine this.congr (fun t => by ring)
  have h1 : PolicyValue π P gs γ s = R s + γ * ∑ u, InducedTransition π P s u * PolicyValue π P gs γ u := by
    unfold PolicyValue
    rw [(hsum s).tsum_eq_zero_add]
    have h0 : (γ ^ 0 * ∑ s', OccupationDist π P s 0 s' * R s') = R s := by
      simp [OccupationDist]
    rw [h0]
    congr 1
    simp_rw [occ_step]
    rw [Finset.mul_sum]
    have : ∀ t : ℕ, γ ^ (t + 1) * ∑ s', (∑ u, InducedTransition π P s u * OccupationDist π P u t s') * R s'
        = γ * ∑ u, InducedTransition π P s u * (γ ^ t * ∑ s', OccupationDist π P u t s' * R s') := by
      intro t
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun s' _ => ?_))
      ring
    simp_rw [this]
    rw [tsum_mul_left]
    congr 1
    rw [Summable.tsum_finsetSum (fun u _ => (hsum u).mul_left _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [tsum_mul_left, hR]
  rw [h1]
  unfold QFunction InducedTransition
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

lemma value_nonneg {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (hγ0 : 0 < γ)
    (π : S → I → ℝ) (hπ : IsPolicy π) (hP : IsTransitionKernel P) (hg : ∀ s i, 0 ≤ gs s i)
    (s : S) : 0 ≤ PolicyValue π P gs γ s := by
  unfold PolicyValue
  refine tsum_nonneg (fun t => mul_nonneg (pow_nonneg hγ0.le t) (Finset.sum_nonneg (fun s' _ => ?_)))
  exact mul_nonneg ((occ_prop P π hπ hP s t).1 s')
    (Finset.sum_nonneg (fun i _ => mul_nonneg ((hπ s').1 i) (hg s' i)))

lemma Q_nonneg {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (hγ0 : 0 < γ)
    (π : S → I → ℝ) (hπ : IsPolicy π) (hP : IsTransitionKernel P) (hg : ∀ s i, 0 ≤ gs s i)
    (s : S) (i : I) : 0 ≤ QFunction π P gs γ s i := by
  unfold QFunction
  exact add_nonneg (hg s i) (mul_nonneg hγ0.le (Finset.sum_nonneg (fun s' _ =>
    mul_nonneg ((hP s i).1 s') (value_nonneg P gs γ hγ0 π hπ hP hg s'))))


lemma kl_nonneg {I : Type*} [Fintype I] (x : I → ℝ) (hx : ∀ i, 0 < x i) (h1 : ∑ i, x i = 1) :
    0 ≤ ∑ i, (1 / (Fintype.card I : ℝ)) * Real.log ((1 / (Fintype.card I : ℝ)) / x i) := by
  have hne : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  have hk : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have key : ∀ i, (1 / (Fintype.card I : ℝ)) * (1 - (Fintype.card I : ℝ) * x i) ≤
      (1 / (Fintype.card I : ℝ)) * Real.log ((1 / (Fintype.card I : ℝ)) / x i) := by
    intro i
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hy : 0 < (1 / (Fintype.card I : ℝ)) / x i := by have := hx i; positivity
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
    rw [Real.log_inv] at this
    have e : ((1 / (Fintype.card I : ℝ)) / x i)⁻¹ = (Fintype.card I : ℝ) * x i := by
      field_simp
    rw [e] at this
    linarith
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => key i))
  have : ∑ i : I, (1 / (Fintype.card I : ℝ)) * (1 - (Fintype.card I : ℝ) * x i) = 0 := by
    have e : ∀ i, (1 / (Fintype.card I : ℝ)) * (1 - (Fintype.card I : ℝ) * x i)
        = 1 / (Fintype.card I : ℝ) - x i := by intro i; field_simp
    simp_rw [e, Finset.sum_sub_distrib, h1]
    simp
  linarith

lemma partA {I : Type*} [Fintype I] (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (lam : ℝ) (hlam : 0 < lam)
    (p : I → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hmin : ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
      ENNReal.ofReal (∑ i, q i * p i) + ENNReal.ofReal lam * klUniform p ≤
        ENNReal.ofReal (∑ i, q i * a i) + ENNReal.ofReal lam * klUniform a) :
    ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → ∑ i, a i = 1 → ∑ i, q i * p i ≤ ∑ i, q i * a i + lam := by
  intro a ha0 ha1
  have hne : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have hk : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  -- positivity of p
  have hpos : ∀ i, 0 < p i := by
    by_contra hcon
    push_neg at hcon
    have hkl : klUniform p = ⊤ := by
      unfold klUniform
      rw [if_neg]
      push_neg
      exact hcon
    have hu := hmin (fun _ => 1 / (Fintype.card I : ℝ)) (fun i => by positivity) (by simp)
    rw [hkl] at hu
    have hu' : klUniform (fun _ : I => 1 / (Fintype.card I : ℝ)) ≠ ⊤ := by
      unfold klUniform
      rw [if_pos (fun i => by positivity)]
      exact ENNReal.ofReal_ne_top
    have hL : ENNReal.ofReal (∑ i, q i * p i) + ENNReal.ofReal lam * ⊤ = ⊤ := by simp [hlam]
    rw [hL, top_le_iff] at hu
    exact (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu'⟩) hu
  set A := ∑ i, q i * p i with hA
  set Ba := ∑ i, q i * a i with hBa
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (hp0 i))
  have hBa0 : 0 ≤ Ba := Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (ha0 i))
  have key : ∀ t : ℝ, 0 < t → t < 1 → (A - Ba) * (1 - t) ≤ lam := by
    intro t ht0 ht1
    set b : I → ℝ := fun i => (1 - t) * p i + t * a i with hb
    have hb0 : ∀ i, (1 - t) * p i ≤ b i := fun i => by
      simp only [hb]; nlinarith [ha0 i, mul_nonneg ht0.le (ha0 i)]
    have hbpos : ∀ i, 0 < b i := fun i =>
      lt_of_lt_of_le (mul_pos (by linarith) (hpos i)) (hb0 i)
    have hb1 : ∑ i, b i = 1 := by
      simp only [hb, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, ha1]; ring
    have hBq : ∑ i, q i * b i = (1 - t) * A + t * Ba := by
      simp only [hb, hA, hBa, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have h := hmin b (fun i => (hbpos i).le) hb1
    have hKp := kl_nonneg p hpos hp1
    have hKb := kl_nonneg b hbpos hb1
    have eKp : klUniform p = ENNReal.ofReal (∑ i, (1 / (Fintype.card I : ℝ)) *
        Real.log ((1 / (Fintype.card I : ℝ)) / p i)) := by
      unfold klUniform; rw [if_pos hpos]
    have eKb : klUniform b = ENNReal.ofReal (∑ i, (1 / (Fintype.card I : ℝ)) *
        Real.log ((1 / (Fintype.card I : ℝ)) / b i)) := by
      unfold klUniform; rw [if_pos hbpos]
    rw [eKp, eKb, ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul hlam.le,
      ← ENNReal.ofReal_add hA0 (mul_nonneg hlam.le hKp),
      ← ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (hbpos i).le))
        (mul_nonneg hlam.le hKb),
      ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg
        (fun i _ => mul_nonneg (hq i) (hbpos i).le)) (mul_nonneg hlam.le hKb))] at h
    -- bound on K difference
    have hd : ∑ i, (1 / (Fintype.card I : ℝ)) * Real.log ((1 / (Fintype.card I : ℝ)) / b i)
        - ∑ i, (1 / (Fintype.card I : ℝ)) * Real.log ((1 / (Fintype.card I : ℝ)) / p i)
        ≤ t / (1 - t) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i, (1 / (Fintype.card I : ℝ)) * Real.log ((1 / (Fintype.card I : ℝ)) / b i)
          - (1 / (Fintype.card I : ℝ)) * Real.log ((1 / (Fintype.card I : ℝ)) / p i)
          ≤ (1 / (Fintype.card I : ℝ)) * (t / (1 - t)) := by
        intro i
        rw [← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hbi := hbpos i
        have hpi := hpos i
        rw [← Real.log_div (by positivity) (by positivity)]
        have e : ((1 / (Fintype.card I : ℝ)) / b i) / ((1 / (Fintype.card I : ℝ)) / p i)
            = p i / b i := by field_simp
        rw [e]
        have := Real.log_le_sub_one_of_pos (div_pos hpi hbi)
        have h2 : p i / b i ≤ 1 / (1 - t) := by
          rw [div_le_div_iff₀ hbi (by linarith)]
          nlinarith [hb0 i]
        have h1t : (1 - t) ≠ 0 := by linarith
        have h3 : 1 / (1 - t) - 1 = t / (1 - t) := by field_simp; ring
        linarith
      calc _ ≤ ∑ i : I, (1 / (Fintype.card I : ℝ)) * (t / (1 - t)) :=
            Finset.sum_le_sum (fun i _ => hterm i)
        _ = t / (1 - t) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
    have h' : A ≤ (1 - t) * A + t * Ba + lam * (t / (1 - t)) := by
      rw [hBq] at h
      nlinarith [h, hd, hlam]
    have h'' : t * (A - Ba) ≤ lam * (t / (1 - t)) := by linarith
    have h''' : (A - Ba) ≤ lam / (1 - t) := by
      have : (A - Ba) ≤ lam * (t / (1 - t)) / t := by
        rw [le_div_iff₀ ht0]; linarith
      calc A - Ba ≤ _ := this
        _ = lam / (1 - t) := by field_simp
    rw [le_div_iff₀ (by linarith)] at h'''
    exact h'''
  by_contra hcon
  push_neg at hcon
  set c := A - Ba with hc
  have hcl : lam < c := by linarith
  have hcpos : 0 < c := by linarith
  have := key ((c - lam) / (2 * c)) (by positivity) (by
    rw [div_lt_one (by positivity)]; linarith)
  have e : c * (1 - (c - lam) / (2 * c)) = (c + lam) / 2 := by field_simp; ring
  rw [e] at this
  linarith


theorem bg {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (ρ : S → ℝ) (lam : ℝ)
    (hM : IsRegMDP P gs γ ρ) (hlam : 0 < lam)
    (π₀ : S → I → ℝ) (hπ₀ : IsCostOptimal P gs γ π₀)
    (πlam' : S → I → ℝ) (hgreedy : IsBarrierGreedy P gs γ lam π₀ πlam') (s : S) :
    ∑ i, QFunction π₀ P gs γ s i * πlam' s i ≤ PolicyValue π₀ P gs γ s + lam := by
  obtain ⟨hP, hg, hγ0, hγ1, hρ, hρ1⟩ := hM
  have hA := partA (fun i => QFunction π₀ P gs γ s i)
    (fun i => Q_nonneg P gs γ hγ0 π₀ hπ₀.1 hP hg s i) lam hlam (πlam' s) (hgreedy.1 s).1
    (hgreedy.1 s).2 (hgreedy.2 s)
  have h2 := hA (π₀ s) (hπ₀.1 s).1 (hπ₀.1 s).2
  have hb := bellman P gs γ hγ0 hγ1 π₀ hπ₀.1 hP s
  have e : ∑ i, QFunction π₀ P gs γ s i * π₀ s i = PolicyValue π₀ P gs γ s := by
    rw [hb]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  linarith

theorem main {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (ρ : S → ℝ) (lam : ℝ)
    (hM : IsRegMDP P gs γ ρ) (hlam : 0 < lam)
    (π₀ : S → I → ℝ) (hπ₀ : IsCostOptimal P gs γ π₀)
    (πlam' : S → I → ℝ) (hgreedy : IsBarrierGreedy P gs γ lam π₀ πlam') :
    ∀ π : S → I → ℝ, IsPolicy π → loss0 P gs γ ρ πlam' ≤ loss0 P gs γ ρ π + lam := by
  intro π hπ
  have hM' := hM
  obtain ⟨hP, hg, hγ0, hγ1, hρ, hρ1⟩ := hM'
  have hbg := bg P gs γ ρ lam hM hlam π₀ hπ₀ πlam' hgreedy
  have hpol := hgreedy.1
  -- D(s) = V_π'(s) - V_π₀(s) ≤ γ * (sum_i π' s i sum_s' P D) + lam
  set D : S → ℝ := fun s => PolicyValue πlam' P gs γ s - PolicyValue π₀ P gs γ s with hD
  have hrec : ∀ s, D s ≤ γ * ∑ i, πlam' s i * ∑ s', P s i s' * D s' + lam := by
    intro s
    have h1 := bellman P gs γ hγ0 hγ1 πlam' hpol hP s
    have h2 := hbg s
    have e : D s = PolicyValue πlam' P gs γ s - PolicyValue π₀ P gs γ s := rfl
    have e2 : (∑ i, πlam' s i * QFunction πlam' P gs γ s i) -
        ∑ i, QFunction π₀ P gs γ s i * πlam' s i =
        γ * ∑ i, πlam' s i * ∑ s', P s i s' * D s' := by
      unfold QFunction
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hD, mul_sub, Finset.sum_sub_distrib]
      ring
    linarith
  -- max
  by_cases hS : Nonempty S
  swap
  · have : IsEmpty S := not_nonempty_iff.mp hS
    simp [loss0]; exact hlam.le
  obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
  have hM0 : D s0 ≤ lam / (1 - γ) := by
    have h := hrec s0
    have hb : ∑ i, πlam' s0 i * ∑ s', P s0 i s' * D s' ≤ D s0 := by
      calc ∑ i, πlam' s0 i * ∑ s', P s0 i s' * D s' ≤ ∑ i, πlam' s0 i * D s0 := by
            refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ ((hpol s0).1 i))
            calc ∑ s', P s0 i s' * D s' ≤ ∑ s', P s0 i s' * D s0 :=
                  Finset.sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left
                    (hs0 s' (Finset.mem_univ _)) ((hP s0 i).1 s'))
              _ = D s0 := by rw [← Finset.sum_mul, (hP s0 i).2, one_mul]
        _ = D s0 := by rw [← Finset.sum_mul, (hpol s0).2, one_mul]
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hb hγ0.le]
  have hbound : ∀ s, PolicyValue πlam' P gs γ s ≤ PolicyValue π P gs γ s + lam / (1 - γ) := by
    intro s
    have h1 : D s ≤ lam / (1 - γ) := (hs0 s (Finset.mem_univ _)).trans hM0
    have h2 := hπ₀.2 π hπ s
    simp only [hD] at h1
    linarith
  unfold loss0
  have h1γ : 0 < 1 - γ := by linarith
  have : ∑ s, ρ s * PolicyValue πlam' P gs γ s ≤
      ∑ s, ρ s * (PolicyValue π P gs γ s + lam / (1 - γ)) :=
    Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hbound s) (hρ s))
  have e : ∑ s, ρ s * (PolicyValue π P gs γ s + lam / (1 - γ)) =
      ∑ s, ρ s * PolicyValue π P gs γ s + lam / (1 - γ) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hρ1, one_mul]
  rw [e] at this
  have := mul_le_mul_of_nonneg_left this h1γ.le
  have e3 : (1 - γ) * (∑ s, ρ s * PolicyValue π P gs γ s + lam / (1 - γ)) =
      (1 - γ) * ∑ s, ρ s * PolicyValue π P gs γ s + lam := by
    field_simp
  linarith

end PGLandscape.Regularized

theorem solution {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I]
    (P : S → I → S → ℝ) (gs : S → I → ℝ) (γ : ℝ) (ρ : S → ℝ) (lam : ℝ)
    (hM : PGLandscape.Regularized.IsRegMDP P gs γ ρ) (hlam : 0 < lam)
    (π₀ : S → I → ℝ) (hπ₀ : PGLandscape.Regularized.IsCostOptimal P gs γ π₀)
    (πlam' : S → I → ℝ) (hgreedy : PGLandscape.Regularized.IsBarrierGreedy P gs γ lam π₀ πlam') :
    ∀ π : S → I → ℝ, IsPolicy π →
      PGLandscape.Regularized.loss0 P gs γ ρ πlam' ≤ PGLandscape.Regularized.loss0 P gs γ ρ π + lam :=
  PGLandscape.Regularized.main P gs γ ρ lam hM hlam π₀ hπ₀ πlam' hgreedy
