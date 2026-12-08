-- Prove2me | solution 1 for MetricMinTest.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T13:34:36.602774+00:00
-- url     : https://prove2.me/submissions/bf8ebeb2-ddec-4e1c-9d60-cb45803c1d9e

import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_89.hex_fc.Def_MetricMinTest_Tester_IsValid
import Definitions.hex_c5.hex_42.Def_MetricMinTest_signedBernoulli
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Definitions.hex_04.hex_d8.Def_MetricMinTest_Ddelta
import Definitions.hex_04.hex_d1.Def_MetricMinTest_dm
import Definitions.hex_2f.hex_77.Def_MetricMinTest_IsUltrametric
import Definitions.hex_7f.hex_a5.Def_MetricMinTest_ball
import Definitions.hex_e5.hex_1a.Def_MetricMinTest_corrK
import Definitions.hex_82.hex_83.Def_MetricMinTest_corrPsi
import Definitions.hex_a5.hex_6e.Def_MetricMinTest_IsGapProfile
import Definitions.hex_74.hex_12.Def_MetricMinTest_kappa
import Definitions.hex_91.hex_5b.Def_MetricMinTest_Cna
import Definitions.hex_ed.hex_7e.Def_MetricMinTest_Bna
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
set_option autoImplicit false

section

open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem lev_le_iff_agree {m b : ℕ} (x y : Fin m → Fin b) (t : ℕ) :
    lev x y ≤ t ↔ ∀ i : Fin m, t ≤ (i:ℕ) → x i = y i := by
  constructor
  · intro H i hi
    by_contra e
    unfold lev at H
    have B : (i:ℕ)+1 ≤ (Finset.univ.filter (fun j => x j ≠ y j)).sup (fun j => (j:ℕ)+1) :=
      Finset.le_sup (f := fun j : Fin m => (j:ℕ)+1) (by simp [e])
    omega
  · intro H
    unfold lev
    apply Finset.sup_le
    intro i hi
    have e := (Finset.mem_filter.mp hi).2
    exact Nat.succ_le_iff.mpr (lt_of_not_ge (fun h => e (H i h)))

theorem lev_symm_exact {m b : ℕ} (x y : Fin m → Fin b) : lev x y = lev y x := by
  unfold lev
  congr 1
  ext i
  simp [ne_comm]

theorem lev_self_exact {m b : ℕ} (x : Fin m → Fin b) : lev x x = 0 := by
  simp [lev]

theorem lev_eq_zero_iff {m b : ℕ} {x y : Fin m → Fin b} : lev x y = 0 ↔ x = y := by
  constructor
  · intro H
    funext i
    exact (lev_le_iff_agree x y 0).1 H.le i (Nat.zero_le _)
  · rintro rfl
    exact lev_self_exact _

theorem lev_triangle_exact {m b : ℕ} (x y z : Fin m → Fin b) :
    lev x z ≤ max (lev x y) (lev y z) := by
  apply (lev_le_iff_agree _ _ _).2
  intro i hi
  exact ((lev_le_iff_agree x y _).1 le_rfl i ((le_max_left _ _).trans hi)).trans
    ((lev_le_iff_agree y z _).1 le_rfl i ((le_max_right _ _).trans hi))

theorem lev_le_depth {m b : ℕ} (x y : Fin m → Fin b) : lev x y ≤ m :=
  (lev_le_iff_agree _ _ _).2 fun i hi => (not_le_of_gt i.isLt hi).elim

noncomputable def criticalDistance (γ : ℝ) (t : ℕ) : ℝ :=
  γ - geomProfile 4 (1/2) γ t

theorem criticalDistance_strictMono {γ : ℝ} (hγ : 0 < γ) : StrictMono (criticalDistance γ) := by
  intro s t H
  have E : (s:ℝ) < t := by exact_mod_cast H
  have H' : -((1/2:ℝ)*(t:ℝ)) < -((1/2:ℝ)*(s:ℝ)) := by linarith
  have B := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1 < (4:ℝ)) H'
  have A := mul_lt_mul_of_pos_left B hγ
  change γ - γ * (4:ℝ) ^ (-((1/2:ℝ)*(s:ℝ))) <
      γ - γ * (4:ℝ) ^ (-((1/2:ℝ)*(t:ℝ)))
  linarith

theorem criticalDistance_zero (γ : ℝ) : criticalDistance γ 0 = 0 := by
  norm_num [criticalDistance,geomProfile,Real.rpow_zero]

theorem dm_criticalDistance (m : ℕ) (γ : ℝ) (x y : Fin m → Fin 4) :
    dm m γ x y = criticalDistance γ (lev x y) := by
  simp [dm,geomMetric,gapMetric,criticalDistance,geomProfile]

theorem dm_ultrametric {m : ℕ} {γ : ℝ} (hγ : 0 < γ) : IsUltrametric (dm m γ) := by
  have mono := (criticalDistance_strictMono hγ).monotone
  have hnon (x y : Fin m → Fin 4) : 0 ≤ dm m γ x y := by
    rw [dm_criticalDistance,←criticalDistance_zero γ]
    exact mono (Nat.zero_le _)
  have hs (x y z : Fin m → Fin 4) : dm m γ x z ≤ max (dm m γ x y) (dm m γ y z) := by
    simp only [dm_criticalDistance]
    exact (mono (lev_triangle_exact x y z)).trans_eq mono.map_max
  refine ⟨⟨?_,?_,?_⟩,?_,hs⟩
  · intro i; simp [dm_criticalDistance,lev_self_exact,criticalDistance_zero]
  · intro i j; simp only [dm_criticalDistance]; rw [lev_symm_exact i j]
  · intro i j k
    exact (hs i j k).trans (max_le
      (le_add_of_nonneg_right (hnon j k)) (le_add_of_nonneg_left (hnon i j)))
  · intro i j h
    rw [dm_criticalDistance,←criticalDistance_zero γ] at h
    exact lev_eq_zero_iff.1 ((criticalDistance_strictMono hγ).injective h)

theorem balls_laminar_of_ultrametric {ι : Type} [Fintype ι] {d : ι → ι → ℝ}
    (hu : IsUltrametric d) (j j' : ι) (ρ ρ' : ℝ) :
    Disjoint (ball d j ρ) (ball d j' ρ') ∨
    ball d j ρ ⊆ ball d j' ρ' ∨ ball d j' ρ' ⊆ ball d j ρ := by
  classical
  by_cases Hd : Disjoint (ball d j ρ) (ball d j' ρ')
  · exact Or.inl Hd
  · right
    have C : ∃ x, x ∈ ball d j ρ ∧ x ∈ ball d j' ρ' := by
      by_contra H
      push_neg at H
      exact Hd (Finset.disjoint_left.2 H)
    obtain ⟨x,hx,hx'⟩ := C
    have mem (i j : ι) (r : ℝ) : i ∈ ball d j r ↔ d i j ≤ r := by simp [ball]
    have D := (mem x j ρ).1 hx
    have D' := (mem x j' ρ').1 hx'
    rcases le_total ρ ρ' with R | R
    · left
      intro y hy
      apply (mem y j' ρ').2
      have A : d j j' ≤ ρ' := (hu.2.2 j x j').trans (max_le
        ((hu.1.2.1 j x).trans_le (D.trans R)) D')
      exact (hu.2.2 y j j').trans (max_le (((mem y j ρ).1 hy).trans R) A)
    · right
      intro y hy
      apply (mem y j ρ).2
      have A : d j' j ≤ ρ := (hu.2.2 j' x j).trans (max_le
        ((hu.1.2.1 j' x).trans_le (D'.trans R)) D)
      exact (hu.2.2 y j' j).trans (max_le (((mem y j' ρ').1 hy).trans R) A)

/-- A finite ball in the hierarchy is exactly a suffix-agreement class. -/
theorem mem_dm_level_ball {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (x y : Fin m → Fin 4) (t : ℕ) :
    y ∈ ball (dm m γ) x (criticalDistance γ t) ↔ lev y x ≤ t := by
  rw [show y ∈ ball (dm m γ) x (criticalDistance γ t) ↔
    dm m γ y x ≤ criticalDistance γ t by simp [ball], dm_criticalDistance]
  exact (criticalDistance_strictMono hγ).le_iff_le

end MetricMinTest
end

section

open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

/-- Count the words agreeing with a fixed suffix by freely choosing the prefix. -/
noncomputable def levelBall {m b : ℕ} (x : Fin m → Fin b) (t : ℕ) : Finset (Fin m → Fin b) :=
  Finset.univ.filter (fun y => lev y x ≤ t)

theorem mem_levelBall {m b : ℕ} (x y : Fin m → Fin b) (t : ℕ) :
    y ∈ levelBall x t ↔ lev y x ≤ t := by simp [levelBall]

theorem card_levelBall {m b : ℕ} (x : Fin m → Fin b) {t : ℕ} (ht : t ≤ m) :
    (levelBall x t).card = b^t := by
  classical
  let e : ↥(levelBall x t) ≃ (Fin t → Fin b) :=
    { toFun := fun y i => y.val (Fin.castLE ht i)
      invFun := fun z => ⟨fun i => if h : (i:ℕ) < t then z ⟨i.val,h⟩ else x i,
        (mem_levelBall _ _ _).2 ((lev_le_iff_agree _ _ _).2 (by
          intro i hi
          exact dif_neg (not_lt_of_ge hi)))⟩
      left_inv := by
        intro y
        apply Subtype.ext
        funext i
        change (if h : (i:ℕ) < t then y.val (Fin.castLE ht ⟨i.val,h⟩) else x i) = y.val i
        split
        · rfl
        · exact ((lev_le_iff_agree y.val x t).1 ((mem_levelBall _ _ _).1 y.property)
            i (Nat.le_of_not_gt (by assumption))).symm
      right_inv := by
        intro z
        funext i
        change (if h : ((Fin.castLE ht i):ℕ) < t then z ⟨i.val,h⟩ else x (Fin.castLE ht i)) = z i
        rw [dif_pos (show ((Fin.castLE ht i):ℕ) < t from i.isLt)] }
  have H := Fintype.card_congr e
  simpa [Fintype.card_pi] using H

theorem levelBall_mono {m b : ℕ} (x : Fin m → Fin b) : Monotone (levelBall x) := by
  intro s t h y hy
  exact (mem_levelBall _ _ _).2 (((mem_levelBall _ _ _).1 hy).trans h)

theorem levelBall_all {m b : ℕ} (x : Fin m → Fin b) : levelBall x m = Finset.univ := by
  ext y
  simp [mem_levelBall,lev_le_depth]

theorem levelBall_zero {m b : ℕ} (x : Fin m → Fin b) : levelBall x 0 = {x} := by
  ext y
  simp [mem_levelBall,lev_eq_zero_iff]

theorem dm_below_margin {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (x y : Fin m → Fin 4) :
    dm m γ x y < γ := by
  rw [dm_criticalDistance]
  unfold criticalDistance geomProfile
  have P : 0 < γ * (4:ℝ) ^ (-((1/2:ℝ)*(lev x y:ℝ))) :=
    mul_pos hγ (Real.rpow_pos_of_pos (by norm_num) _)
  linarith

theorem critical_gap_sq {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (x y : Fin m → Fin 4) :
    (max (γ-dm m γ x y) 0)^2 = γ^2 / (4:ℝ)^lev x y := by
  rw [max_eq_left (sub_nonneg.mpr (dm_below_margin hγ x y).le),dm_criticalDistance]
  unfold criticalDistance geomProfile
  rw [sub_sub_cancel,mul_pow]
  congr 1
  let s : ℝ := -((1/2:ℝ)*(lev x y:ℝ))
  change ((4:ℝ)^s)^2 = ((4:ℝ)^lev x y)⁻¹
  rw [pow_two,←Real.rpow_add (by norm_num : 0 < (4:ℝ))]
  have E : s+s = -(lev x y:ℝ) := by dsimp [s]; ring
  rw [E,Real.rpow_neg (by norm_num : 0 ≤ (4:ℝ)),Real.rpow_natCast]

theorem reciprocal_gap_sq {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (x y : Fin m → Fin 4) :
    ((γ-dm m γ x y)^2)⁻¹ = (4:ℝ)^lev x y / γ^2 := by
  have E := critical_gap_sq hγ x y
  rw [max_eq_left (sub_nonneg.mpr (dm_below_margin hγ x y).le)] at E
  rw [E,inv_div]

/-- At the critical exponent, each nonzero shell contributes exactly 3/4. -/
theorem sum_level_ball_critical {m : ℕ} (x : Fin m → Fin 4) {t : ℕ} (ht : t ≤ m) :
    (∑ y ∈ levelBall x t, ((4:ℝ)^lev y x)⁻¹) = 1 + 3*(t:ℝ)/4 := by
  classical
  induction t with
  | zero => simp [levelBall_zero,lev_self_exact]
  | succ t ih =>
    have htm : t ≤ m := (Nat.le_succ t).trans ht
    have Hsub : levelBall x t ⊆ levelBall x (t+1) := levelBall_mono x (Nat.le_succ t)
    have S := Finset.sum_sdiff (f := fun y => ((4:ℝ)^lev y x)⁻¹) Hsub
    rw [ih htm] at S
    have Hn : ((levelBall x (t+1) \ levelBall x t).card : ℝ) = 3 * (4:ℝ)^t := by
      have N := Finset.card_sdiff_of_subset Hsub
      rw [card_levelBall x ht,card_levelBall x htm,pow_succ] at N
      have G : ((levelBall x (t+1) \ levelBall x t).card : ℕ) = 3*4^t := by omega
      exact_mod_cast G
    have Hval : ∑ y ∈ levelBall x (t+1) \ levelBall x t, ((4:ℝ)^lev y x)⁻¹ = (3:ℝ)/4 := by
      calc
        _ = ∑ _y ∈ levelBall x (t+1) \ levelBall x t, ((4:ℝ)^(t+1))⁻¹ := by
          apply Finset.sum_congr rfl
          intro y hy
          obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hy
          rw [mem_levelBall] at h₁ h₂
          have E : lev y x=t+1 := by omega
          rw [E]
        _ = _ := by
          rw [Finset.sum_const,nsmul_eq_mul,Hn,pow_succ]
          field_simp [show (4:ℝ)^t ≠ 0 by positivity] <;> ring
    rw [Hval] at S
    push_cast
    linarith

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

noncomputable def decay (s : ℕ) : ℝ := ((2:ℝ)^s)⁻¹

theorem decay_nonneg (s : ℕ) : 0 ≤ decay s := by unfold decay; positivity

theorem consecutive_shell_card {m : ℕ} (x : Fin m → Fin 4) {t : ℕ} (ht : t+1 ≤ m) :
    (levelBall x (t+1) \ levelBall x t).card = 3*4^t := by
  rw [Finset.card_sdiff_of_subset (levelBall_mono x (Nat.le_succ t)),card_levelBall x ht,
    card_levelBall x ((Nat.le_succ t).trans ht),pow_succ]
  omega

theorem sum_decay_on_levelBall {m : ℕ} (x : Fin m → Fin 4) {t : ℕ} (ht : t ≤ m) :
    (∑ z ∈ levelBall x t, decay (lev z x)) = (3/2)*(2:ℝ)^t-1/2 := by
  classical
  induction t with
  | zero => norm_num [levelBall_zero,lev_self_exact,decay]
  | succ t ih =>
    have Hsub : levelBall x t ⊆ levelBall x (t+1) := levelBall_mono x (Nat.le_succ t)
    have S := Finset.sum_sdiff (f := fun z => decay (lev z x)) Hsub
    rw [ih ((Nat.le_succ t).trans ht)] at S
    have Hn : ((levelBall x (t+1) \ levelBall x t).card:ℝ) = 3*(4:ℝ)^t := by
      exact_mod_cast consecutive_shell_card x ht
    have Hval : ∑ z ∈ levelBall x (t+1) \ levelBall x t, decay (lev z x) = (3/2)*(2:ℝ)^t := by
      calc
        _ = ∑ _z ∈ levelBall x (t+1) \ levelBall x t, decay (t+1) := by
          apply Finset.sum_congr rfl
          intro z hz
          obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hz
          rw [mem_levelBall] at h₁ h₂
          have E : lev z x=t+1 := by omega
          rw [E]
        _ = _ := by
          have E : (4:ℝ)^t = (2:ℝ)^t * (2:ℝ)^t := by rw [←mul_pow]; norm_num
          rw [Finset.sum_const,nsmul_eq_mul,Hn,decay,pow_succ,E]
          field_simp [show (2:ℝ)^t ≠ 0 by positivity] <;> ring
    rw [Hval] at S
    rw [←S,pow_succ]
    ring

theorem levelBall_swap_at_distance {m b : ℕ} (x y : Fin m → Fin b) :
    levelBall x (lev x y) = levelBall y (lev x y) := by
  ext z
  simp only [mem_levelBall]
  constructor <;> intro H
  · exact (lev_triangle_exact z x y).trans (max_le H le_rfl)
  · have E := lev_triangle_exact z y x
    rw [lev_symm_exact y x] at E
    exact E.trans (max_le H le_rfl)

theorem levels_equal_outside {m b : ℕ} {x y z : Fin m → Fin b} (h : lev x y < lev z x) :
    lev z y = lev z x := by
  have A := lev_triangle_exact z x y
  have B := lev_triangle_exact z y x
  rw [lev_symm_exact y x] at B
  apply le_antisymm (A.trans (max_le le_rfl h.le))
  by_contra hn
  have H : max (lev z y) (lev x y) < lev z x := max_lt (lt_of_not_ge hn) h
  exact (not_lt_of_ge B) H

/-- The uniform critical profile has bounded within-cluster cross-correlation;
each shared outer level contributes another 3/4. -/
theorem critical_cross_correlation_upper {m : ℕ} (x y : Fin m → Fin 4) :
    (∑ z, decay (lev z x) * decay (lev z y)) ≤ 3+3*((m:ℝ)-(lev x y:ℝ))/4 := by
  classical
  let s := lev x y
  let B := levelBall x s
  have hs : s ≤ m := lev_le_depth _ _
  have B' : B = levelBall y s := levelBall_swap_at_distance x y
  have inside : (∑ z ∈ B, decay (lev z x)*decay (lev z y)) ≤ 3 := by
    have H : ∀ z ∈ B, decay (lev z x)*decay (lev z y) ≤
        decay s*(decay (lev z x)+decay (lev z y)) := by
      intro z hz
      have X : lev z x ≤ s := (mem_levelBall _ _ _).1 hz
      have Y : lev z y ≤ s := (mem_levelBall _ _ _).1 (B' ▸ hz)
      have L := lev_triangle_exact x z y
      rw [lev_symm_exact x z] at L
      change s ≤ _ at L
      by_cases E : lev z x=s
      · rw [E,mul_add]
        exact le_add_of_nonneg_left (mul_nonneg (decay_nonneg _) (decay_nonneg _))
      · have K : lev z y=s := by omega
        rw [K,mul_comm (decay (lev z x)),mul_add]
        exact le_add_of_nonneg_right (mul_nonneg (decay_nonneg _) (decay_nonneg _))
    calc
      _ ≤ ∑ z ∈ B, decay s*(decay (lev z x)+decay (lev z y)) := Finset.sum_le_sum H
      _ = decay s*(((3/2)*(2:ℝ)^s-1/2)+((3/2)*(2:ℝ)^s-1/2)) := by
        rw [←Finset.mul_sum,Finset.sum_add_distrib]
        have X := sum_decay_on_levelBall x hs
        have Y := sum_decay_on_levelBall y hs
        rw [←B'] at Y
        rw [show (∑ z ∈ B, decay (lev z x)) = _ from X,Y]
      _ ≤ _ := by
        have K : 0 < (2:ℝ)^s := by positivity
        unfold decay
        rw [←div_eq_inv_mul]
        apply (div_le_iff₀ K).2
        linarith
  have hsub : B ⊆ (Finset.univ : Finset (Fin m → Fin 4)) := Finset.subset_univ _
  have S := Finset.sum_sdiff (f := fun z => decay (lev z x)*decay (lev z y)) hsub
  have P (z : Fin m → Fin 4) (hz : z ∉ B) :
      decay (lev z x)*decay (lev z y) = ((4:ℝ)^lev z x)⁻¹ := by
    have H : s < lev z x := lt_of_not_ge (fun K => hz ((mem_levelBall _ _ _).2 K))
    rw [levels_equal_outside H,decay,←mul_inv,←mul_pow]
    norm_num
  have Eq : (∑ z ∈ Finset.univ \ B, decay (lev z x)*decay (lev z y)) =
      ∑ z ∈ Finset.univ \ B, ((4:ℝ)^lev z x)⁻¹ := by
    apply Finset.sum_congr rfl
    intro z hz
    exact P z (Finset.mem_sdiff.1 hz).2
  have OS := Finset.sum_sdiff (f := fun z => ((4:ℝ)^lev z x)⁻¹) hsub
  rw [←levelBall_all x,sum_level_ball_critical x le_rfl] at OS
  have BS : (∑ z ∈ B, ((4:ℝ)^lev z x)⁻¹) = 1+3*(s:ℝ)/4 := sum_level_ball_critical x hs
  rw [BS,levelBall_all x] at OS
  rw [Eq] at S
  change _ ≤ 3+3*((m:ℝ)-(s:ℝ))/4
  linarith

end MetricMinTest
end

section
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

noncomputable def radialAverage {m : ℕ} (x : Fin m → Fin 4) (r : ℝ) (t : ℕ) : ℝ :=
  (∑ y ∈ levelBall x t, r^(t-lev y x))/(4:ℝ)^t

theorem radialAverage_step {m : ℕ} (x : Fin m → Fin 4) (r : ℝ) {t : ℕ} (ht : t+1 ≤ m) :
    radialAverage x r (t+1) = (r/4)*radialAverage x r t+3/4 := by
  classical
  have Hsub : levelBall x t ⊆ levelBall x (t+1) := levelBall_mono x (Nat.le_succ t)
  have S := Finset.sum_sdiff (f := fun y => r^(t+1-lev y x)) Hsub
  have A : ∑ y ∈ levelBall x t, r^(t+1-lev y x) =
      r*(∑ y ∈ levelBall x t, r^(t-lev y x)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    have H := (mem_levelBall _ _ _).1 hy
    rw [show t+1-lev y x = (t-lev y x)+1 by omega,pow_succ,mul_comm]
  have B : ∑ y ∈ levelBall x (t+1) \ levelBall x t, r^(t+1-lev y x) = 3*(4:ℝ)^t := by
    calc
      _ = ∑ _y ∈ levelBall x (t+1) \ levelBall x t, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro y hy
        obtain ⟨hl,hu⟩ := Finset.mem_sdiff.1 hy
        rw [mem_levelBall] at hl hu
        rw [show t+1-lev y x=0 by omega,pow_zero]
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast consecutive_shell_card x ht
  rw [A,B] at S
  unfold radialAverage
  rw [←S,pow_succ]
  field_simp [show (4:ℝ)^t ≠ 0 by positivity] <;> ring

theorem radialAverage_le {m : ℕ} (x : Fin m → Fin 4) {r : ℝ} (hr : 1 ≤ r) (hr4 : r < 4)
    {t : ℕ} (ht : t ≤ m) :
    radialAverage x r t ≤ 3/(4-r) := by
  have hp : 0 < 4-r := sub_pos.mpr hr4
  induction t with
  | zero =>
    simp [radialAverage,levelBall_zero,lev_self_exact]
    exact (le_div_iff₀ hp).2 (by linarith)
  | succ t ih =>
    rw [radialAverage_step x r ht]
    calc
      _ ≤ (r/4)*(3/(4-r)) + 3/4 := by
        gcongr
        exact ih ((Nat.le_succ t).trans ht)
      _ = _ := by field_simp [hp.ne'] <;> ring

/-- Uniform exponential moment of the normalized, unweighted profile correlation
over the location of a second center. The right side tends to one as η tends to zero. -/
theorem critical_exp_correlation {m : ℕ} (x : Fin m → Fin 4)
    {η : ℝ} (hη : 0 ≤ η) (hη4 : Real.exp (3*η/4) < 4) :
    (∑ y, Real.exp (η*(∑ z, decay (lev z x)*decay (lev z y))))/(4:ℝ)^m ≤
      Real.exp (3*η)*(3/(4-Real.exp (3*η/4))) := by
  let r := Real.exp (3*η/4)
  have hr : 1 ≤ r := Real.one_le_exp (by positivity)
  have E (y : Fin m → Fin 4) :
      Real.exp (η*(∑ z, decay (lev z x)*decay (lev z y))) ≤
        Real.exp (3*η)*r^(m-lev y x) := by
    have hy := critical_cross_correlation_upper x y
    have T : (↑(m-lev y x):ℝ) = (m:ℝ)-(lev x y:ℝ) := by
      rw [Nat.cast_sub (lev_le_depth y x),lev_symm_exact y x]
    dsimp [r]
    rw [←Real.exp_nat_mul,←Real.exp_add,T,Real.exp_le_exp]
    have H := mul_le_mul_of_nonneg_left hy hη
    linarith only [H]
  have F : (∑ y, Real.exp (η*(∑ z, decay (lev z x)*decay (lev z y)))) ≤
      Real.exp (3*η) * ∑ y, r^(m-lev y x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun y _ => E y)
  calc
    _ ≤ (Real.exp (3*η) * ∑ y, r^(m-lev y x))/(4:ℝ)^m :=
      div_le_div_of_nonneg_right F (by positivity)
    _ = Real.exp (3*η)*radialAverage x r m := by
      rw [radialAverage,levelBall_all,←mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (radialAverage_le x hr hη4 le_rfl) (Real.exp_nonneg _)

end MetricMinTest
end

section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem critical_exp_correlation_near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (x : Fin m → Fin 4),
      (∑ y, Real.exp (η*(∑ z, decay (lev z x)*decay (lev z y))))/(4:ℝ)^m ≤ 1+ε := by
  let f (z : ℝ) := Real.exp (3*z/4)
  let g (z : ℝ) := Real.exp (3*z)*(3/(4-f z))
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have hg : ContinuousAt g 0 := by
    unfold g
    apply ContinuousAt.mul (by fun_prop)
    apply ContinuousAt.div continuousAt_const (continuousAt_const.sub hf)
    norm_num [f]
  have F : ∀ᶠ z in 𝓝 (0:ℝ), f z < 4 :=
    hf.eventually_lt continuousAt_const (by norm_num [f])
  have G : ∀ᶠ z in 𝓝 (0:ℝ), g z < 1+ε :=
    hg.eventually_lt continuousAt_const (by norm_num [g,f,hε])
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp (F.and G)
  have he : 0 < r/2 := by positivity
  have E : dist (r/2) (0:ℝ) < r := by rw [Real.dist_0_eq_abs,abs_of_pos he]; linarith
  obtain ⟨U,V⟩ := H E
  exact ⟨r/2,he,fun m x => (critical_exp_correlation x he.le U).trans V.le⟩

/-- A dense subset of possible centers loses only one density factor in
the exponential second-moment bound, even if the subset is selected by the design. -/
theorem critical_dense_mixture_moment {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (s : Finset (Fin m → Fin 4)),
      θ*(4:ℝ)^m ≤ s.card →
      (∑ x ∈ s, ∑ y ∈ s, Real.exp (η*(∑ z, decay (lev z x)*decay (lev z y))))/
        (s.card:ℝ)^2 ≤ (1+ε)/θ := by
  obtain ⟨η,hη,H⟩ := critical_exp_correlation_near_one hε
  refine ⟨η,hη,?_⟩
  intro m s hs
  have h4 : 0 < (4:ℝ)^m := by positivity
  have hs0 : 0 < (s.card:ℝ) := (mul_pos hθ h4).trans_le hs
  let F (x y : Fin m → Fin 4) := Real.exp (η*(∑ z, decay (lev z x)*decay (lev z y)))
  have row (x : Fin m → Fin 4) : ∑ y ∈ s, F x y ≤ (1+ε)*(4:ℝ)^m := by
    calc
      _ ≤ ∑ y, F x y := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun y _ _ => Real.exp_nonneg _)
      _ ≤ _ := (div_le_iff₀ h4).1 (H m x)
  have S : (∑ x ∈ s, ∑ y ∈ s, F x y) ≤ (s.card:ℝ)*((1+ε)*(4:ℝ)^m) := by
    calc
      _ ≤ ∑ _x ∈ s, (1+ε)*(4:ℝ)^m := Finset.sum_le_sum (fun x _ => row x)
      _ = _ := by simp [nsmul_eq_mul]
  change (∑ x ∈ s, ∑ y ∈ s, F x y)/(s.card:ℝ)^2 ≤ _
  calc
    _ ≤ ((s.card:ℝ)*((1+ε)*(4:ℝ)^m))/(s.card:ℝ)^2 :=
      div_le_div_of_nonneg_right S (by positivity)
    _ = (1+ε)*((4:ℝ)^m / (s.card:ℝ)) := by field_simp [hs0.ne'] <;> ring
    _ ≤ (1+ε)*(1/θ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_div_iff₀ hs0 hθ).2
      simpa only [one_mul,mul_comm] using hs
    _ = _ := by ring

end MetricMinTest
end

section
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

def binaryMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
noncomputable def binaryRatio (p q : ℝ) (b : Bool) : ℝ := binaryMass q b / binaryMass p b

theorem single_binary_likelihood_product {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (q r : ℝ) :
    (∑ b : Bool, binaryMass p b * binaryRatio p q b * binaryRatio p r b) =
      1+(q-p)*(r-p)/(p*(1-p)) := by
  rw [Fintype.sum_bool]
  simp [binaryMass,binaryRatio]
  field_simp [hp.ne', (sub_pos.mpr hp1).ne'] <;> ring

def productBinaryMass {ι : Type} [Fintype ι] (p : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, binaryMass (p i) (x i)

noncomputable def productBinaryRatio {ι : Type} [Fintype ι] (p q : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, binaryRatio (p i) (q i) (x i)

/-- The cross moment of two likelihood ratios for any fixed finite vector of observations. -/
theorem finite_binary_likelihood_product {ι : Type} [Fintype ι] [DecidableEq ι]
    (p q r : ι → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) :
    (∑ x : ι → Bool, productBinaryMass p x * productBinaryRatio p q x * productBinaryRatio p r x) =
      ∏ i, (1+(q i-p i)*(r i-p i)/(p i*(1-p i))) := by
  classical
  simp only [productBinaryMass,productBinaryRatio,←Finset.prod_mul_distrib]
  calc
    _ = ∏ i, ∑ b : Bool, binaryMass (p i) b *
        binaryRatio (p i) (q i) b * binaryRatio (p i) (r i) b := by
      simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
        (fun i b => binaryMass (p i) b * binaryRatio (p i) (q i) b * binaryRatio (p i) (r i) b)
    _ = _ := Finset.prod_congr rfl fun i _ =>
      single_binary_likelihood_product (hp i) (hp1 i) (q i) (r i)

/-- For alternatives on the same side of each null mean, the product admits an exponential upper bound. -/
theorem finite_binary_likelihood_product_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (p q r : ι → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (hqr : ∀ i, 0 ≤ (q i-p i)*(r i-p i)) :
    (∑ x : ι → Bool, productBinaryMass p x * productBinaryRatio p q x * productBinaryRatio p r x) ≤
      Real.exp (∑ i, (q i-p i)*(r i-p i)/(p i*(1-p i))) := by
  rw [finite_binary_likelihood_product p q r hp hp1,Real.exp_sum]
  apply Finset.prod_le_prod
  · intro i _
    have H := div_nonneg (hqr i) (mul_nonneg (hp i).le (sub_nonneg.mpr (hp1 i).le))
    linarith
  · intro i _
    simpa [add_comm] using Real.add_one_le_exp ((q i-p i)*(r i-p i)/(p i*(1-p i)))

theorem mixture_likelihood_cross {I X : Type} [Fintype I] [Fintype X]
    (P : X → ℝ) (w : I → ℝ) (L : I → X → ℝ) :
    (∑ x, P x * (∑ i, w i*L i x)^2) =
      ∑ i, ∑ j, w i*w j * ∑ x, P x*L i x*L j x := by
  classical
  simp only [pow_two]
  calc
    _ = ∑ x, ∑ i, ∑ j, (P x*(w i*L i x))*(w j*L j x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [←mul_assoc]
      have E : P x * (∑ i, w i*L i x) = ∑ i, P x*(w i*L i x) := Finset.mul_sum _ _ _
      rw [E,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ i, ∑ j, ∑ x, (P x*(w i*L i x))*(w j*L j x) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem levelBall_laminar {m b : ℕ} (x y : Fin m → Fin b) (s t : ℕ) :
    Disjoint (levelBall x s) (levelBall y t) ∨
      levelBall x s ⊆ levelBall y t ∨ levelBall y t ⊆ levelBall x s := by
  classical
  by_cases HD : Disjoint (levelBall x s) (levelBall y t)
  · exact Or.inl HD
  · right
    have H : ∃ z, z ∈ levelBall x s ∧ z ∈ levelBall y t := by
      by_contra hn
      push Not at hn
      exact HD (Finset.disjoint_left.2 hn)
    obtain ⟨z,hx,hy⟩ := H
    have X := (mem_levelBall _ _ _).1 hx
    have Y := (mem_levelBall _ _ _).1 hy
    rcases le_total s t with Q|Q
    · left
      intro i hi
      have L := (mem_levelBall _ _ _).1 hi
      have B := lev_triangle_exact x z y
      rw [lev_symm_exact x z] at B
      exact (mem_levelBall _ _ _).2 ((lev_triangle_exact i x y).trans
        (max_le (L.trans Q) (B.trans (max_le (X.trans Q) Y))))
    · right
      intro i hi
      have L := (mem_levelBall _ _ _).1 hi
      have B := lev_triangle_exact y z x
      rw [lev_symm_exact y z] at B
      exact (mem_levelBall _ _ _).2 ((lev_triangle_exact i y x).trans
        (max_le (L.trans Q) (B.trans (max_le (Y.trans Q) X))))

/-- Any finite laminar family of overweight sets has its union controlled by total mass. -/
theorem finite_laminar_overweight_bound {V : Type} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ℝ)
    (hLam : ∀ i ∈ B, ∀ j ∈ B, Disjoint i j ∨ i ⊆ j ∨ j ⊆ i)
    (hHeavy : ∀ i ∈ B, a*(i.card:ℝ) ≤ ∑ j ∈ i, w j) :
    a*((B.biUnion id).card:ℝ) ≤ ∑ j, w j := by
  classical
  let M := B.filter (fun S => ∀ T ∈ B, S ⊆ T → T ⊆ S)
  have sup (S : Finset V) (hS : S ∈ B) : ∃ T ∈ M, S ⊆ T := by
    let K := B.filter (fun T => S ⊆ T)
    have N : K.Nonempty := ⟨S,Finset.mem_filter.2 ⟨hS,Finset.Subset.rfl⟩⟩
    obtain ⟨T,hT,maxT⟩ := Finset.exists_max_image K Finset.card N
    obtain ⟨tB,st⟩ := Finset.mem_filter.1 hT
    refine ⟨T,Finset.mem_filter.2 ⟨tB,?_⟩,st⟩
    intro U uB tu
    have uK : U ∈ K := Finset.mem_filter.2 ⟨uB,st.trans tu⟩
    rw [Finset.eq_of_subset_of_card_le tu (maxT U uK)]
  have disj : (↑M : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT he
    obtain ⟨sB,sMax⟩ := Finset.mem_filter.1 hS
    obtain ⟨tB,tMax⟩ := Finset.mem_filter.1 hT
    rcases hLam S sB T tB with Hd|H|H
    · exact Hd
    · exact (he (Finset.Subset.antisymm H (sMax T tB H))).elim
    · exact (he (Finset.Subset.antisymm (tMax S sB H) H)).elim
  have E : B.biUnion id = M.biUnion id := by
    ext x
    simp only [Finset.mem_biUnion,id_eq]
    constructor
    · rintro ⟨S,hS,hx⟩
      obtain ⟨T,hT,H⟩ := sup S hS
      exact ⟨T,hT,H hx⟩
    · rintro ⟨S,hS,hx⟩
      exact ⟨S,(Finset.mem_filter.mp hS).1,hx⟩
  rw [E,Finset.card_biUnion disj]
  push_cast
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ S ∈ M, ∑ j ∈ S, w j := Finset.sum_le_sum (fun S hS => hHeavy S (Finset.mem_filter.mp hS).1)
    _ = ∑ j ∈ M.biUnion id, w j := (Finset.sum_biUnion disj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hw j)

/-- At least half the centers have no suffix cluster with more than twice the average design mass. -/
theorem half_light_centers {b m : ℕ} (hb : 2 ≤ b) (w : (Fin m → Fin b) → ℝ)
    (hw : ∀ i, 0 ≤ w i) {T : ℝ} (hT : 0 < T) (hW : ∑ i, w i ≤ T) :
    ∃ G : Finset (Fin m → Fin b), (b:ℝ)^m/2 ≤ G.card ∧
      ∀ i ∈ G, ∀ t ≤ m, ∑ j ∈ levelBall i t, w j ≤ (2*T/(b:ℝ)^m)*(b:ℝ)^t := by
  classical
  let V := Fin m → Fin b
  let N := (b:ℝ)^m
  let a := 2*T/N
  have bp : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have np : 0 < N := by unfold N; positivity
  have ap : 0 < a := by unfold a; positivity
  let B : Finset (Finset V) := Finset.univ.filter (fun S =>
    (∃ (x : V) (t : ℕ), t ≤ m ∧ S=levelBall x t) ∧ a*(S.card:ℝ) < ∑ j ∈ S, w j)
  let U := B.biUnion id
  let G : Finset V := Finset.univ \ U
  have H := finite_laminar_overweight_bound B w hw a (by
    rintro S hS T hT
    obtain ⟨⟨x,s,_,rfl⟩,_⟩ := (Finset.mem_filter.1 hS).2
    obtain ⟨⟨y,t,_,rfl⟩,_⟩ := (Finset.mem_filter.1 hT).2
    exact levelBall_laminar x y s t) (fun S hS => (Finset.mem_filter.1 hS).2.2.le)
  have C : (U.card:ℝ) ≤ N/2 := by
    have D : a*(U.card:ℝ) ≤ T := H.trans hW
    unfold a at D
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
    rw [div_mul_eq_mul_div] at D
    have E := (div_le_iff₀ np).1 D
    exact (mul_le_mul_iff_right₀ hT).mp (by simpa only [mul_assoc,mul_left_comm,mul_comm] using E)
  have card : (G.card:ℝ)=N-(U.card:ℝ) := by
    unfold G
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Nat.cast_sub (Finset.card_le_card (Finset.subset_univ U))]
    simp [V,N,Fintype.card_pi]
  refine ⟨G,by rw [card]; linarith,?_⟩
  intro i hi t ht
  by_contra H
  have bad : levelBall i t ∈ B := by
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _,⟨i,t,ht,rfl⟩,?_⟩
    rw [card_levelBall i ht]
    push_cast
    exact lt_of_not_ge H
  have q : i ∈ U := Finset.mem_biUnion.2 ⟨levelBall i t,bad,(mem_levelBall _ _ _).2 (by simp [lev_self_exact])⟩
  exact (Finset.mem_sdiff.1 hi).2 q

end MetricMinTest
end

section

open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem critical_row_sum {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (x : Fin m → Fin 4) :
    (∑ y, (max (γ-dm m γ x y) 0)^2) = γ^2 * (1+3*(m:ℝ)/4) := by
  calc
    _ = ∑ y, γ^2*((4:ℝ)^lev y x)⁻¹ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [critical_gap_sq hγ,lev_symm_exact x y,div_eq_mul_inv]
    _ = _ := by
      rw [←Finset.mul_sum,←levelBall_all x,sum_level_ball_critical x le_rfl]

/-- A symmetric nonnegative matrix with constant positive row sum has this exact covering optimum. -/
theorem symmetric_info_optimum {ι : Type} [Fintype ι] (A : ι → ι → ℝ) (s : ℝ) (hs : 0 < s)
    (hSym : ∀ i j, A i j=A j i) (hRow : ∀ i, ∑ j, A i j=s) :
    sInf {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
      ∀ i, 1 ≤ ∑ j, w j * A i j} = (Fintype.card ι:ℝ)/s := by
  let S : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
      ∀ i, 1 ≤ ∑ j, w j * A i j}
  let K := (Fintype.card ι:ℝ)/s
  have Hup : K ∈ S := by
    refine ⟨fun _ => 1/s,fun _ => by positivity,?_,?_⟩
    · simp [K,div_eq_mul_inv,nsmul_eq_mul]
    · intro i
      rw [←Finset.mul_sum,hRow i,div_mul_cancel₀ _ hs.ne']
  have Hlo : ∀ W ∈ S, K ≤ W := by
    rintro W ⟨w,_,hW,hcover⟩
    have Hcol (j : ι) : ∑ i, A i j=s := by
      rw [show (∑ i, A i j) = ∑ i, A j i from
        Finset.sum_congr rfl (fun i _ => hSym i j)]
      exact hRow j
    have B : (Fintype.card ι:ℝ) ≤ s*W := by
      calc
        _ = ∑ _i : ι, (1:ℝ) := by simp
        _ ≤ ∑ i, ∑ j, w j * A i j := Finset.sum_le_sum (fun i _ => hcover i)
        _ = ∑ j, w j * s := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun j _ => by rw [←Finset.mul_sum,Hcol j])
        _ = s*W := by rw [←Finset.sum_mul,hW,mul_comm]
    exact (div_le_iff₀ hs).2 (by simpa only [mul_comm] using B)
  have HB : BddBelow S := ⟨K,Hlo⟩
  exact le_antisymm (csInf_le HB Hup) (le_csInf ⟨K,Hup⟩ Hlo)

theorem info_critical_exact {m : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    infoWorkload (dm m γ) γ = (4:ℝ)^m/(γ^2*(1+3*(m:ℝ)/4)) := by
  unfold infoWorkload
  have symmetric (i j : Fin m → Fin 4) :
      (max (γ-dm m γ i j) 0)^2=(max (γ-dm m γ j i) 0)^2 := by
    rw [(dm_ultrametric hγ).1.2.1 i j]
  have H := symmetric_info_optimum (fun i j => (max (γ-dm m γ i j) 0)^2)
    (γ^2*(1+3*(m:ℝ)/4)) (by positivity) symmetric (critical_row_sum hγ)
  simpa [Fintype.card_pi] using H

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem geom_profile_sqrt_form {b : ℕ} (hb : 2 ≤ b) (γ : ℝ) (t : ℕ) :
    geomProfile b (1/2) γ t = γ/(Real.sqrt (b:ℝ))^t := by
  unfold geomProfile
  have B : (0:ℝ) ≤ (b:ℝ) := by positivity
  rw [Real.rpow_neg B,Real.rpow_mul B,←Real.sqrt_eq_rpow,Real.rpow_natCast,div_eq_mul_inv]

theorem critical_corrK_bound {b m s : ℕ} (hb : 2 ≤ b) (hs : s ≤ m) {γ : ℝ} (hγ : 0 < γ) :
    corrK b m (geomProfile b (1/2) γ) s ≤
      γ^2*(3+(1-1/(b:ℝ))*((m:ℝ)-s)) := by
  let r := Real.sqrt (b:ℝ)
  let g := geomProfile b (1/2) γ
  have hB : (2:ℝ) ≤ b := by exact_mod_cast hb
  have rp : 0 < r := Real.sqrt_pos.2 (by linarith)
  have R : r^2=(b:ℝ) := Real.sq_sqrt (by positivity)
  have r1 : 1 ≤ r := by
    by_contra hn
    have H := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hn)) (show 0≤ 1+r by positivity)
    nlinarith
  have G (t : ℕ) : g t = γ/r^t := geom_profile_sqrt_form hb γ t
  have RP (t : ℕ) : (b:ℝ)^t = (r^t)^2 := by rw [←R,←pow_mul,←pow_mul,mul_comm 2 t]
  have sq (t : ℕ) : (b:ℝ)^t*(g t)^2=γ^2 := by
    rw [RP,G]
    field_simp [show r^t ≠ 0 by positivity] <;> ring
  have next (t : ℕ) : (b:ℝ)^t*(g (t+1))^2 = γ^2/(b:ℝ) := by
    have H := sq (t+1)
    rw [pow_succ] at H
    symm
    apply (div_eq_iff (show (b:ℝ) ≠ 0 by positivity)).2
    simpa only [mul_assoc,mul_left_comm,mul_comm] using H.symm
  have outer : (∑ t ∈ Finset.Ico s m, (b:ℝ)^t*(g t^2-g (t+1)^2)) =
      ((m:ℝ)-s)*(γ^2*(1-1/(b:ℝ))) := by
    calc
      _ = ∑ _t ∈ Finset.Ico s m, γ^2*(1-1/(b:ℝ)) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [mul_sub,sq,next]
        ring
      _ = _ := by simp [Nat.card_Ico,Nat.cast_sub hs,nsmul_eq_mul]
  have step (t : ℕ) : (b:ℝ)^t*(g t-g (t+1)) = γ*(r^t*(1-1/r)) := by
    rw [RP,G,G,pow_succ]
    field_simp [rp.ne',show r^t ≠ 0 by positivity] <;> ring
  have telescope (k : ℕ) : (∑ t ∈ Finset.range k, r^t*(1-1/r)) = (r^k-1)/r := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,pow_succ]
      field_simp [rp.ne'] <;> ring
  have inn : (∑ t ∈ Finset.range s, (b:ℝ)^t*(g t-g (t+1))) = γ*((r^s-1)/r) := by
    simp_rw [step]
    rw [←Finset.mul_sum,telescope]
  have inner : 2*g s*(∑ t ∈ Finset.range s, (b:ℝ)^t*(g t-g (t+1))) ≤ 2*γ^2 := by
    rw [inn,G]
    have H : (r^s-1)/r ≤ r^s := by
      apply (div_le_iff₀ rp).2
      have hk := mul_le_mul_of_nonneg_left r1 (show 0 ≤ r^s by positivity)
      linarith
    calc
      _ ≤ (2*(γ/r^s))*(γ*r^s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H hγ.le) (by positivity)
      _ = _ := by field_simp [show r^s ≠ 0 by positivity] <;> ring
  change (b:ℝ)^m*g m^2+_+_ ≤ _
  rw [sq,outer]
  linarith [inner]

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem levCount_succ_exact (b t : ℕ) : levCount b (t+1) = (b:ℝ)^(t+1)-(b:ℝ)^t := by
  simp [levCount]

theorem levCount_nonneg {b : ℕ} (hb : 1 ≤ b) (t : ℕ) : 0 ≤ levCount b t := by
  cases t with
  | zero => simp [levCount]
  | succ k =>
    rw [levCount_succ_exact,pow_succ]
    have B : (1:ℝ) ≤ b := by exact_mod_cast hb
    exact sub_nonneg.mpr (le_mul_of_one_le_right (by positivity) B)

theorem sum_levCount (b n : ℕ) :
    (∑ s ∈ Finset.range (n+1), levCount b s) = (b:ℝ)^n := by
  induction n with
  | zero => simp [levCount]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,levCount_succ_exact]
    ring

noncomputable def normalizedLevels (b n : ℕ) (z : ℝ) : ℝ :=
  (∑ s ∈ Finset.range (n+1), levCount b s*z^(n-s))/(b:ℝ)^n

theorem normalizedLevels_step {b : ℕ} (hb : 0 < b) (n : ℕ) (z : ℝ) :
    normalizedLevels b (n+1) z = z/(b:ℝ)*normalizedLevels b n z + (1-1/(b:ℝ)) := by
  unfold normalizedLevels
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one,levCount_succ_exact]
  have E : ∑ s ∈ Finset.range (n+1), levCount b s*z^(n+1-s) =
      z*(∑ s ∈ Finset.range (n+1), levCount b s*z^(n-s)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have H := Finset.mem_range.mp hs
    rw [show n+1-s=(n-s)+1 by omega,pow_succ]
    ring
  rw [E,pow_succ]
  have H : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp [H,pow_ne_zero n H] <;> ring

theorem normalizedLevels_cap {b : ℕ} (hb : 2 ≤ b) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 120/119) (n : ℕ) :
    normalizedLevels b n z ≤ 119/118 := by
  have B : (2:ℝ) ≤ b := by exact_mod_cast hb
  have Bp : (0:ℝ) < b := by linarith
  induction n with
  | zero => simp [normalizedLevels,levCount]; norm_num
  | succ n ih =>
    rw [normalizedLevels_step (by omega : 0 < b)]
    calc
      _ ≤ z/(b:ℝ)*(119/118) + (1-1/(b:ℝ)) := by gcongr
      _ ≤ _ := by
        have G : z*(119/118) - 1 ≤ 2/118 := by linarith
        have D : (z*(119/118)-1)/(b:ℝ) ≤ 1/118 := by
          apply (div_le_iff₀ Bp).2
          linarith
        have E : z/(b:ℝ)*(119/118) + (1-1/(b:ℝ)) =
            1+(z*(119/118)-1)/(b:ℝ) := by ring
        rw [E]
        linarith

theorem exp_le_inverse_one_sub {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    Real.exp x ≤ 1/(1-x) := by
  refine (Real.exp_le_two_add_div_two_sub hx (by linarith)).trans ?_
  apply (div_le_div_iff₀ (by linarith : 0 < 2-x) (by linarith : 0 < 1-x)).2
  nlinarith [sq_nonneg x]

/-- A direct numerical margin for the exact correlation-profile condition. -/
theorem critical_corrPsi_le {b m : ℕ} (hb : 2 ≤ b) {γ u : ℝ} (hγ : 0 < γ)
    (hu : 0 ≤ u) (hv : u*γ^2 ≤ 1/120) :
    corrPsi b m (geomProfile b (1/2) γ) u ≤ 2/9 := by
  let v := u*γ^2
  let A := 1-1/(b:ℝ)
  let z := Real.exp (v*A)
  have B : (2:ℝ) ≤ b := by exact_mod_cast hb
  have Bp : (0:ℝ) < b := by linarith
  have A0 : 0 ≤ A := by dsimp [A]; exact sub_nonneg.mpr ((div_le_iff₀ Bp).2 (by linarith))
  have A1 : A ≤ 1 := by dsimp [A]; exact sub_le_self _ (by positivity)
  have v0 : 0 ≤ v := by dsimp [v]; positivity
  have VA : v*A ≤ 1/120 := (mul_le_of_le_one_right v0 A1).trans hv
  have zbd : z ≤ 120/119 := by
    refine (exp_le_inverse_one_sub (mul_nonneg v0 A0) (by linarith)).trans ?_
    apply (div_le_iff₀ (by linarith : 0 < 1-v*A)).2
    linarith
  have Ebd : Real.exp (6*v) ≤ 20/19 := by
    have G : 6*v ≤ 1/20 := by change v ≤ 1/120 at hv; linarith
    refine (exp_le_inverse_one_sub (by positivity) (by linarith)).trans ?_
    apply (div_le_iff₀ (by linarith : 0 < 1-6*v)).2
    linarith
  let K := corrK b m (geomProfile b (1/2) γ)
  have term (s : ℕ) (hs : s ≤ m) : Real.exp (u*K s) ≤ Real.exp (6*v)*z^(m-s) := by
    dsimp [z]
    rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp,Nat.cast_sub hs]
    have H := mul_le_mul_of_nonneg_left (critical_corrK_bound hb hs hγ) hu
    dsimp [K,v,A]
    linarith
  have H : (∑ s ∈ Finset.range (m+1), levCount b s * Real.exp (u*K s)) ≤
      Real.exp (6*v)*(∑ s ∈ Finset.range (m+1), levCount b s*z^(m-s)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    have G := mul_le_mul_of_nonneg_left (term s (Nat.le_of_lt_succ (Finset.mem_range.mp hs)))
      (levCount_nonneg (b := b) (by omega) s)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using G
  have W : 0 < (b:ℝ)^m := by positivity
  have HM : normalizedLevels b m z ≤ 119/118 := normalizedLevels_cap hb (Real.exp_nonneg _) zbd m
  have O : corrPsi b m (geomProfile b (1/2) γ) u + 1 =
      (∑ s ∈ Finset.range (m+1), levCount b s * Real.exp (u*K s))/(b:ℝ)^m := by
    unfold corrPsi
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,sum_levCount]
    field_simp [W.ne'] <;> ring
  have X : corrPsi b m (geomProfile b (1/2) γ) u + 1 ≤ (20/19)*(119/118) := by
    rw [O]
    calc
      _ ≤ (Real.exp (6*v)*(∑ s ∈ Finset.range (m+1), levCount b s*z^(m-s)))/(b:ℝ)^m :=
        div_le_div_of_nonneg_right H W.le
      _ = Real.exp (6*v)*normalizedLevels b m z := by rw [normalizedLevels,←mul_div_assoc]
      _ ≤ (20/19)*(119/118) := by
        calc
          _ ≤ Real.exp (6*v)*(119/118) := mul_le_mul_of_nonneg_left HM (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right Ebd (by positivity)
  linarith

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem finite_gap_antitone {m : ℕ} {γ : ℝ} {g : ℕ → ℝ} (hg : IsGapProfile m γ g) :
    ∀ {s t : ℕ}, s ≤ t → t ≤ m → g t ≤ g s := by
  intro s t H
  induction t with
  | zero => have E : s=0 := by omega
            rw [E]
            intro _
            exact le_rfl
  | succ t ih =>
    intro T
    by_cases E : s=t+1
    · rw [E]
    · have hst : s ≤ t := by omega
      exact (hg.2.1 t (by omega)).trans (ih hst (by omega))

theorem gap_at_depth_nonneg {m : ℕ} {γ : ℝ} {g : ℕ → ℝ} (hg : IsGapProfile m γ g)
    {t : ℕ} (ht : t ≤ m) : 0 ≤ g t := hg.2.2.trans (finite_gap_antitone hg ht le_rfl)

theorem general_shell_card {m b : ℕ} (hb : 1 ≤ b) (x : Fin m → Fin b) {t : ℕ} (ht : t+1 ≤ m) :
    ((levelBall x (t+1) \ levelBall x t).card:ℝ) = levCount b (t+1) := by
  rw [Finset.card_sdiff_of_subset (levelBall_mono x (Nat.le_succ t)),card_levelBall x ht,
    card_levelBall x ((Nat.le_succ t).trans ht),levCount_succ_exact]
  have H : b^t ≤ b^(t+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.cast_sub H]
  push_cast
  rfl

theorem general_level_sum {m b : ℕ} (hb : 1 ≤ b) (x : Fin m → Fin b) (F : ℕ → ℝ) :
    ∀ t ≤ m, (∑ y ∈ levelBall x t, F (lev y x)) =
      ∑ i ∈ Finset.range (t+1), levCount b i*F i := by
  intro t
  induction t with
  | zero => intro _
            simp [levelBall_zero,lev_self_exact,levCount]
  | succ t ih =>
    intro ht
    have Hsub : levelBall x t ⊆ levelBall x (t+1) := levelBall_mono x (Nat.le_succ t)
    have S := Finset.sum_sdiff (f := fun z => F (lev z x)) Hsub
    rw [ih ((Nat.le_succ t).trans ht)] at S
    have V : (∑ y ∈ levelBall x (t+1) \ levelBall x t, F (lev y x)) = levCount b (t+1)*F (t+1) := by
      calc
        _ = ∑ _y ∈ levelBall x (t+1) \ levelBall x t, F (t+1) := by
          apply Finset.sum_congr rfl
          intro y hy
          obtain ⟨hl,hu⟩ := Finset.mem_sdiff.1 hy
          rw [mem_levelBall] at hl hu
          rw [show lev y x=t+1 by omega]
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,general_shell_card hb x ht]
    rw [V] at S
    rw [Finset.sum_range_succ,←S,add_comm]

theorem kappa_pos_exact {b m : ℕ} (hb : 1 ≤ b) {γ : ℝ} (hγ : 0 < γ) {g : ℕ → ℝ}
    (hg : IsGapProfile m γ g) : 0 < kappa b m g := by
  unfold kappa
  have H0 : 0 ∈ Finset.range (m+1) := by simp
  have U := Finset.single_le_sum (f := fun i : ℕ => levCount b i*g i^2)
    (fun i _ => mul_nonneg (levCount_nonneg hb i) (sq_nonneg _)) H0
  rw [show levCount b 0*g 0^2=γ^2 by simp [levCount,hg.1]] at U
  exact (sq_pos_of_pos hγ).trans_le U

theorem general_info_exact {b m : ℕ} (hb : 1 ≤ b) {γ : ℝ} (hγ : 0 < γ) {g : ℕ → ℝ}
    (hg : IsGapProfile m γ g) :
    infoWorkload (gapMetric b m g) γ = (b:ℝ)^m/kappa b m g := by
  have E (i j : Fin m → Fin b) :
      (max (γ-gapMetric b m g i j) 0)^2 = g (lev i j)^2 := by
    unfold gapMetric
    rw [hg.1,sub_sub_cancel,max_eq_left (gap_at_depth_nonneg hg (lev_le_depth i j))]
  have H := symmetric_info_optimum
    (fun i j : Fin m → Fin b => (max (γ-gapMetric b m g i j) 0)^2)
    (kappa b m g) (kappa_pos_exact hb hγ hg)
    (fun i j => by rw [E,E,lev_symm_exact i j])
    (fun i => by
      simp_rw [E,lev_symm_exact i]
      rw [←levelBall_all i,general_level_sum hb i (fun t => g t^2) m le_rfl]
      rfl)
  simpa [infoWorkload,Fintype.card_pi] using H

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem suffix_telescope (f : ℕ → ℝ) (i : ℕ) :
    ∀ n, i ≤ n →
      (∑ t ∈ Finset.range n, if i≤ t then f t-f (t+1) else 0) = f i-f n := by
  intro n
  induction n with
  | zero =>
    intro H
    have E : i=0 := by omega
    simp [E]
  | succ n ih =>
    intro h
    by_cases H : i ≤ n
    · rw [Finset.sum_range_succ,ih H,if_pos H]
      ring
    · have E : i=n+1 := by omega
      rw [E,sub_self]
      apply Finset.sum_eq_zero
      intro t ht
      rw [if_neg]
      have ht' := Finset.mem_range.mp ht
      omega

theorem ico_indicator_telescope (f : ℕ → ℝ) (s i m : ℕ) (hs : s ≤ m) (hi : i ≤ m) :
    (∑ t ∈ Finset.Ico s m, if i ≤ t then f t-f (t+1) else 0) = f (max s i)-f m := by
  have E : Finset.Ico s m = (Finset.range m).filter (fun t => s≤ t) := by
    ext t
    simp [Finset.mem_Ico,and_comm]
  rw [E,Finset.sum_filter]
  calc
    _ = ∑ t ∈ Finset.range m, if max s i ≤ t then f t-f (t+1) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [max_le_iff]
      by_cases A : s≤ t <;> by_cases B : i≤ t <;> simp [A,B]
    _ = _ := suffix_telescope f (max s i) m (max_le hs hi)

theorem prefix_indicator_telescope (f : ℕ → ℝ) (i n : ℕ) :
    (∑ t ∈ Finset.range n, if i ≤ t then f t-f (t+1) else 0) =
      if i ≤ n then f i-f n else 0 := by
  by_cases H : i≤ n
  · rw [if_pos H,suffix_telescope f i n H]
  · rw [if_neg H]
    apply Finset.sum_eq_zero
    intro t ht
    rw [if_neg]
    have K := Finset.mem_range.mp ht
    omega

/-- Decompose every product of two gaps into nonnegative cluster contributions. -/
theorem pointwise_gap_product {m b : ℕ} (g : ℕ → ℝ) (x y z : Fin m → Fin b) :
    let s := lev x y
    let a := lev z x
    let c := lev z y
    g a*g c =
      g m^2 +
      (∑ t ∈ Finset.Ico s m, if a ≤ t then g t^2-g (t+1)^2 else 0) +
      g s*((∑ t ∈ Finset.range s, if a ≤ t then g t-g (t+1) else 0)+
        (∑ t ∈ Finset.range s, if c ≤ t then g t-g (t+1) else 0)) := by
  intro s a c
  rw [ico_indicator_telescope (fun t => g t^2) s a m (lev_le_depth x y) (lev_le_depth z x),
    prefix_indicator_telescope,prefix_indicator_telescope]
  by_cases H : a≤ s
  · have K : c≤ s := (lev_triangle_exact z x y).trans (max_le H le_rfl)
    have J := lev_triangle_exact x z y
    rw [lev_symm_exact x z] at J
    change s≤ max a c at J
    rw [if_pos H,if_pos K,max_eq_left H]
    by_cases D : a=s
    · rw [D]
      ring
    · have E : c=s := by omega
      rw [E]
      ring
  · have E : c=a := levels_equal_outside (show lev x y < lev z x from lt_of_not_ge H)
    rw [E,if_neg H,max_eq_right (le_of_not_ge H)]
    ring

noncomputable def clusterMass {m b : ℕ} (w : (Fin m → Fin b) → ℝ) (x : Fin m → Fin b) (t : ℕ) : ℝ :=
  ∑ z ∈ levelBall x t, w z

theorem sum_cluster_contribution {m b : ℕ} (w : (Fin m → Fin b) → ℝ)
    (x : Fin m → Fin b) (t : ℕ) (u : ℝ) :
    ∑ z, w z*(if lev z x ≤ t then u else 0) = u*clusterMass w x t := by
  classical
  conv_lhs => arg 2; ext z; rw [mul_ite,mul_zero]
  rw [←Finset.sum_filter,←Finset.sum_mul]
  exact mul_comm _ _

theorem weighted_gap_product_eq {m b : ℕ} (g : ℕ → ℝ) (w : (Fin m → Fin b) → ℝ) (x y : Fin m → Fin b) :
    let s := lev x y
    (∑ z, w z*(g (lev z x)*g (lev z y))) =
      g m^2*(∑ z, w z) +
      (∑ t ∈ Finset.Ico s m, (g t^2-g (t+1)^2)*clusterMass w x t) +
      g s*((∑ t ∈ Finset.range s, (g t-g (t+1))*clusterMass w x t)+
        (∑ t ∈ Finset.range s, (g t-g (t+1))*clusterMass w y t)) := by
  intro s
  classical
  have branch (i : Fin m → Fin b) (J : Finset ℕ) (f : ℕ → ℝ) :
      (∑ z, w z*(∑ t ∈ J, if lev z i ≤ t then f t else 0)) =
        ∑ t ∈ J, f t*clusterMass w i t := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => sum_cluster_contribution w i t (f t)
  calc
    _ = ∑ z, w z*(g m^2 +
        (∑ t ∈ Finset.Ico s m, if lev z x ≤ t then g t^2-g (t+1)^2 else 0) +
        g s*((∑ t ∈ Finset.range s, if lev z x ≤ t then g t-g (t+1) else 0)+
          (∑ t ∈ Finset.range s, if lev z y ≤ t then g t-g (t+1) else 0))) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [pointwise_gap_product g x y z]
    _ = _ := by
      simp_rw [mul_add,mul_left_comm (w _) (g s),Finset.sum_add_distrib,←Finset.mul_sum,
        ←Finset.sum_mul]
      -- Distribute the constant and the two inner branches; each pointwise
      -- indicator becomes a cluster sum after exchanging the two finite sums.
      rw [branch x (Finset.Ico s m) (fun t => g t^2-g (t+1)^2),
        branch x (Finset.range s) (fun t => g t-g (t+1)),
        branch y (Finset.range s) (fun t => g t-g (t+1))]
      ring

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem weighted_gap_product_le {m b : ℕ} {γ : ℝ} {g : ℕ → ℝ} (hg : IsGapProfile m γ g)
    (w : (Fin m → Fin b) → ℝ) (x y : Fin m → Fin b) {a : ℝ}
    (hW : ∑ z, w z ≤ a*(b:ℝ)^m)
    (hx : ∀ t≤ m, clusterMass w x t ≤ a*(b:ℝ)^t)
    (hy : ∀ t≤ m, clusterMass w y t ≤ a*(b:ℝ)^t) :
    (∑ z, w z*(g (lev z x)*g (lev z y))) ≤ a*corrK b m g (lev x y) := by
  let s := lev x y
  have sm : s ≤ m := lev_le_depth _ _
  have gap (t : ℕ) (ht : t < m) : 0 ≤ g t-g (t+1) := sub_nonneg.mpr (hg.2.1 t ht)
  have gsq (t : ℕ) (ht : t < m) : 0 ≤ g t^2-g (t+1)^2 := by
    have H := gap_at_depth_nonneg hg (Nat.succ_le_of_lt ht)
    have U := gap t ht
    nlinarith [mul_nonneg U (show 0 ≤ g t+g (t+1) by linarith)]
  have out : (∑ t ∈ Finset.Ico s m, (g t^2-g (t+1)^2)*clusterMass w x t) ≤
      a*(∑ t ∈ Finset.Ico s m, (b:ℝ)^t*(g t^2-g (t+1)^2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    have H := (Finset.mem_Ico.1 ht).2
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left (hx t H.le) (gsq t H)
  have inside (z : Fin m → Fin b) (hz : ∀ t≤ m, clusterMass w z t ≤ a*(b:ℝ)^t) :
      (∑ t ∈ Finset.range s, (g t-g (t+1))*clusterMass w z t) ≤
        a*(∑ t ∈ Finset.range s, (b:ℝ)^t*(g t-g (t+1))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    have H := (Finset.mem_range.mp ht).trans_le sm
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left (hz t H.le) (gap t H)
  have IN := mul_le_mul_of_nonneg_left (add_le_add (inside x hx) (inside y hy))
    (gap_at_depth_nonneg hg sm)
  have B := mul_le_mul_of_nonneg_left hW (sq_nonneg (g m))
  rw [weighted_gap_product_eq g w x y]
  change _ ≤ a*corrK b m g s
  unfold corrK
  linarith only [B,out,IN]

theorem closed_corrK_nonneg {m b : ℕ} {γ : ℝ} {g : ℕ → ℝ} (hg : IsGapProfile m γ g)
    {s : ℕ} (hs : s ≤ m) : 0 ≤ corrK b m g s := by
  unfold corrK
  apply add_nonneg
  · apply add_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro t ht
    apply mul_nonneg (by positivity)
    have h := (Finset.mem_Ico.1 ht).2
    have H := hg.2.1 t h
    have N := gap_at_depth_nonneg hg (Nat.succ_le_of_lt h)
    nlinarith [mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ g t+g (t+1) by linarith)]
  · apply mul_nonneg (mul_nonneg (by norm_num) (gap_at_depth_nonneg hg hs))
    apply Finset.sum_nonneg
    intro t ht
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hg.2.1 t ((Finset.mem_range.mp ht).trans_le hs)))

/-- The nonnegative excess over one loses only one density factor when restricting the centers. -/
theorem light_center_average_excess {m b : ℕ} (hb : 2 ≤ b) {γ : ℝ} {g : ℕ → ℝ}
    (hg : IsGapProfile m γ g) (G : Finset (Fin m → Fin b)) (hG : (b:ℝ)^m/2 ≤ G.card)
    (u : ℝ) (hu : 0 ≤ u) (x : Fin m → Fin b) :
    (∑ y ∈ G, (Real.exp (u*corrK b m g (lev x y))-1))/(G.card:ℝ) ≤
      2*corrPsi b m g u := by
  let f (s : ℕ) := Real.exp (u*corrK b m g s)-1
  let N := (b:ℝ)^m
  have B : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have Np : 0 < N := by unfold N; positivity
  have Gp : 0 < (G.card:ℝ) := (div_pos Np (by norm_num : (0:ℝ) < 2)).trans_le hG
  have f0 (s : ℕ) (hs : s≤ m) : 0 ≤ f s :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hu (closed_corrK_nonneg hg hs)))
  have row : (∑ y, f (lev x y)) = N*corrPsi b m g u := by
    simp_rw [lev_symm_exact x]
    rw [←levelBall_all x,general_level_sum (by omega) x f m le_rfl]
    unfold corrPsi
    change _ = N*(1/N*_)
    field_simp [Np.ne'] <;> rfl
  have pos : 0 ≤ corrPsi b m g u := by
    apply nonneg_of_mul_nonneg_right _ Np
    rw [←row]
    exact Finset.sum_nonneg fun y _ => f0 _ (lev_le_depth x y)
  have S : (∑ y ∈ G, f (lev x y)) ≤ N*corrPsi b m g u := by
    rw [←row]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => f0 _ (lev_le_depth x y))
  change (∑ y ∈ G, f (lev x y))/(G.card:ℝ) ≤ _
  apply (div_le_iff₀ Gp).2
  have G' : N ≤ 2*(G.card:ℝ) := by change N/2 ≤ (G.card:ℝ) at hG; linarith
  exact S.trans (by simpa only [mul_comm,mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_right G' pos)

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem product_mass_sums_one {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ) :
    (∑ obs : I → Bool, productBinaryMass p obs) = 1 := by
  calc
    _ = ∏ i, ∑ b : Bool, binaryMass (p i) b := by
      simpa only [productBinaryMass,Fintype.piFinset_univ] using
        Finset.sum_prod_piFinset (Finset.univ : Finset Bool) (fun i b => binaryMass (p i) b)
    _ = _ := by
      have E (i : I) : (∑ b : Bool, binaryMass (p i) b)=1 := by
        rw [Fintype.sum_bool]
        simp [binaryMass]
      simp_rw [E,Finset.prod_const_one]

theorem product_mass_nonneg {I : Type} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (obs : I → Bool) : 0 ≤ productBinaryMass p obs := by
  apply Finset.prod_nonneg
  intro i _
  cases E : obs i
  · simpa [binaryMass,E] using sub_nonneg.mpr (hp i).2
  · simpa [binaryMass,E] using (hp i).1

theorem product_mass_mul_ratio {I : Type} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, p i ∈ Ioo (0:ℝ) 1) (obs : I → Bool) :
    productBinaryMass p obs * productBinaryRatio p q obs = productBinaryMass q obs := by
  simp only [productBinaryMass,productBinaryRatio,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold binaryRatio
  have B : 0 < binaryMass (p i) (obs i) := by
    cases E : obs i
    · simpa [binaryMass,E] using sub_pos.mpr (hp i).2
    · simpa [binaryMass,E] using (hp i).1
  field_simp [B.ne']

theorem weighted_centered_square {X : Type} [Fintype X] (P L : X → ℝ)
    (hn : ∑ x, P x = 1) (hL : ∑ x, P x*L x = 1) :
    (∑ x, P x*(1-L x)^2) = (∑ x, P x*(L x)^2)-1 := by
  calc
    _ = ∑ x, (P x - 2*(P x*L x) + P x*(L x)^2) :=
      Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hn,hL]; ring

/-- If the mixture likelihood's second moment is at most 13/9, it
decreases the expectation of any [0,1]-valued test by at most 1/3. -/
theorem finite_test_loss {X : Type} [Fintype X] (P L f : X → ℝ)
    (hp : ∀ x, 0 ≤ P x) (hn : ∑ x, P x = 1) (hL : ∑ x, P x*L x = 1)
    (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) (h2 : ∑ x, P x*(L x)^2 ≤ 13/9) :
    (∑ x, P x*f x) - (∑ x, P x*L x*f x) ≤ 1/3 := by
  have sq : (∑ x, P x*(1-L x)^2) ≤ 4/9 := by
    rw [weighted_centered_square P L hn hL]
    linarith
  have quad (v : ℝ) : |v| ≤ 1/3+(3/4)*v^2 := by
    nlinarith [sq_nonneg (|v|-2/3), sq_abs v]
  have H : (∑ x, P x*|1-L x|) ≤ 2/3 := by
    calc
      _ ≤ ∑ x, ((1/3)*P x+(3/4)*(P x*(1-L x)^2)) := by
        apply Finset.sum_le_sum
        intro x _
        have J := mul_le_mul_of_nonneg_left (quad (1-L x)) (hp x)
        exact J.trans_eq (by ring)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hn]
        linarith
  have absB (x : X) : (1-L x)*(2*f x-1) ≤ |1-L x| := by
    have X : |2*f x-1| ≤ 1 := abs_le.2 ⟨by linarith [(hf x).1],by linarith [(hf x).2]⟩
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) X)
  have D : ∑ x, P x*((1-L x)*(2*f x-1)) ≤ 2/3 :=
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (absB x) (hp x)).trans H
  have E : (∑ x, P x*((1-L x)*(2*f x-1))) =
      2*((∑ x, P x*f x)-(∑ x, P x*L x*f x)) := by
    calc
      _ = ∑ x, (2*(P x*f x)-2*(P x*L x*f x) - P x + P x*L x) :=
        Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
          ←Finset.mul_sum, ←Finset.mul_sum,hn,hL]
        ring
  linarith

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem uniform_mixture_test_loss {I X : Type} [Fintype I] [Nonempty I] [Fintype X]
    (P : X → ℝ) (Q L : I → X → ℝ) (f : X → ℝ)
    (hp : ∀ x, 0 ≤ P x) (hP : ∑ x, P x = 1)
    (hQ : ∀ i, ∑ x, Q i x = 1) (hL : ∀ i x, P x*L i x=Q i x)
    (hf : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (h2 : (∑ i, ∑ j, ∑ x, P x*L i x*L j x)/(Fintype.card I:ℝ)^2 ≤ 13/9) :
    (∑ x, P x*f x) - (∑ i, ∑ x, Q i x*f x)/(Fintype.card I:ℝ) ≤ 1/3 := by
  let k := (Fintype.card I:ℝ)
  let W (x : X) := ∑ i : I, k⁻¹*L i x
  have K : 0 < k := by unfold k; exact_mod_cast Fintype.card_pos
  have nL : ∑ x, P x*W x = 1 := by
    unfold W
    simp_rw [Finset.mul_sum,mul_left_comm (P _) k⁻¹,hL]
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum,hQ,mul_one]
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    exact mul_inv_cancel₀ K.ne'
  have n2 : ∑ x, P x*(W x)^2 ≤ 13/9 := by
    have H := mixture_likelihood_cross P (fun _ : I => k⁻¹) L
    change (∑ x, P x*(W x)^2) = _ at H
    rw [H]
    simp_rw [←Finset.mul_sum]
    change k⁻¹*k⁻¹*(∑ i, ∑ j, ∑ x, P x*L i x*L j x) ≤ _
    have E : k⁻¹*k⁻¹=(k^2)⁻¹ := by rw [pow_two,mul_inv]
    rw [E,mul_comm,←div_eq_mul_inv]
    exact h2
  have D := finite_test_loss P W f hp hP nL hf n2
  have E : (∑ x, P x*W x*f x) = (∑ i, ∑ x, Q i x*f x)/k := by
    unfold W
    simp_rw [Finset.mul_sum,Finset.sum_mul,mul_left_comm (P _) k⁻¹,hL]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc,←Finset.mul_sum]
    rw [mul_comm,←div_eq_mul_inv]
  rw [E] at D
  exact D

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem general_level_attained {m b : ℕ} (hb : 2 ≤ b) (x : Fin m → Fin b) {t : ℕ} (ht : t ≤ m) :
    ∃ y, lev x y=t := by
  cases t with
  | zero => exact ⟨x,lev_self_exact x⟩
  | succ k =>
    have H := Finset.card_sdiff_of_subset (levelBall_mono x (Nat.le_succ k))
    rw [card_levelBall x ht,card_levelBall x ((Nat.le_succ k).trans ht)] at H
    have Hlt : b^k < b^(k+1) := by
      rw [pow_succ]
      exact lt_mul_of_one_lt_right (pow_pos (by omega) _) (by omega)
    have Hpos : 0 < (levelBall x (k+1) \ levelBall x k).card := by rw [H]; exact Nat.sub_pos_of_lt Hlt
    obtain ⟨y,hy⟩ := Finset.card_pos.mp Hpos
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.1 hy
    rw [mem_levelBall] at ha hb
    refine ⟨y,?_⟩
    rw [lev_symm_exact x y]
    omega

abbrev PositiveDepth (m : ℕ) (g : ℕ → ℝ) := {t : ℕ // t ≤ m ∧ 0 < g t}
noncomputable def unitPrice (b : ℕ) {m : ℕ} {g : ℕ → ℝ} (t : PositiveDepth m g) : ℝ :=
  1/((b:ℝ)^(t:ℕ)*g t^2)

theorem gap_at_depth {b m : ℕ} {γ : ℝ} {g : ℕ → ℝ} (hg : IsGapProfile m γ g) (i j : Fin m → Fin b) :
    γ-gapMetric b m g i j = g (lev i j) := by
  unfold gapMetric
  rw [hg.1,sub_sub_cancel]

theorem eligible_ball_of_level {b m : ℕ} {γ : ℝ} {g : ℕ → ℝ} (hg : IsGapProfile m γ g)
    (j y : Fin m → Fin b) (he : gapMetric b m g j y < γ) :
    ∃ k : PositiveDepth m g,
      g k=g (lev j y) ∧
      (Finset.univ.filter (fun i => gapMetric b m g i j ≤ gapMetric b m g j y)) = levelBall j k := by
  classical
  let t := lev j y
  have ht : t ≤ m := lev_le_depth _ _
  have gtp : 0 < g t := by
    change 0 < g (lev j y)
    rw [←gap_at_depth hg j y]
    linarith
  let U := (Finset.range (m+1)).filter (fun k => g t ≤ g k)
  have htU : t ∈ U := by simp [U,Nat.lt_succ_of_le ht]
  have NU : U.Nonempty := ⟨t,htU⟩
  let k := U.max' NU
  have K := Finset.mem_filter.1 (Finset.max'_mem U NU)
  have km : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp K.1)
  have tgk : g t ≤ g k := K.2
  have tk : t ≤ k := Finset.le_max' U t htU
  have G : g k = g t := le_antisymm (finite_gap_antitone hg tk km) tgk
  refine ⟨⟨k,km,gtp.trans_le tgk⟩,G,?_⟩
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_levelBall]
  have E : gapMetric b m g i j ≤ gapMetric b m g j y ↔ g t ≤ g (lev i j) := by
    unfold gapMetric t
    constructor <;> intro H <;> linarith
  rw [E]
  constructor
  · intro H
    have V : lev i j ∈ U := by simp [U,Nat.lt_succ_of_le (lev_le_depth i j),H]
    exact Finset.le_max' U _ V
  · intro H
    exact tgk.trans (finite_gap_antitone hg H km)

theorem unitPrice_bddBelow (b m : ℕ) (g : ℕ → ℝ) :
    BddBelow (range (unitPrice b : PositiveDepth m g → ℝ)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨t,rfl⟩
  unfold unitPrice
  positivity

theorem gap_price_per_point_lower {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} {g : ℕ → ℝ}
    (hg : IsGapProfile m γ g) (j y : Fin m → Fin b) (he : gapMetric b m g j y < γ) :
    (⨅ t : PositiveDepth m g, unitPrice b t) *
      ((Finset.univ.filter (fun i => gapMetric b m g i j ≤ gapMetric b m g j y)).card:ℝ)
      ≤ ((γ-gapMetric b m g j y)^2)⁻¹ := by
  obtain ⟨k,G,B⟩ := eligible_ball_of_level hg j y he
  rw [B,card_levelBall j k.property.1,gap_at_depth hg,←G]
  push_cast
  have E := ciInf_le (unitPrice_bddBelow b m g) k
  calc
    _ ≤ unitPrice b k * (b:ℝ)^(k:ℕ) := mul_le_mul_of_nonneg_right E (by positivity)
    _ = _ := by
      unfold unitPrice
      have HB : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have HK := k.property.2
      field_simp [show (b:ℝ)^(k:ℕ) ≠ 0 by positivity,HK.ne']

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

abbrev Observations {V : Type} (n : V → ℕ) := (i : V) × Fin (n i)
noncomputable def nullProbability (γ : ℝ) : ℝ := (1+γ)/2
noncomputable def boundaryProbability {b m : ℕ} (g : ℕ → ℝ) (x j : Fin m → Fin b) : ℝ :=
  (1+gapMetric b m g j x)/2

theorem boundaryProbability_mem {b m : ℕ} {γ : ℝ} {g : ℕ → ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hg : IsGapProfile m γ g) (x j : Fin m → Fin b) :
    boundaryProbability g x j ∈ Icc (0:ℝ) 1 := by
  have H := gap_at_depth hg j x
  have A := gap_at_depth_nonneg hg (lev_le_depth j x)
  have B := finite_gap_antitone hg (Nat.zero_le (lev j x)) (lev_le_depth j x)
  rw [hg.1] at B
  unfold boundaryProbability
  exact ⟨by linarith,by linarith [hγ.2]⟩

theorem light_design_cross {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} {g : ℕ → ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hg : IsGapProfile m γ g)
    (n : (Fin m → Fin b) → ℕ) {T : ℝ} (hT : 0 < T) (hW : ∑ j, (n j:ℝ) ≤ T) (x y : Fin m → Fin b)
    (hx : ∀ t≤ m, clusterMass (fun j => (n j:ℝ)) x t ≤ (2*T/(b:ℝ)^m)*(b:ℝ)^t)
    (hy : ∀ t≤ m, clusterMass (fun j => (n j:ℝ)) y t ≤ (2*T/(b:ℝ)^m)*(b:ℝ)^t) :
    let I := Observations n
    let p : I → ℝ := fun _ => nullProbability γ
    let q : I → ℝ := fun i => boundaryProbability g x i.1
    let r : I → ℝ := fun i => boundaryProbability g y i.1
    (∑ obs : I → Bool, productBinaryMass p obs * productBinaryRatio p q obs * productBinaryRatio p r obs)
      ≤ Real.exp ((2*(1-γ^2)⁻¹*T/(b:ℝ)^m)*corrK b m g (lev x y)) := by
  classical
  intro I p q r
  let w (j : Fin m → Fin b) := (n j:ℝ)
  let a := 2*T/(b:ℝ)^m
  have Hp (i : I) : 0 < p i := by change 0 < nullProbability γ; unfold nullProbability; linarith [hγ.1]
  have Hp1 (i : I) : p i < 1 := by change nullProbability γ < 1; unfold nullProbability; linarith [hγ.2]
  have Hdiff (center : Fin m → Fin b) (i : I) :
      boundaryProbability g center i.1 - p i = -(g (lev i.1 center))/2 := by
    have H := gap_at_depth hg i.1 center
    change boundaryProbability g center i.1 - nullProbability γ = _
    unfold boundaryProbability nullProbability
    linarith
  have hD : 0 < 1-γ^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ.2) (show 0≤ γ+1/4 by linarith [hγ.1])]
  have E (i : I) : (q i-p i)*(r i-p i)/(p i*(1-p i)) =
      (1-γ^2)⁻¹*(g (lev i.1 x)*g (lev i.1 y)) := by
    change (boundaryProbability g x i.1-p i)*(boundaryProbability g y i.1-p i)/_ = _
    rw [Hdiff x i,Hdiff y i]
    change _ / (nullProbability γ*(1-nullProbability γ)) = _
    have P : nullProbability γ*(1-nullProbability γ)=(1-γ^2)/4 := by unfold nullProbability; ring
    rw [P]
    field_simp [hD.ne'] <;> ring
  have pos (i : I) : 0 ≤ (q i-p i)*(r i-p i) := by
    change 0 ≤ (boundaryProbability g x i.1-p i)*(boundaryProbability g y i.1-p i)
    rw [Hdiff x i,Hdiff y i]
    exact mul_nonneg_of_nonpos_of_nonpos
      (by have := gap_at_depth_nonneg hg (lev_le_depth i.1 x); linarith)
      (by have := gap_at_depth_nonneg hg (lev_le_depth i.1 y); linarith)
  refine (finite_binary_likelihood_product_le p q r Hp Hp1 pos).trans (Real.exp_le_exp.mpr ?_)
  have HB : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have HA : a*(b:ℝ)^m = 2*T := by unfold a; field_simp [show (b:ℝ)^m ≠ 0 by positivity]
  have W : ∑ j, w j ≤ a*(b:ℝ)^m := by rw [HA]; exact hW.trans (by linarith)
  have B := weighted_gap_product_le hg w x y W hx hy
  simp_rw [E,←Finset.mul_sum]
  have S : (∑ i : I, g (lev i.1 x)*g (lev i.1 y)) = ∑ j, w j*(g (lev j x)*g (lev j y)) := by
    change (∑ i : (j : Fin m → Fin b) × Fin (n j), g (lev i.1 x)*g (lev i.1 y)) = _
    rw [Fintype.sum_sigma]
    simp [w,nsmul_eq_mul]
  rw [S]
  have R := mul_le_mul_of_nonneg_left B (inv_nonneg.mpr hD.le)
  simpa only [a,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using R

theorem finite_light_mix_second_moment {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} {g : ℕ → ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hg : IsGapProfile m γ g)
    (n : (Fin m → Fin b) → ℕ) {T : ℝ} (hT : 0 < T) (hW : ∑ j, (n j:ℝ) ≤ T)
    (hΨ : corrPsi b m g (2*(1-γ^2)⁻¹*T/(b:ℝ)^m) ≤ 2/9)
    (G : Finset (Fin m → Fin b)) (hd : (b:ℝ)^m/2 ≤ G.card)
    (hG : ∀ x∈G, ∀ t≤ m, clusterMass (fun j => (n j:ℝ)) x t ≤ (2*T/(b:ℝ)^m)*(b:ℝ)^t) :
    let I := Observations n
    let p : I → ℝ := fun _ => nullProbability γ
    let L (x : Fin m → Fin b) := productBinaryRatio p (fun i => boundaryProbability g x i.1)
    (∑ x ∈ G, ∑ y ∈ G, ∑ obs : I → Bool, productBinaryMass p obs * L x obs * L y obs)/(G.card:ℝ)^2
      ≤ 13/9 := by
  classical
  intro I p L
  let u := 2*(1-γ^2)⁻¹*T/(b:ℝ)^m
  have hD : 0 < 1-γ^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ.2) (show 0≤ γ+1/4 by linarith [hγ.1])]
  have hu : 0 ≤ u := by unfold u; positivity
  have B : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have Gp : 0 < (G.card:ℝ) := (by positivity : 0 < (b:ℝ)^m/2).trans_le hd
  have row (x : Fin m → Fin b) : (∑ y ∈ G, Real.exp (u*corrK b m g (lev x y))) ≤ (13/9)*(G.card:ℝ) := by
    have E := light_center_average_excess hb hg G hd u hu x
    have E' := (div_le_iff₀ Gp).1 E
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at E'
    have G := mul_le_mul_of_nonneg_right (show 2*corrPsi b m g u ≤ 4/9 by
      change corrPsi b m g u ≤ 2/9 at hΨ
      linarith) Gp.le
    linarith
  apply (div_le_iff₀ (sq_pos_of_pos Gp)).2
  calc
    _ ≤ ∑ x ∈ G, ∑ y ∈ G, Real.exp (u*corrK b m g (lev x y)) :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
        light_design_cross hb hγ hg n hT hW x y (hG x hx) (hG y hy)
    _ ≤ ∑ _x ∈ G, (13/9)*(G.card:ℝ) := Finset.sum_le_sum fun x _ => row x
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem finite_boundary_accept_bound {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} {g : ℕ → ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hg : IsGapProfile m γ g)
    (n : (Fin m → Fin b) → ℕ) {T : ℝ} (hT : 0 < T) (hW : ∑ j, (n j:ℝ) ≤ T)
    (hΨ : corrPsi b m g (2*(1-γ^2)⁻¹*T/(b:ℝ)^m) ≤ 2/9)
    (f : (Observations n → Bool) → ℝ) (hf : ∀ obs, f obs ∈ Icc (0:ℝ) 1) :
    let V := Fin m → Fin b
    let I := Observations n
    let p : I → ℝ := fun _ => nullProbability γ
    let q (x : V) : I → ℝ := fun i => boundaryProbability g x i.1
    let A := ∑ obs : I → Bool, productBinaryMass p obs*f obs
    let Q := (∑ x : V, ∑ obs : I → Bool, productBinaryMass (q x) obs*f obs)/(b:ℝ)^m
    (2:ℝ)/3 ≤ 1-A+2*Q := by
  classical
  intro V I p q A Q
  obtain ⟨G,hd,hG⟩ := half_light_centers hb (fun j => (n j:ℝ)) (by intro; positivity) hT hW
  let L (x : G) := productBinaryRatio p (q x.val)
  let N := (b:ℝ)^m
  have B : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have Np : 0 < N := by unfold N; positivity
  have Gp : 0 < (G.card:ℝ) := (div_pos Np (by norm_num : (0:ℝ) < 2)).trans_le hd
  letI : Nonempty G := by
    have H : 0 < G.card := by exact_mod_cast Gp
    obtain ⟨x,hx⟩ := Finset.card_pos.mp H
    exact ⟨⟨x,hx⟩⟩
  have hp (i : I) : p i ∈ Ioo (0:ℝ) 1 := by
    change nullProbability γ ∈ Ioo (0:ℝ) 1
    unfold nullProbability
    exact ⟨by linarith [hγ.1],by linarith [hγ.2]⟩
  have h2 := finite_light_mix_second_moment hb hγ hg n hT hW hΨ G hd hG
  have H2 : (∑ x : G, ∑ y : G, ∑ obs : I → Bool, productBinaryMass p obs*L x obs*L y obs)/
      (Fintype.card G:ℝ)^2 ≤ 13/9 := by
    let F (x y : V) := ∑ obs : I → Bool, productBinaryMass p obs *
      productBinaryRatio p (q x) obs * productBinaryRatio p (q y) obs
    simp only [Fintype.card_coe]
    change (∑ x : G, ∑ y : G, F x.val y.val)/(G.card:ℝ)^2 ≤ 13/9
    have H (x : G) : (∑ y : G, F x.val y.val) = ∑ y ∈ G,F x.val y :=
      Finset.sum_coe_sort G (F x.val)
    simp_rw [H]
    rw [Finset.sum_coe_sort G (fun x => ∑ y ∈ G, F x y)]
    exact h2
  have R := uniform_mixture_test_loss (I := G) (X := I → Bool)
    (productBinaryMass p) (fun x : G => productBinaryMass (q x.val)) L f
    (product_mass_nonneg p (fun i => Ioo_subset_Icc_self (hp i))) (product_mass_sums_one p)
    (fun x => product_mass_sums_one (q x.val)) (fun x => product_mass_mul_ratio p (q x.val) hp)
    hf H2
  let e (x : V) := ∑ obs : I → Bool, productBinaryMass (q x) obs*f obs
  have e0 (x : V) : 0 ≤ e x := Finset.sum_nonneg fun obs _ =>
    mul_nonneg (product_mass_nonneg (q x) (fun i => boundaryProbability_mem hγ hg x i.1) obs) (hf obs).1
  have Q0 : 0 ≤ Q := div_nonneg (Finset.sum_nonneg fun x _ => e0 x) Np.le
  have PG : A - (∑ x ∈ G, e x)/(G.card:ℝ) ≤ 1/3 := by
    simp only [Fintype.card_coe] at R
    change A - (∑ x : G, e x.val)/(G.card:ℝ) ≤ 1/3 at R
    rw [Finset.sum_coe_sort G e] at R
    exact R
  by_cases H : A ≤ 1/3
  · linarith
  · have E : (A-1/3)*(G.card:ℝ) ≤ ∑ x ∈ G,e x := by
      apply (le_div_iff₀ Gp).1
      linarith
    have F : (∑ x ∈ G, e x) ≤ ∑ x,e x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun x _ _ => e0 x)
    have J : ((A-1/3)* (N/2)) ≤ ∑ x,e x :=
      ((mul_le_mul_of_nonneg_left hd (by linarith)).trans E).trans F
    have K : (A-1/3)/2 ≤ Q := by
      change _ ≤ (∑ x,e x)/N
      apply (le_div_iff₀ Np).2
      linarith only [J]
    linarith

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem finite_variational_lower {X : Type} [Fintype X] [Nonempty X] (P Q f : X → ℝ)
    (hp : ∀ x, 0 < P x) (hq : ∀ x, 0 < Q x) (hP : ∑ x, P x=1) :
    (∑ x, P x*f x) - Real.log (∑ x, Q x*Real.exp (f x)) ≤
      ∑ x, P x*Real.log (P x/Q x) := by
  let R := ∑ x, Q x*Real.exp (f x)
  have Rp : 0 < R := Finset.sum_pos (fun x _ => mul_pos (hq x) (Real.exp_pos _)) Finset.univ_nonempty
  have E (x : X) :
      P x*f x-P x*Real.log (P x/Q x)-P x*Real.log R ≤ (Q x*Real.exp (f x))/R-P x := by
    let a := Q x*Real.exp (f x)/(R*P x)
    have ap : 0 < a := div_pos (mul_pos (hq x) (Real.exp_pos _)) (mul_pos Rp (hp x))
    have L := Real.log_le_sub_one_of_pos ap
    have H := mul_le_mul_of_nonneg_left L (hp x).le
    have F : Real.log a = f x - Real.log (P x/Q x)-Real.log R := by
      unfold a
      rw [Real.log_div (mul_ne_zero (hq x).ne' (Real.exp_ne_zero _)) (mul_ne_zero Rp.ne' (hp x).ne'),
        Real.log_mul (hq x).ne' (Real.exp_ne_zero _),Real.log_mul Rp.ne' (hp x).ne',
        Real.log_exp,Real.log_div (hp x).ne' (hq x).ne']
      ring
    rw [F] at H
    have A : P x*(a-1) = (Q x*Real.exp (f x))/R-P x := by
      unfold a
      field_simp [Rp.ne',(hp x).ne']
    rw [A] at H
    linarith only [H]
  have S := Finset.sum_le_sum (s := Finset.univ) (fun x _ => E x)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,hP,one_mul,
    Finset.sum_sub_distrib,←Finset.sum_div,hP] at S
  change _ ≤ R/R-1 at S
  rw [div_self Rp.ne'] at S
  linarith

noncomputable def bitKL (p q : ℝ) : ℝ :=
  ∑ b : Bool, binaryMass p b * Real.log (binaryMass p b / binaryMass q b)

theorem binary_mass_pos {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (b : Bool) : 0 < binaryMass p b := by
  cases b <;> simp [binaryMass,hp.1,sub_pos.mpr hp.2]

theorem bitKL_chi_upper {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    bitKL p q ≤ (p-q)^2/(q*(1-q)) := by
  unfold bitKL
  rw [Fintype.sum_bool]
  simp only [binaryMass,if_true,Bool.false_eq_true,if_false]
  have X := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp.1 hq.1)) hp.1.le
  have Y := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2))) (sub_nonneg.mpr hp.2.le)
  calc
    _ ≤ p*(p/q-1)+(1-p)*((1-p)/(1-q)-1) := add_le_add X Y
    _ = _ := by field_simp [hq.1.ne',(sub_pos.mpr hq.2).ne'] <;> ring

theorem mean_bit_at_slot {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (j : I) (F : Bool → ℝ) :
    (∑ obs : I → Bool, productBinaryMass p obs * F (obs j)) =
      ∑ b : Bool, binaryMass (p j) b*F b := by
  let W (i : I) (b : Bool) := if i=j then F b else 1
  have E (obs : I → Bool) : (∏ i, W i (obs i))=F (obs j) := by
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [W]
    · intro i _ h
      simp [W,h]
  calc
    _ = ∑ obs : I → Bool, ∏ i, binaryMass (p i) (obs i)*W i (obs i) := by
      apply Finset.sum_congr rfl
      intro obs _
      rw [Finset.prod_mul_distrib,E]
      rfl
    _ = ∏ i, ∑ b : Bool, binaryMass (p i) b*W i b := by
      simpa only [Fintype.piFinset_univ] using
        Finset.sum_prod_piFinset (Finset.univ : Finset Bool) (fun i b => binaryMass (p i) b*W i b)
    _ = _ := by
      rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
      · simp [W]
      · intro i _ h
        rw [Fintype.sum_bool]
        simp [W,h,binaryMass]

theorem finite_product_KL {I : Type} [Fintype I] [DecidableEq I] (p q : I → ℝ)
    (hp : ∀ i, p i ∈ Ioo (0:ℝ) 1) (hq : ∀ i, q i ∈ Ioo (0:ℝ) 1) :
    (∑ obs : I → Bool, productBinaryMass p obs * Real.log (productBinaryMass p obs/productBinaryMass q obs)) =
      ∑ i, bitKL (p i) (q i) := by
  have R (obs : I → Bool) :
      Real.log (productBinaryMass p obs/productBinaryMass q obs) =
        ∑ i, Real.log (binaryMass (p i) (obs i)/binaryMass (q i) (obs i)) := by
    unfold productBinaryMass
    rw [←Finset.prod_div_distrib,Real.log_prod]
    intro i _
    exact (div_pos (binary_mass_pos (hp i) _) (binary_mass_pos (hq i) _)).ne'
  simp_rw [R,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact mean_bit_at_slot p i (fun b => Real.log (binaryMass (p i) b / binaryMass (q i) b))

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest.Adapt

def Tree (ι : Type) : ℕ → Type
  | 0 => Bool
  | n+1 => Bool ⊕ ι × (Bool → Tree ι n)

instance {ι : Type} [Fintype ι] (n : ℕ) : Fintype (Tree ι n) := by
  induction n with
  | zero => change Fintype Bool; infer_instance
  | succ n ih =>
    letI := ih
    change Fintype (Bool ⊕ ι × (Bool → Tree ι n))
    infer_instance

abbrev Path (n : ℕ) := Fin n → Bool

def bitHead {n : ℕ} (a : Path (n+1)) : Bool := a 0
def bitTail {n : ℕ} (a : Path (n+1)) : Path n := fun i => a i.succ

@[simp] theorem tail_cons {n : ℕ} (b : Bool) (z : Path n) : bitTail (Fin.cons b z) = z := by
  funext i; simp [bitTail]

theorem path_split {n : ℕ} (F : Path (n+1) → ℝ) :
    ∑ a, F a = ∑ b : Bool, ∑ z : Path n, F (Fin.cons b z) := by
  let e : Path (n+1) ≃ Bool × Path n :=
    { toFun := fun a => (bitHead a, bitTail a)
      invFun := fun a => Fin.cons a.1 a.2
      left_inv := by
        intro a
        ext i
        refine Fin.cases ?_ (fun _ => ?_) i <;> simp [bitHead,bitTail]
      right_inv := by rintro ⟨b,z⟩; simp [bitHead] }
  calc
    _ = ∑ a : Bool × Path n, F (e.symm a) := (e.symm.sum_comp F).symm
    _ = ∑ a : Bool × Path n, F (Fin.cons a.1 a.2) := by
      apply Finset.sum_congr rfl
      intro a _
      rfl
    _ = _ := Fintype.sum_prod_type _

noncomputable def mass {ι : Type} (p : ι → ℝ) :
    (n : ℕ) → Tree ι n → Path n → ℝ
  | 0, _, _ => 1
  | n+1, .inl _, _ => (1/2)^(n+1)
  | n+1, .inr (i,t), a => binaryMass (p i) (bitHead a) * mass p n (t (bitHead a)) (bitTail a)

def accepted {ι : Type} : (n : ℕ) → Tree ι n → Path n → Bool
  | 0, b, _ => b
  | _+1, .inl b, _ => b
  | n+1, .inr (_,t), a => accepted n (t (bitHead a)) (bitTail a)

def count {ι : Type} [DecidableEq ι] (j : ι) :
    (n : ℕ) → Tree ι n → Path n → ℕ
  | 0, _, _ => 0
  | _+1, .inl _, _ => 0
  | n+1, .inr (i,t), a => (if i = j then 1 else 0) + count j n (t (bitHead a)) (bitTail a)

theorem mass_pos {ι : Type} {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0:ℝ) 1) :
    ∀ (n : ℕ) (t : Tree ι n) (a : Path n), 0 < mass p n t a := by
  intro n
  induction n with
  | zero => intro t a; norm_num [mass]
  | succ n ih =>
    intro t a
    rcases t with b | ⟨i,t⟩
    · simp [mass]
    · exact mul_pos (binary_mass_pos (hp i) _) (ih _ _)

theorem binary_sum (x : ℝ) : (∑ b : Bool, binaryMass x b) = 1 := by
  rw [Fintype.sum_bool]
  simp [binaryMass]

theorem mass_total {ι : Type} (p : ι → ℝ) :
    ∀ (n : ℕ) (t : Tree ι n), (∑ a, mass p n t a) = 1 := by
  intro n
  induction n with
  | zero => intro t; simp [mass]
  | succ n ih =>
    intro t
    rcases t with b | ⟨i,t⟩
    · simp [mass,Fintype.card_fin,Fintype.card_bool]
    · rw [path_split]
      simp only [mass,bitHead,tail_cons,Fin.cons_zero]
      simp only [← Finset.mul_sum,ih,mul_one,binary_sum]

noncomputable def divergence {ι : Type} (p q : ι → ℝ) (n : ℕ) (t : Tree ι n) : ℝ :=
  ∑ a, mass p n t a * Real.log (mass p n t a / mass q n t a)

theorem divergence_step {ι : Type} {p q : ι → ℝ}
    (hp : ∀ i,p i ∈ Ioo (0:ℝ) 1) (hq : ∀ i,q i ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (i : ι) (t : Bool → Tree ι n) :
    divergence p q (n+1) (.inr (i,t)) =
      bitKL (p i) (q i) + ∑ b, binaryMass (p i) b * divergence p q n (t b) := by
  unfold divergence bitKL
  rw [path_split, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [mass,bitHead,tail_cons,Fin.cons_zero]
  let P := binaryMass (p i) b
  let Q := binaryMass (q i) b
  have hp0 : 0 < P := binary_mass_pos (hp i) b
  have hq0 : 0 < Q := binary_mass_pos (hq i) b
  calc
    _ = ∑ a : Path n, ((P*mass p n (t b) a)*Real.log (P/Q) +
          P * (mass p n (t b) a * Real.log (mass p n (t b) a / mass q n (t b) a))) := by
      apply Finset.sum_congr rfl
      intro a _
      change (P*mass p n (t b) a) * Real.log ((P*mass p n (t b) a)/(Q*mass q n (t b) a)) = _
      rw [mul_div_mul_comm, Real.log_mul (div_pos hp0 hq0).ne'
        (div_pos (mass_pos hp n (t b) a) (mass_pos hq n (t b) a)).ne']
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp_rw [mul_right_comm P]
      rw [← Finset.mul_sum, mass_total, mul_one]

noncomputable def expectedCount {ι : Type} [DecidableEq ι] (p : ι → ℝ) (j : ι)
    (n : ℕ) (t : Tree ι n) : ℝ :=
  ∑ a, mass p n t a * (count j n t a : ℝ)

theorem expectedCount_step {ι : Type} [DecidableEq ι] (p : ι → ℝ)
    (j i : ι) (n : ℕ) (t : Bool → Tree ι n) :
    expectedCount p j (n+1) (.inr (i,t)) =
      (if i = j then 1 else 0) + ∑ b, binaryMass (p i) b * expectedCount p j n (t b) := by
  unfold expectedCount
  rw [path_split]
  simp only [mass,count,bitHead,tail_cons,Fin.cons_zero,
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  let C : ℝ := if i = j then 1 else 0
  calc
    _ = ∑ b : Bool, binaryMass (p i) b *
          (C * (∑ a, mass p n (t b) a) + ∑ a, mass p n (t b) a * (count j n (t b) a : ℝ)) := by
      apply Finset.sum_congr rfl
      intro b _
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp only [mass_total, mul_one, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, binary_sum, one_mul]

theorem divergence_eq_counts {ι : Type} [Fintype ι] [DecidableEq ι] {p q : ι → ℝ}
    (hp : ∀ i,p i ∈ Ioo (0:ℝ) 1) (hq : ∀ i,q i ∈ Ioo (0:ℝ) 1) :
    ∀ (n : ℕ) (t : Tree ι n),
    divergence p q n t = ∑ j, expectedCount p j n t * bitKL (p j) (q j) := by
  intro n
  induction n with
  | zero => intro t; simp [divergence,expectedCount,mass,count]
  | succ n ih =>
    intro t
    rcases t with b | ⟨i,t⟩
    · simp [divergence,expectedCount,mass,count]
    rw [divergence_step hp hq]
    simp_rw [ih, expectedCount_step, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

theorem expectedCount_nonneg {ι : Type} [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ i,p i ∈ Ioo (0:ℝ) 1) (j : ι) (n : ℕ) (t : Tree ι n) :
    0 ≤ expectedCount p j n t :=
  Finset.sum_nonneg fun a _ => mul_nonneg (mass_pos hp n t a).le (Nat.cast_nonneg _)

def duration {ι : Type} : (n : ℕ) → Tree ι n → Path n → ℕ
  | 0, _, _ => 0
  | _+1, .inl _, _ => 0
  | n+1, .inr (_,t), a => 1 + duration n (t (bitHead a)) (bitTail a)

theorem count_total {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∀ (n : ℕ) (t : Tree ι n) (a : Path n), (∑ j, count j n t a) = duration n t a := by
  intro n
  induction n with
  | zero => intro t a; simp [count,duration]
  | succ n ih =>
    intro t a
    rcases t with b | ⟨i,t⟩
    · simp [count,duration]
    · simp only [count, duration, Finset.sum_add_distrib, ih]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h; simp [Ne.symm h]
      · simp

theorem expectedCount_total {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (n : ℕ) (t : Tree ι n) :
    (∑ j, expectedCount p j n t) = ∑ a, mass p n t a * (duration n t a : ℝ) := by
  unfold expectedCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, ← Nat.cast_sum, count_total]

end MetricMinTest.Adapt
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace MetricMinTest

theorem round1_prefix_zero {V : Type} (A : RoundTester V 1) (s : Fin 1) (ξ : A.Ξ)
    (ω : V → ℕ → ℝ) (i : V) : A.prefixCount s ξ ω i = 0 := by
  unfold RoundTester.prefixCount
  have E : Finset.univ.filter (fun t : Fin 1 => t < s) = ∅ := by
    ext t
    have H : t=s := Subsingleton.elim _ _
    simp [H]
  simp [E]

theorem round1_total_fixed {V : Type} (A : RoundTester V 1) (hA : A.IsAdapted)
    (ξ : A.Ξ) (ω ω' : V → ℕ → ℝ) (i : V) : A.totalCount ξ ω i = A.totalCount ξ ω' i := by
  unfold RoundTester.totalCount
  apply Finset.sum_congr rfl
  intro s _
  have E := hA.1 s ξ ω ω' (by simp [round1_prefix_zero])
  rw [E]

theorem round1_cost_fixed {V : Type} [Fintype V] (A : RoundTester V 1) (hA : A.IsAdapted)
    (ξ : A.Ξ) (ω : V → ℕ → ℝ) : A.cost ξ ω = A.naCost ξ := by
  unfold RoundTester.cost RoundTester.naCost
  exact Finset.sum_congr rfl (fun i _ => round1_total_fixed A hA ξ ω _ i)

theorem one_round_expected_le_uniform_budget {V : Type} [Fintype V] (d : V → V → ℝ) (γ δ : ℝ) :
    Cna d γ δ ≤ Bna d γ δ := by
  unfold Bna
  apply le_iInf
  intro N
  apply le_iInf
  rintro ⟨A,hA,hN⟩
  letI : IsProbabilityMeasure A.μξ := hA.1
  unfold Cna
  apply (iInf_le_of_le A (iInf_le _ hA)).trans
  calc
    _ ≤ ∫⁻ _ : A.Ξ, (N:ENNReal) ∂A.μξ := lintegral_mono fun ξ => Nat.mono_cast (α := ENNReal) (hN ξ)
    _ = _ := by simp

/-- Integrate a pointwise test tradeoff on the cheap private seeds. -/
theorem cheap_seed_mass_from_testing {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] {G : Set Ξ} (mG : MeasurableSet G) (p q : Ξ → ℝ)
    (mp : Measurable p) (mq : Measurable q)
    (bp : ∀ ξ, p ξ ∈ Icc (0:ℝ) 1) (bq : ∀ ξ, q ξ ∈ Icc (0:ℝ) 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hP : 1-δ ≤ ∫ ξ, p ξ ∂μ) (hQ : (∫ ξ, q ξ ∂μ) ≤ δ)
    (hG : ∀ ξ ∈ G, (2:ℝ)/3 ≤ 1 - p ξ + 2*q ξ) :
    μ G ≤ ENNReal.ofReal ((9/2)*δ) := by
  have pi : Integrable p μ := Integrable.of_mem_Icc _ _ mp.aemeasurable (ae_of_all _ bp)
  have qi : Integrable q μ := Integrable.of_mem_Icc _ _ mq.aemeasurable (ae_of_all _ bq)
  let f (ξ : Ξ) := 1-p ξ+2*q ξ
  have fi : Integrable f μ := ((integrable_const _).sub pi).add (qi.const_mul _)
  have FI : (∫ ξ, f ξ ∂μ) ≤ 3*δ := by
    let a (ξ : Ξ) := 1-p ξ
    let b (ξ : Ξ) := 2*q ξ
    have ai : Integrable a μ := (integrable_const _).sub pi
    have bi : Integrable b μ := qi.const_mul _
    have G : (∫ ξ, f ξ ∂μ) = (∫ ξ, a ξ ∂μ)+(∫ ξ,b ξ ∂μ) := integral_add ai bi
    have Q : (∫ ξ, a ξ ∂μ) = 1 - ∫ ξ,p ξ ∂μ := by
      unfold a
      convert integral_sub (integrable_const (1:ℝ)) pi using 1 <;> simp
    have W : (∫ ξ, b ξ ∂μ) = 2*(∫ ξ,q ξ ∂μ) := integral_const_mul 2 q
    linarith
  have C : Integrable (G.indicator (fun _ => (2:ℝ)/3)) μ := (integrable_const _).indicator mG
  have D : ∀ ξ, G.indicator (fun _ => (2:ℝ)/3) ξ ≤ f ξ := by
    intro ξ
    by_cases H : ξ ∈ G
    · simpa only [Set.indicator_of_mem H] using hG ξ H
    · rw [Set.indicator_of_notMem H]
      unfold f
      linarith [(bp ξ).2,(bq ξ).1]
  have E := integral_mono C fi D
  rw [integral_indicator mG, setIntegral_const] at E
  have U : (μ.real G) ≤ (9/2)*δ := by
    change μ.real G * ((2:ℝ)/3) ≤ (∫ ξ, f ξ ∂μ) at E
    linarith
  rw [← ofReal_measureReal (μ := μ) (s := G)]
  exact ENNReal.ofReal_le_ofReal U

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

def signedValue (b : Bool) : ℝ := if b then 1 else -1

theorem signed_injective : Function.Injective signedValue := by
  intro a b h
  cases a <;> cases b
  all_goals first | rfl | norm_num [signedValue] at h

noncomputable def signedBern (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1-p) • Measure.dirac (-1)

theorem signedBern_probability {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (signedBern p) := by
  constructor
  simp [signedBern, Measure.add_apply, Measure.smul_apply,
    ←ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]

theorem signedBern_apply_bit {p : ℝ} (b : Bool) :
    signedBern p {signedValue b} = ENNReal.ofReal (binaryMass p b) := by
  cases b <;> norm_num [signedBern,binaryMass,signedValue,Measure.add_apply,
     Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]

theorem signedBern_support (p : ℝ) : signedBern p ({(-1:ℝ),1} : Set ℝ)ᶜ = 0 := by
  have H : MeasurableSet (({(-1:ℝ),1} : Set ℝ)ᶜ) := by measurability
  simp [signedBern,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ H]

theorem signedBern_mean {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    (∫ x, x ∂signedBern p) = 2*p-1 := by
  letI : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac (1:ℝ)) := by
    constructor; simp [Measure.smul_apply,ENNReal.ofReal_lt_top]
  letI : IsFiniteMeasure (ENNReal.ofReal (1-p) • Measure.dirac (-1:ℝ)) := by
    constructor; simp [Measure.smul_apply,ENNReal.ofReal_lt_top]
  have h1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal p • Measure.dirac 1) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  have h2 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1-p) • Measure.dirac (-1)) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  rw [signedBern,integral_add_measure h1 h2]
  simp [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  ring

noncomputable def signedInstance {V : Type} (q : V → ℝ) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) : Instance V where
  law i := signedBern (q i)
  isProb i := signedBern_probability (hq i)
  support i := by
    refine le_antisymm ((measure_mono ?_).trans (signedBern_support (q i)).le) bot_le
    intro x h hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl <;> exact h (by norm_num)

@[simp] theorem signed_instance_mean {V : Type} (q : V → ℝ) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1)
    (i : V) : (signedInstance q hq).mean i = 2*q i-1 := signedBern_mean (hq i)

noncomputable def observedTable {V : Type} (n : V → ℕ) (obs : Observations n → Bool) (i : V) (t : ℕ) : ℝ :=
  if h : t < n i then signedValue (obs ⟨i,⟨t,h⟩⟩) else 0

def observationCylinder {V : Type} (n : V → ℕ) (obs : Observations n → Bool) : Set (V → ℕ → ℝ) :=
  {ω | ∀ i (t : Fin (n i)), ω i t = signedValue (obs ⟨i,t⟩)}

theorem cylinders_disjoint {V : Type} (n : V → ℕ) {x y : Observations n → Bool} (h : x ≠ y) :
    Disjoint (observationCylinder n x) (observationCylinder n y) := by
  apply Set.disjoint_left.2
  intro ω hω hω'
  apply h
  funext i
  exact signed_injective ((hω i.1 i.2).symm.trans (hω' i.1 i.2))

theorem cylinder_measurable {V : Type} [Fintype V] (n : V → ℕ) (obs : Observations n → Bool) :
    MeasurableSet (observationCylinder n obs) := by
  have E : observationCylinder n obs =
      ⋂ i : Observations n, (fun ω : V → ℕ → ℝ => ω i.1 i.2) ⁻¹' {signedValue (obs i)} := by
    ext ω
    simp only [observationCylinder, Set.mem_setOf_eq,Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff]
    exact ⟨fun h i => h i.1 i.2,fun h i t => h ⟨i,t⟩⟩
  rw [E]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply i.2.val).comp (measurable_pi_apply i.1) (measurableSet_singleton _)

theorem cylinder_probability {V : Type} [Fintype V] [DecidableEq V] (n : V → ℕ)
    (q : V → ℝ) (hq : ∀ j, q j ∈ Icc (0:ℝ) 1) (obs : Observations n → Bool) :
    streamLaw (signedInstance q hq) (observationCylinder n obs) =
      ENNReal.ofReal (productBinaryMass (fun i => q i.1) obs) := by
  classical
  let table := observedTable n obs
  let C (i : V) : Set (ℕ → ℝ) :=
    ((Finset.range (n i) : Finset ℕ):Set ℕ).pi (fun t => {table i t})
  have H : observationCylinder n obs = Set.univ.pi C := by
    ext ω
    simp only [observationCylinder,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h i t ht
      have K := Finset.mem_range.mp ht
      simpa [C,table,observedTable,K] using h i ⟨t,K⟩
    · intro h i t
      have K : (t:ℕ) ∈ (Finset.range (n i) : Set ℕ) := Finset.mem_range.mpr t.isLt
      have T := h i t K
      simpa [table,observedTable,t.isLt] using T
  have cM (i : V) : MeasurableSet (C i) :=
    MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => measurableSet_singleton _)
  rw [H]
  unfold streamLaw
  rw [←Finset.coe_univ,Measure.infinitePi_pi (μ := fun i : V =>
    Measure.infinitePi (fun _ : ℕ => (signedInstance q hq).law i)) (s := Finset.univ)
    (t := C) (by intro i _; exact cM i)]
  have inner (i : V) :
      (Measure.infinitePi fun _ : ℕ => (signedInstance q hq).law i) (C i) =
      ∏ t : Fin (n i), ENNReal.ofReal (binaryMass (q i) (obs ⟨i,t⟩)) := by
    unfold C
    rw [Measure.infinitePi_pi (μ := fun _ : ℕ => (signedInstance q hq).law i)
      (s := Finset.range (n i)) (t := fun t => {table i t})
      (by intro _ _; exact measurableSet_singleton _)]
    let a (t : ℕ) := ENNReal.ofReal (binaryMass (q i)
      (if h:t < n i then obs ⟨i,⟨t,h⟩⟩ else false))
    have E : (∏ t ∈ Finset.range (n i),
        (signedInstance q hq).law i {table i t}) = ∏ t ∈ Finset.range (n i), a t := by
      apply Finset.prod_congr rfl
      intro t ht
      have H := Finset.mem_range.mp ht
      change signedBern (q i) {observedTable n obs i t} = a t
      simp only [observedTable,H,dif_pos,a]
      exact signedBern_apply_bit _
    rw [E,←Fin.prod_univ_eq_prod_range a]
    apply Finset.prod_congr rfl
    intro t ht
    simp [a,t.isLt]
  simp_rw [inner]
  unfold productBinaryMass
  rw [Fintype.prod_sigma]
  symm
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [ENNReal.ofReal_prod_of_nonneg]
    intro t _
    cases obs ⟨i,t⟩ <;> simp [binaryMass,(hq i).1,sub_nonneg.mpr (hq i).2]
  · intro i _
    exact Finset.prod_nonneg fun t _ => by
      cases obs ⟨i,t⟩ <;> simp [binaryMass,(hq i).1,sub_nonneg.mpr (hq i).2]

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem signed_stream_ae {V : Type} [Fintype V] (q : V → ℝ) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) :
    ∀ᵐ ω ∂streamLaw (signedInstance q hq),
      ∀ i t, ω i t ∈ ({(-1:ℝ),1}:Set ℝ) := by
  apply ae_all_iff.2
  intro i
  apply ae_all_iff.2
  intro t
  let f (ω : V → ℕ → ℝ) := ω i t
  have mf : Measurable f := (measurable_pi_apply t).comp (measurable_pi_apply i)
  have E : (streamLaw (signedInstance q hq)).map f = signedBern (q i) := by
    change (streamLaw (signedInstance q hq)).map ((fun x : ℕ → ℝ => x t) ∘ (fun ω : V → ℕ → ℝ => ω i)) = _
    rw [←Measure.map_map (measurable_pi_apply t) (measurable_pi_apply i)]
    unfold streamLaw
    rw [Measure.infinitePi_map_eval,Measure.infinitePi_map_eval]
    rfl
  rw [ae_iff]
  change streamLaw (signedInstance q hq) (f ⁻¹' ({(-1:ℝ),1}:Set ℝ)ᶜ)=0
  rw [←Measure.map_apply mf (by measurability),E,signedBern_support]

theorem exists_observation {V : Type} (n : V → ℕ) {ω : V → ℕ → ℝ}
    (h : ∀ i t, ω i t ∈ ({(-1:ℝ),1}:Set ℝ)) :
    ∃ obs, ω ∈ observationCylinder n obs := by
  classical
  let obs (i : Observations n) : Bool := decide (ω i.1 i.2 = 1)
  refine ⟨obs,?_⟩
  intro i t
  have K := h i t
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at K
  rcases K with K|K <;> simp [obs,signedValue,K]

noncomputable def acceptanceOnBits {V : Type} (A : RoundTester V 1) (ξ : A.Ξ)
    (n : V → ℕ) (obs : Observations n → Bool) : ℝ :=
  if A.accept ξ (observedTable n obs) then 1 else 0

theorem acceptanceOnBits_mem {V : Type} (A : RoundTester V 1) (ξ : A.Ξ)
    (n : V → ℕ) (obs : Observations n → Bool) :
    acceptanceOnBits A ξ n obs ∈ Icc (0:ℝ) 1 := by
  unfold acceptanceOnBits
  split <;> norm_num

theorem test_accept_eq_bits {V : Type} (A : RoundTester V 1) (hA : A.IsAdapted) (ξ : A.Ξ)
    (n : V → ℕ) (hn : ∀ i, A.totalCount ξ (fun _ _ => 0) i=n i)
    {ω : V → ℕ → ℝ} {obs : Observations n → Bool}
    (H : ω ∈ observationCylinder n obs) :
    A.accept ξ ω = A.accept ξ (observedTable n obs) := by
  apply hA.2
  intro i t ht
  have h := round1_total_fixed A hA ξ ω (fun _ _ => 0) i
  have ht' : t < n i := by rwa [h,hn i] at ht
  simpa [observedTable,ht'] using H i ⟨t,ht'⟩

/-- A nonadaptive accepted-event section is a finite polynomial in the signed Bernoulli means. -/
theorem finite_accept_section {V : Type} [Fintype V] [DecidableEq V] (A : RoundTester V 1)
    (hA : A.IsAdapted) (ξ : A.Ξ) (q : V → ℝ) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1) :
    let n := A.totalCount ξ (fun _ _ => 0)
    (streamLaw (signedInstance q hq)).real {ω | A.accept ξ ω = true} =
      ∑ obs : Observations n → Bool, productBinaryMass (fun i => q i.1) obs *
        acceptanceOnBits A ξ n obs := by
  classical
  intro n
  let U := streamLaw (signedInstance q hq)
  let C (obs : Observations n → Bool) : Set (V → ℕ → ℝ) :=
    if A.accept ξ (observedTable n obs) then observationCylinder n obs else ∅
  have Cm (obs : Observations n → Bool) : MeasurableSet (C obs) := by
    unfold C
    split
    · exact cylinder_measurable n obs
    · exact MeasurableSet.empty
  have Cd : Pairwise (fun x y => Disjoint (C x) (C y)) := by
    intro x y he
    unfold C
    split <;> split
    · exact cylinders_disjoint n he
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  have AE : {ω | A.accept ξ ω = true} =ᵐ[U] ⋃ obs, C obs := by
    filter_upwards [signed_stream_ae q hq] with ω H
    apply propext
    change A.accept ξ ω = true ↔ ω ∈ ⋃ obs, C obs
    constructor
    · intro K
      obtain ⟨obs,hobs⟩ := exists_observation n H
      have Eq := test_accept_eq_bits A hA ξ n (fun _ => rfl) hobs
      exact mem_iUnion.mpr ⟨obs,by simpa [C,←Eq,K] using hobs⟩
    · intro K
      obtain ⟨obs,hobs⟩ := mem_iUnion.mp K
      by_cases Ea : A.accept ξ (observedTable n obs)=true
      · have Q : ω ∈ observationCylinder n obs := by simpa [C,Ea] using hobs
        rw [test_accept_eq_bits A hA ξ n (fun _ => rfl) Q,Ea]
      · simp [C,Ea] at hobs
  have mass (obs : Observations n → Bool) :
      U (C obs) = ENNReal.ofReal (productBinaryMass (fun i => q i.1) obs*acceptanceOnBits A ξ n obs) := by
    by_cases H : A.accept ξ (observedTable n obs)=true
    · simpa [C,acceptanceOnBits,H] using cylinder_probability n q hq obs
    · simp [C,acceptanceOnBits,H]
  change (U {ω | A.accept ξ ω = true}).toReal = _
  rw [measure_congr AE,measure_iUnion Cd Cm,tsum_fintype]
  simp_rw [mass]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun obs _ =>
    mul_nonneg (product_mass_nonneg _ (fun i => hq i.1) obs) (acceptanceOnBits_mem A ξ n obs).1)]
  exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun obs _ =>
    mul_nonneg (product_mass_nonneg _ (fun i => hq i.1) obs) (acceptanceOnBits_mem A ξ n obs).1)

end MetricMinTest
end

section

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
namespace MetricMinTest.Adapt

def compile {ι : Type} (T : Tester ι) (ξ : T.Ξ) :
    (n : ℕ) → List (ι × ℝ) → Tree ι n
  | 0, h => match T.next ξ h with
            | none => T.accept ξ h
            | some _ => false
  | n+1, h => match T.next ξ h with
              | none => .inl (T.accept ξ h)
              | some j => .inr (j, fun b => compile T ξ n (h ++ [(j,signedValue b)]))

def cursor {ι : Type} [DecidableEq ι] (h : List (ι × ℝ)) (j : ι) : ℕ :=
  h.countP (fun p => decide (p.1 = j))

def run {ι : Type} [DecidableEq ι] (ω : ι → ℕ → Bool) :
    (n : ℕ) → Tree ι n → (ι → ℕ) → ℕ × Bool
  | 0, b, _ => (0,b)
  | _+1, .inl b, _ => (0,b)
  | n+1, .inr (j,t), c =>
    let r := run ω n (t (ω j (c j))) (Function.update c j (c j + 1))
    (1+r.1,r.2)

def scan {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ) (ω : ι → ℕ → ℝ) :
    ℕ → List (ι × ℝ) → ℕ × Bool
  | 0, h => (0, match T.next ξ h with
                | none => T.accept ξ h
                | some _ => false)
  | n+1, h => match T.next ξ h with
              | none => (0,T.accept ξ h)
              | some j =>
                let r := scan T ξ ω n (h ++ [(j,ω j (cursor h j))])
                (1+r.1,r.2)

theorem cursor_snoc {ι : Type} [DecidableEq ι] (h : List (ι × ℝ)) (j : ι) (x : ℝ) :
    cursor (h ++ [(j,x)]) = Function.update (cursor h) j (cursor h j + 1) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [cursor,List.countP_append]
  · have hh : j ≠ k := Ne.symm hk
    simp [cursor,List.countP_append,Function.update_of_ne hk,hh]

theorem compile_exact {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ) (ω : ι → ℕ → Bool) :
    ∀ (n : ℕ) (h : List (ι × ℝ)),
      run ω n (compile T ξ n h) (cursor h) =
        scan T ξ (fun j k => signedValue (ω j k)) n h := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    cases hn : T.next ξ h with
    | none => simp [compile,run,scan,hn]
    | some j =>
      simp only [compile,hn,run,scan]
      rw [← cursor_snoc h j (signedValue (ω j (cursor h j))), ih]

theorem cursor_le_length {ι : Type} [DecidableEq ι] (h : List (ι × ℝ)) (j : ι) :
    cursor h j ≤ h.length := List.countP_le_length

theorem scan_local {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω ω' : ι → ℕ → ℝ) : ∀ (n : ℕ) (h : List (ι × ℝ)),
      (∀ j k, k < h.length+n → ω j k = ω' j k) →
      scan T ξ ω n h = scan T ξ ω' n h := by
  intro n
  induction n with
  | zero => intro h _; simp [scan]
  | succ n ih =>
    intro h hw
    cases hn : T.next ξ h with
    | none => simp [scan,hn]
    | some j =>
      have he := hw j (cursor h j) (by have HH := cursor_le_length h j; omega)
      simp only [scan,hn,he]
      rw [ih]
      intro k a ha
      apply hw
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at ha
      omega

def nextHist {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (h : List (ι × ℝ)) : List (ι × ℝ) :=
  match T.next ξ h with
  | none => h
  | some i => h ++ [(i,ω i (cursor h i))]

def localAccept {ι : Type} (T : Tester ι) (ξ : T.Ξ) (h : List (ι × ℝ)) : Bool :=
  if (T.next ξ h).isNone then T.accept ξ h else false

theorem hist_succ_eq {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (k : ℕ) :
    T.hist ξ ω (k+1) = nextHist T ξ ω (T.hist ξ ω k) := rfl

theorem iterate_history {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n k : ℕ) :
    (nextHist T ξ ω)^[n] (T.hist ξ ω k) = T.hist ξ ω (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.add_succ, hist_succ_eq]

theorem scan_iterate {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) : ∀ (n : ℕ) (h : List (ι × ℝ)),
      let f := (nextHist T ξ ω)^[n] h
      h.length ≤ f.length ∧
      scan T ξ ω n h = (f.length - h.length, localAccept T ξ f) := by
  intro n
  induction n with
  | zero =>
    intro h
    cases hn : T.next ξ h <;> simp [scan,localAccept,hn]
  | succ n ih =>
    intro h
    dsimp only
    rw [Function.iterate_succ_apply]
    cases hn : T.next ξ h with
    | none =>
      have H : nextHist T ξ ω h = h := by simp [nextHist,hn]
      rw [H, Function.iterate_fixed H]
      simp [scan,localAccept,hn]
    | some i =>
      let h' := h ++ [(i,ω i (cursor h i))]
      have H : nextHist T ξ ω h = h' := by simp [nextHist,hn,h']
      have L : h'.length = h.length + 1 := by simp [h']
      rw [H]
      obtain ⟨hl,hs⟩ := ih h'
      refine ⟨by omega,?_⟩
      simp only [scan,hn,show h ++ [(i,ω i (cursor h i))] = h' from rfl, hs]
      congr 1
      omega

theorem scan_history {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    scan T ξ ω n [] = ((T.hist ξ ω n).length, localAccept T ξ (T.hist ξ ω n)) := by
  have H := (scan_iterate T ξ ω n []).2
  change _ = (((nextHist T ξ ω)^[n] (T.hist ξ ω 0)).length - 0,
    localAccept T ξ ((nextHist T ξ ω)^[n] (T.hist ξ ω 0))) at H
  simpa only [iterate_history, Nat.zero_add, Nat.sub_zero] using H

theorem hist_stop_persists {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) (hk : T.next ξ (T.hist ξ ω k) = none) :
    T.hist ξ ω n = T.hist ξ ω k := by
  have H : nextHist T ξ ω (T.hist ξ ω k) = T.hist ξ ω k := by simp [nextHist,hk]
  rw [← Nat.add_sub_of_le hkn, ← iterate_history, Function.iterate_fixed H]

theorem hist_length_le {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) : (T.hist ξ ω n).length ≤ n := by
  induction n with
  | zero => simp [Tester.hist]
  | succ n ih =>
    rw [hist_succ_eq]
    unfold nextHist
    split
    · omega
    · simp; omega

theorem hist_length_of_no_early_stop {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ)
    (hn : ∀ k < n, T.next ξ (T.hist ξ ω k) ≠ none) : (T.hist ξ ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hist_succ_eq, nextHist]
    have H := ih fun k hk => hn k (by omega)
    cases E : T.next ξ (T.hist ξ ω n) with
    | none => exact (hn n (by omega) E).elim
    | some j => simp [H]

theorem stopTime_eq_find {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (H : ∃ k, T.next ξ (T.hist ξ ω k) = none) :
    T.stopTime ξ ω = (Nat.find H : ℕ∞) := by
  classical
  unfold Tester.stopTime
  apply le_antisymm
  · exact (iInf_le _ (Nat.find H)).trans (iInf_le _ (Nat.find_spec H))
  · exact le_iInf fun k => le_iInf fun hk => by exact_mod_cast Nat.find_min' H hk

theorem stopTime_eq_top_of_no_stop {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (H : ¬∃ k, T.next ξ (T.hist ξ ω k) = none) :
    T.stopTime ξ ω = ⊤ := by
  unfold Tester.stopTime
  apply top_le_iff.mp
  exact le_iInf fun k => le_iInf fun hk => (H ⟨k,hk⟩).elim

theorem scan_duration {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    ((scan T ξ ω n []).1 : ENNReal) = min ((T.stopTime ξ ω : ℕ∞) : ENNReal) n := by
  classical
  rw [scan_history]
  dsimp only
  by_cases H : ∃ k, T.next ξ (T.hist ξ ω k) = none
  · rw [stopTime_eq_find T ξ ω H, ENat.toENNReal_coe]
    let k := Nat.find H
    rcases le_total k n with h|h
    · have hmin := min_eq_left (show (k : ENNReal) ≤ n by exact_mod_cast h)
      change ((T.hist ξ ω n).length : ENNReal) = min (k : ENNReal) n
      rw [hmin, hist_stop_persists T ξ ω h (Nat.find_spec H),
        hist_length_of_no_early_stop T ξ ω k (fun j hj => Nat.find_min H hj)]
    · have hmin := min_eq_right (show (n : ENNReal) ≤ k by exact_mod_cast h)
      change ((T.hist ξ ω n).length : ENNReal) = min (k : ENNReal) n
      rw [hmin, hist_length_of_no_early_stop T ξ ω n (fun j hj => Nat.find_min H (lt_of_lt_of_le hj h))]
  · rw [stopTime_eq_top_of_no_stop T ξ ω H, ENat.toENNReal_top, min_eq_right le_top,
      hist_length_of_no_early_stop T ξ ω n (fun j _ hj => H ⟨j,hj⟩)]

theorem scan_accepted {ι : Type} [DecidableEq ι] (T : Tester ι) (ξ : T.Ξ)
    (ω : ι → ℕ → ℝ) (n : ℕ) :
    (scan T ξ ω n []).2 = true ↔ T.Accepts ξ ω ∧ T.stopTime ξ ω ≤ n := by
  classical
  rw [scan_history]
  change localAccept T ξ (T.hist ξ ω n) = true ↔ _
  constructor
  · unfold localAccept
    cases hn : T.next ξ (T.hist ξ ω n) with
    | some j => simp
    | none =>
      simp only [Option.isNone_none, if_true]
      intro ha
      exact ⟨⟨n,hn,ha⟩,(iInf_le _ n).trans (iInf_le _ hn)⟩
  · rintro ⟨⟨j,hj,ha⟩,ht⟩
    have H : ∃ k, T.next ξ (T.hist ξ ω k) = none := ⟨j,hj⟩
    rw [stopTime_eq_find T ξ ω H] at ht
    have Hn : Nat.find H ≤ n := by exact_mod_cast ht
    have Hj : Nat.find H ≤ j := Nat.find_min' H hj
    rw [hist_stop_persists T ξ ω Hn (Nat.find_spec H), ← hist_stop_persists T ξ ω Hj (Nat.find_spec H)]
    simp [localAccept,hj,ha]

end MetricMinTest.Adapt
end

section
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
namespace MetricMinTest.Adapt

theorem run_local {ι : Type} [DecidableEq ι] (ω ω' : ι → ℕ → Bool) :
    ∀ (n : ℕ) (t : Tree ι n) (c : ι → ℕ),
      (∀ j k, k < c j + n → ω j k = ω' j k) → run ω n t c = run ω' n t c := by
  intro n
  induction n with
  | zero => intro t c _; rfl
  | succ n ih =>
    intro t c h
    rcases t with b|⟨j,t⟩
    · rfl
    · have he := h j (c j) (by omega)
      simp only [run,he]
      rw [ih]
      intro i k hk
      apply h i k
      by_cases hi : i=j
      · subst i
        simp only [Function.update_self] at hk
        omega
      · rw [Function.update_of_ne hi] at hk
        omega

abbrev Table (ι : Type) (n : ℕ) := (ι × Fin n) → Bool

def padded {ι : Type} {n : ℕ} (a : Table ι n) (i : ι) (k : ℕ) : Bool :=
  if h : k < n then a (i,⟨k,h⟩) else true

def tableOf {ι : Type} (n : ℕ) (ω : ι → ℕ → Bool) : Table ι n :=
  fun i => ω i.1 i.2

@[simp] theorem padded_tableOf {ι : Type} (n : ℕ) (ω : ι → ℕ → Bool)
    (i : ι) {k : ℕ} (h : k < n) :
    padded (tableOf n ω) i k = ω i k := by simp [padded,tableOf,h]

abbrev Signature (ι : Type) (n : ℕ) := Table ι n → ℕ × Bool

def signature {ι : Type} [DecidableEq ι] (n : ℕ) (t : Tree ι n) : Signature ι n :=
  fun a => run (padded a) n t (fun _ => 0)

noncomputable def canonicalFor {ι : Type} [DecidableEq ι] (n : ℕ) (a : Signature ι n) :
    Tree ι n := by
  classical
  exact if h : ∃ t, signature n t = a then Classical.choose h
    else match n with
      | 0 => false
      | _+1 => .inl false

theorem canonical_signature {ι : Type} [DecidableEq ι] (n : ℕ) (t : Tree ι n) :
    signature n (canonicalFor n (signature n t)) = signature n t := by
  classical
  have H : ∃ t', signature n t' = signature n t := ⟨t,rfl⟩
  unfold canonicalFor
  rw [dif_pos H]
  exact Classical.choose_spec H

noncomputable def canonicalTree {ι : Type} [DecidableEq ι]
    (T : Tester ι) (n : ℕ) (ξ : T.Ξ) : Tree ι n :=
  canonicalFor n (signature n (compile T ξ n []))

theorem canonical_matches {ι : Type} [DecidableEq ι] (T : Tester ι) (n : ℕ) (ξ : T.Ξ)
    (ω : ι → ℕ → Bool) :
    run ω n (canonicalTree T n ξ) (fun _ => 0) =
      scan T ξ (fun j k => signedValue (ω j k)) n [] := by
  have H := congrFun (canonical_signature n (compile T ξ n [])) (tableOf n ω)
  rw [canonicalTree]
  change run (padded (tableOf n ω)) n (canonicalFor n (signature n (compile T ξ n [])))
      (fun _ => 0) = run (padded (tableOf n ω)) n (compile T ξ n []) (fun _ => 0) at H
  have C (t : Tree ι n) : run (padded (tableOf n ω)) n t (fun _ => 0) =
      run ω n t (fun _ => 0) := run_local _ _ n t _ (fun i k hk => padded_tableOf n ω i (by simpa using hk))
  rw [C, C] at H
  rw [H]
  exact compile_exact T ξ ω n []

theorem scan_entropyObs_fiber {ι : Type} [DecidableEq ι]
    (T : Tester ι) {d : ι → ι → ℝ} {γ δ : ℝ} (hT : T.IsValid d γ δ) (n : ℕ)
    (ω : ι → ℕ → ℝ) (r : ℕ × Bool) :
    MeasurableSet {ξ : T.Ξ | scan T ξ ω n [] = r} := by
  have sectionM : Measurable (fun ξ : T.Ξ => (ξ,ω)) :=
    measurable_id.prodMk measurable_const
  have hstop := hT.2.2.1.comp sectionM
  have haccept : MeasurableSet {ξ : T.Ξ | T.Accepts ξ ω} := hT.2.1.preimage sectionM
  have hcut : MeasurableSet {ξ : T.Ξ | (scan T ξ ω n []).2 = true} := by
    have H : {ξ : T.Ξ | (scan T ξ ω n []).2 = true} =
        {ξ : T.Ξ | T.Accepts ξ ω} ∩ {ξ : T.Ξ | ((T.stopTime ξ ω : ℕ∞) : ENNReal) ≤ n} := by
      ext ξ
      simp only [mem_setOf_eq, mem_inter_iff, scan_accepted]
      rw [← ENat.toENNReal_coe, ENat.toENNReal_le]
    rw [H]
    exact haccept.inter (measurableSet_le hstop measurable_const)
  have hdur : MeasurableSet {ξ : T.Ξ | (scan T ξ ω n []).1 = r.1} := by
    have H : {ξ : T.Ξ | (scan T ξ ω n []).1 = r.1} =
        {ξ : T.Ξ | min ((T.stopTime ξ ω : ℕ∞) : ENNReal) n = (r.1 : ENNReal)} := by
      ext ξ
      simp only [mem_setOf_eq, ← scan_duration, Nat.cast_inj]
    rw [H]
    exact (hstop.min measurable_const) (measurableSet_singleton _)
  have F : {ξ : T.Ξ | scan T ξ ω n [] = r} =
      {ξ : T.Ξ | (scan T ξ ω n []).1 = r.1} ∩ {ξ : T.Ξ | (scan T ξ ω n []).2 = r.2} := by
    ext ξ
    simp [Prod.ext_iff]
  rw [F]
  refine hdur.inter ?_
  cases E : r.2 with
  | true => simpa [E] using hcut
  | false =>
    convert hcut.compl using 1
    ext ξ
    change (scan T ξ ω n []).2 = false ↔ ¬ (scan T ξ ω n []).2 = true
    cases (scan T ξ ω n []).2 <;> simp

theorem signature_fiber {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {d : ι → ι → ℝ} {γ δ : ℝ} (hT : T.IsValid d γ δ)
    (n : ℕ) (r : Signature ι n) :
    MeasurableSet {ξ : T.Ξ | signature n (compile T ξ n []) = r} := by
  classical
  have E : {ξ : T.Ξ | signature n (compile T ξ n []) = r} =
      ⋂ a : Table ι n, {ξ : T.Ξ | scan T ξ (fun i k => signedValue (padded a i k)) n [] = r a} := by
    ext ξ
    simp only [mem_setOf_eq,mem_iInter,funext_iff,signature]
    simp_rw [show ∀ a : Table ι n, run (padded a) n (compile T ξ n []) (fun _ => 0) =
      scan T ξ (fun i k => signedValue (padded a i k)) n [] from fun a => compile_exact T ξ _ n []]
  rw [E]
  exact MeasurableSet.iInter fun a => scan_entropyObs_fiber T hT n _ _

theorem canonicalTree_preimage {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {d : ι → ι → ℝ} {γ δ : ℝ} (hT : T.IsValid d γ δ)
    (n : ℕ) (A : Set (Tree ι n)) : MeasurableSet (canonicalTree T n ⁻¹' A) := by
  classical
  have E : canonicalTree T n ⁻¹' A =
      ⋃ t : Tree ι n, ⋃ (_ : canonicalFor n (signature n t) ∈ A),
         {ξ : T.Ξ | signature n (compile T ξ n []) = signature n t} := by
    ext ξ
    simp only [mem_preimage,mem_iUnion,mem_setOf_eq,exists_prop]
    constructor
    · intro h
      exact ⟨compile T ξ n [],h,rfl⟩
    · rintro ⟨t,h,H⟩
      simpa only [canonicalTree,H] using h
  rw [E]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => signature_fiber T hT n _

end MetricMinTest.Adapt
end

section

open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest.Adapt

noncomputable def expectation {J : Type} [Fintype J] [DecidableEq J] (p : J → ℝ) (F : (J → Bool) → ℝ) : ℝ :=
  ∑ a, productBinaryMass p a * F a

def complementFill {J : Type} [DecidableEq J] (k : J) (b : Bool)
    (a : {j : J // j ≠ k} → Bool) (j : J) : Bool :=
  if h : j = k then b else a ⟨j,h⟩

def splitCoordinate {J : Type} [DecidableEq J] (k : J) :
    (J → Bool) ≃ Bool × ({j : J // j ≠ k} → Bool) where
  toFun := fun a => (a k, fun j => a j)
  invFun := fun a => complementFill k a.1 a.2
  left_inv := by
    intro a; funext j
    by_cases h : j=k <;> simp [complementFill,h]
  right_inv := by
    rintro ⟨b,a⟩
    apply Prod.ext
    · simp [complementFill]
    · funext j
      simp [complementFill,j.property]

theorem split_mass {J : Type} [Fintype J] [DecidableEq J] (p : J → ℝ)
    (k : J) (b : Bool) (a : {j : J // j ≠ k} → Bool) :
    productBinaryMass p (complementFill k b a) =
      binaryMass (p k) b * productBinaryMass (fun j : {j : J // j ≠ k} => p j) a := by
  classical
  unfold productBinaryMass
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have E : complementFill k b a k = b := by simp [complementFill]
  rw [E]
  congr 1
  rw [Finset.prod_subtype (Finset.univ.erase k) (p := fun j : J => j ≠ k)
    (by intro j; simp) (fun j => binaryMass (p j) (complementFill k b a j))]
  apply Finset.prod_congr rfl
  intro j _
  simp [complementFill,j.property]

theorem expectation_split {J : Type} [Fintype J] [DecidableEq J] (p : J → ℝ)
    (k : J) (F : (J → Bool) → ℝ) :
    expectation p F = ∑ b : Bool, binaryMass (p k) b *
      expectation (fun j : {j : J // j ≠ k} => p j) (fun a => F (complementFill k b a)) := by
  let e := splitCoordinate k
  unfold expectation
  calc
    _ = ∑ a : Bool × ({j : J // j ≠ k} → Bool), productBinaryMass p (e.symm a) * F (e.symm a) :=
      (e.symm.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change productBinaryMass p (complementFill k b a) * F (complementFill k b a) = _
      rw [split_mass, mul_assoc]

theorem expectation_onebit {J : Type} [Fintype J] [DecidableEq J] (p : J → ℝ)
    (k : J) (F : Bool → (J → Bool) → ℝ)
    (hF : ∀ b a a', (∀ j, j ≠ k → a j = a' j) → F b a = F b a') :
    expectation p (fun a => F (a k) a) = ∑ b : Bool, binaryMass (p k) b * expectation p (F b) := by
  rw [expectation_split p k]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [expectation_split p k]
  let C := expectation (fun j : {j : J // j ≠ k} => p j)
    (fun a => F b (complementFill k b a))
  have H (b' : Bool) : expectation (fun j : {j : J // j ≠ k} => p j)
    (fun a => F b (complementFill k b' a)) = C := by
    unfold expectation C
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply hF
    intro j hj
    simp [complementFill,hj]
  have G : expectation (fun j : {j : J // j ≠ k} => p j)
      (fun a => F (complementFill k b a k) (complementFill k b a)) = C := by
    simp only [show ∀ a', complementFill k b a' k = b from fun a' => by simp [complementFill]]
    rfl
  rw [G]
  simp_rw [H]
  rw [← Finset.sum_mul, binary_sum, one_mul]

theorem run_no_old_reads {ι : Type} [DecidableEq ι] (ω ω' : ι → ℕ → Bool) :
    ∀ (n : ℕ) (t : Tree ι n) (c : ι → ℕ),
      (∀ j k, c j ≤ k → ω j k = ω' j k) → run ω n t c = run ω' n t c := by
  intro n
  induction n with
  | zero => intro t c h; rfl
  | succ n ih =>
    intro t c h
    rcases t with b|⟨j,t⟩
    · rfl
    · have he := h j (c j) le_rfl
      simp only [run,he]
      rw [ih]
      intro i k hk
      apply h i k
      by_cases hi : i=j
      · subst i
        simp only [Function.update_self] at hk
        omega
      · rwa [Function.update_of_ne hi] at hk

theorem expectation_const {J : Type} [Fintype J] [DecidableEq J] (p : J → ℝ) (v : ℝ) :
    expectation p (fun _ => v) = v := by
  unfold expectation
  rw [← Finset.sum_mul, product_mass_sums_one, one_mul]

theorem distribution_of_run {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (N : ℕ) :
    ∀ (n : ℕ) (t : Tree ι n) (c : ι → ℕ), (∀ j, c j+n ≤ N) →
      ∀ (F : ℕ × Bool → ℝ),
      expectation (fun i : ι × Fin N => p i.1) (fun a => F (run (padded a) n t c)) =
        ∑ a : Path n, mass p n t a * F (duration n t a, accepted n t a) := by
  intro n
  induction n with
  | zero =>
    intro t c hc F
    simp [run,duration,accepted,mass,expectation_const]
  | succ n ih =>
    intro t c hc F
    rcases t with b|⟨j,t⟩
    · rw [show (fun a : Table ι N => F (run (padded a) (n+1) (.inl b) c)) = fun _ => F (0,b) from rfl,
        expectation_const]
      simp only [duration, accepted, ← Finset.sum_mul]
      rw [mass_total p (n+1) (.inl b), one_mul]
    · have hj : c j < N := by have H := hc j; omega
      let k : ι × Fin N := (j,⟨c j,hj⟩)
      let c' := Function.update c j (c j+1)
      let G (b : Bool) (a : Table ι N) : ℝ :=
        F (1 + (run (padded a) n (t b) c').1, (run (padded a) n (t b) c').2)
      have hG : ∀ b a a', (∀ i, i ≠ k → a i = a' i) → G b a = G b a' := by
        intro bit a a' ha
        have L : run (padded a) n (t bit) c' = run (padded a') n (t bit) c' := by
          apply run_no_old_reads
          intro i v hv
          by_cases H : v < N
          · simp only [padded,H,dif_pos]
            apply ha
            intro eq
            have hi : i=j := congrArg Prod.fst eq
            subst i
            have hv' : v = c j := congrArg (fun x : ι × Fin N => x.2.val) eq
            simp only [c',Function.update_self] at hv
            omega
          · simp [padded,H]
        simp only [G,L]
      have hF : (fun a : Table ι N => F (run (padded a) (n+1) (.inr (j,t)) c)) =
          fun a => G (a k) a := by
        funext a
        simp only [run,G,c',padded,hj,dif_pos,k]
      have h' (i : ι) : c' i+n ≤ N := by
        by_cases H : i=j
        · subst i
          simp only [c',Function.update_self]
          have L := hc j
          omega
        · simp only [c',Function.update_of_ne H]
          have L := hc i
          omega
      rw [hF, expectation_onebit _ k G hG, path_split]
      apply Finset.sum_congr rfl
      intro b _
      change binaryMass (p j) b * _ = _
      have H := ih (t b) c' h' (fun s => F (1+s.1,s.2))
      rw [show G b = (fun a : Table ι N => (fun s : ℕ × Bool => F (1+s.1,s.2)) (run (padded a) n (t b) c')) from rfl, H]
      simp only [mass,duration,accepted,bitHead,Fin.cons_zero,tail_cons,Finset.mul_sum,mul_assoc]

end MetricMinTest.Adapt
end

section

namespace MetricDeltaBound

theorem log_lower {δ : ℝ} (hd0 : 0 < δ) (hd1 : δ ≤ 1 / 4) :
    Real.log (1 / δ) / 4 ≤ (1 - 2 * δ) * Real.log ((1 - δ) / δ) := by
  have hn : 0 < 1 - δ := by linarith
  have hr : 0 < (1 - δ) / δ := div_pos hn hd0
  have hsq : δ ≤ (1 - δ) ^ 2 := by
    nlinarith [sq_nonneg δ]
  have hratio : 1 / δ ≤ ((1 - δ) / δ) ^ 2 := by
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hd0 2)).2
    calc
      1 / δ * δ ^ 2 = δ := by field_simp
      _ ≤ _ := hsq
  have hl := Real.log_le_log (div_pos (by norm_num : (0 : ℝ) < 1) hd0) hratio
  rw [Real.log_pow] at hl
  have hlog : 0 ≤ Real.log ((1 - δ) / δ) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hd0).2
    linarith
  calc
    Real.log (1 / δ) / 4 ≤ (1 / 2) * Real.log ((1 - δ) / δ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hlog

theorem delta_lower {δ : ℝ} (hd0 : 0 < δ) (hd1 : δ ≤ 1 / 4) :
    Real.log (1 / δ) / 4 ≤ MetricMinTest.Ddelta δ := by
  have hn : 0 < 1 - δ := by linarith
  have hdiv : δ / (1 - δ) = ((1 - δ) / δ)⁻¹ := by
    field_simp
  have heq : MetricMinTest.Ddelta δ = (1 - 2 * δ) * Real.log ((1 - δ) / δ) := by
    unfold MetricMinTest.Ddelta LimitedPriceChanges.LowerBound.klBer
    rw [show 1 - (1 - δ) = δ by ring, hdiv, Real.log_inv]
    ring
  rw [heq]
  exact log_lower hd0 hd1

end MetricDeltaBound
end

section

open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest.Adapt

noncomputable def acceptance {ι : Type} (p : ι → ℝ) (n : ℕ) (t : Tree ι n) : ℝ :=
  ∑ a, mass p n t a * (if accepted n t a then 1 else 0)

theorem divergence_tangent {ι : Type} {p q : ι → ℝ}
    (hp : ∀ i,p i ∈ Ioo (0:ℝ) 1) (hq : ∀ i,q i ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (t : Tree ι n) (L r : ℝ) (hr : 0 < r) :
    L * acceptance p n t - Real.log r -
      ((1 + (Real.exp L - 1) * acceptance q n t)/r - 1) ≤ divergence p q n t := by
  let f (a : Path n) : ℝ := if accepted n t a then 1 else 0
  let R := ∑ a, mass q n t a * Real.exp (L*f a)
  have RV : 0 < R := Finset.sum_pos (fun a _ => mul_pos (mass_pos hq n t a) (Real.exp_pos _))
    Finset.univ_nonempty
  have H := finite_variational_lower (mass p n t) (mass q n t) (fun a => L*f a)
    (mass_pos hp n t) (mass_pos hq n t) (mass_total p n t)
  have E : (∑ a, mass p n t a * (L*f a)) = L * acceptance p n t := by
    unfold acceptance
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    unfold f
    ring
  have B : R = 1 + (Real.exp L - 1) * acceptance q n t := by
    unfold R acceptance
    calc
      _ = ∑ a, (mass q n t a + (Real.exp L-1)*(mass q n t a * f a)) := by
        apply Finset.sum_congr rfl
        intro a _
        cases h : accepted n t a <;> simp [f,h] <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, mass_total]
  have D := Real.log_le_sub_one_of_pos (div_pos RV hr)
  rw [Real.log_div RV.ne' hr.ne', B] at D
  rw [E,show (∑ a, mass q n t a * Real.exp (L*f a)) = R from rfl,B] at H
  unfold divergence
  linarith

theorem delta_tangent_lower {δ a b η : ℝ} (hd0 : 0 < δ) (hd1 : δ ≤ 1/4)
    (ha : 1 - δ - η ≤ a) (hb : b ≤ δ) :
    let r := (1-δ)/δ
    let L := 2*Real.log r
    MetricMinTest.Ddelta δ - L*η ≤
      L*a - Real.log r - ((1 + (Real.exp L-1)*b)/r-1) := by
  dsimp only
  let r := (1-δ)/δ
  let L := 2*Real.log r
  have hn : 0 < 1-δ := by linarith
  have hr : 0 < r := div_pos hn hd0
  have r1 : 1 ≤ r := (le_div_iff₀ hd0).2 (by linarith)
  have l0 : 0 ≤ L := mul_nonneg (by norm_num) (Real.log_nonneg r1)
  have eL : Real.exp L = r^2 := by
    unfold L
    rw [show (2:ℝ) = 1+1 by norm_num, add_mul,one_mul,Real.exp_add,Real.exp_log hr,pow_two]
  have e1 : 0 ≤ Real.exp L-1 := by rw [eL]; nlinarith
  have hZ : (1+(Real.exp L-1)*δ)/r = 1 := by
    rw [eL]
    apply (div_eq_iff hr.ne').2
    unfold r
    field_simp
    ring
  have hQ : (1+(Real.exp L-1)*b)/r ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left hb e1
    calc
      _ ≤ (1+(Real.exp L-1)*δ)/r := div_le_div_of_nonneg_right (by linarith) hr.le
      _ = _ := hZ
  have hD : MetricMinTest.Ddelta δ = (1-2*δ)*Real.log r := by
    have H : δ/(1-δ)=r⁻¹ := by unfold r; field_simp
    unfold MetricMinTest.Ddelta LimitedPriceChanges.LowerBound.klBer
    rw [show 1-(1-δ)=δ by ring,H,Real.log_inv]
    change (1-δ)*Real.log r + δ * -Real.log r = _
    ring
  change MetricMinTest.Ddelta δ - L*η ≤
    L*a - Real.log r - ((1 + (Real.exp L-1)*b)/r-1)
  rw [hD]
  have HA := mul_le_mul_of_nonneg_left ha l0
  dsimp only [L] at HA hQ ⊢
  linarith only [HA,hQ]

end MetricMinTest.Adapt
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest.Adapt

def finiteObsEquiv (ι : Type) (n : ℕ) :
    (ι × Fin n) ≃ Observations (fun _ : ι => n) where
  toFun := fun a => ⟨a.1,a.2⟩
  invFun := fun a => (a.1,a.2)
  left_inv := by rintro ⟨a,b⟩; rfl
  right_inv := by rintro ⟨a,b⟩; rfl

def tableCylinder {ι : Type} (n : ℕ) (a : Table ι n) : Set (ι → ℕ → ℝ) :=
  observationCylinder (fun _ : ι => n) (a ∘ (finiteObsEquiv ι n).symm)

theorem tableCylinder_probability {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (p : ι → ℝ) (hp : ∀ i,p i ∈ Icc (0:ℝ) 1) (a : Table ι n) :
    streamLaw (signedInstance p hp) (tableCylinder n a) =
      ENNReal.ofReal (productBinaryMass (fun i : ι × Fin n => p i.1) a) := by
  rw [tableCylinder, cylinder_probability]
  congr 1
  unfold productBinaryMass
  exact (finiteObsEquiv ι n).symm.prod_comp (fun i => binaryMass (p i.1) (a i))

theorem tableCylinder_disjoint {ι : Type} (n : ℕ) {a b : Table ι n} (h : a ≠ b) :
    Disjoint (tableCylinder n a) (tableCylinder n b) := by
  apply cylinders_disjoint
  intro E
  apply h
  funext i
  exact congrFun E ((finiteObsEquiv ι n) i)

theorem tableCylinder_cover {ι : Type} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i,p i ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ∀ᵐ ω ∂streamLaw (signedInstance p hp), ∃ a : Table ι n, ω ∈ tableCylinder n a := by
  filter_upwards [signed_stream_ae p hp] with ω H
  obtain ⟨obs,hobs⟩ := exists_observation (fun _ => n) H
  refine ⟨obs ∘ finiteObsEquiv ι n,?_⟩
  simpa only [tableCylinder,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using hobs

theorem scan_matches_cylinder {ι : Type} [DecidableEq ι]
    (T : Tester ι) (n : ℕ) (ξ : T.Ξ) (ω : ι → ℕ → ℝ) (a : Table ι n)
    (ha : ω ∈ tableCylinder n a) :
    scan T ξ ω n [] = run (padded a) n (canonicalTree T n ξ) (fun _ => 0) := by
  rw [canonical_matches]
  apply scan_local
  intro i k hk
  have B : k < n := by simpa using hk
  have H := ha i ⟨k,B⟩
  simpa [padded,B,finiteObsEquiv] using H

def treeFiber {ι : Type} [DecidableEq ι] (T : Tester ι) (n : ℕ) (t : Tree ι n) : Set T.Ξ :=
  {ξ | canonicalTree T n ξ = t}

noncomputable def treeWeight {ι : Type} [DecidableEq ι] (T : Tester ι) (n : ℕ) (t : Tree ι n) : ℝ :=
  (T.μξ (treeFiber T n t)).toReal

theorem weight_pos {ι : Type} [DecidableEq ι] (T : Tester ι) (n : ℕ) (t : Tree ι n) :
    0 ≤ treeWeight T n t := ENNReal.toReal_nonneg

theorem fiber_measurable {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {d : ι → ι → ℝ} {γ δ : ℝ} (hT : T.IsValid d γ δ) (n : ℕ) (t : Tree ι n) :
    MeasurableSet (treeFiber T n t) :=
  canonicalTree_preimage T hT n {t}

theorem weight_total {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {d : ι → ι → ℝ} {γ δ : ℝ} (hT : T.IsValid d γ δ) (n : ℕ) :
    (∑ t, treeWeight T n t) = 1 := by
  classical
  letI : IsProbabilityMeasure T.μξ := hT.1
  have hD : Pairwise (fun a b => Disjoint (treeFiber T n a) (treeFiber T n b)) := by
    intro a b hab
    exact disjoint_left.2 fun ξ hξ hξ' => hab (hξ.symm.trans hξ')
  have E : ⋃ t, treeFiber T n t = univ := by ext ξ; simp [treeFiber]
  have H := measure_iUnion (μ := T.μξ) hD (fiber_measurable T hT n)
  rw [E,measure_univ,tsum_fintype] at H
  have R := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_sum (fun t _ => measure_ne_top _ _),ENNReal.toReal_one] at R
  exact R.symm

theorem finite_joint_law {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {d : ι → ι → ℝ} {γ δ : ℝ} (hT : T.IsValid d γ δ) (n : ℕ)
    (p : ι → ℝ) (hp : ∀ i,p i ∈ Icc (0:ℝ) 1) (F : ℕ × Bool → ℝ) (hF : ∀ a, 0 ≤ F a) :
    (∫⁻ x, ENNReal.ofReal (F (scan T x.1 x.2 n []))
      ∂(T.μξ.prod (streamLaw (signedInstance p hp)))) =
      ENNReal.ofReal (∑ t, treeWeight T n t * (∑ a : Path n,
        mass p n t a * F (duration n t a, accepted n t a))) := by
  classical
  letI : IsProbabilityMeasure T.μξ := hT.1
  let V := streamLaw (signedInstance p hp)
  let μ := T.μξ.prod V
  let C (k : Tree ι n × Table ι n) : Set (T.Ξ × (ι → ℕ → ℝ)) :=
    treeFiber T n k.1 ×ˢ tableCylinder n k.2
  let m (k : Tree ι n × Table ι n) := F (run (padded k.2) n k.1 (fun _ => 0))
  have Cmeas (k : Tree ι n × Table ι n) : MeasurableSet (C k) :=
    (fiber_measurable T hT n k.1).prod (cylinder_measurable _ _)
  have AE : ∀ᵐ x ∂μ, ∃ a : Table ι n, x.2 ∈ tableCylinder n a := by
    have H := tableCylinder_cover p hp n
    apply (Measure.ae_prod_iff_ae_ae (μ := T.μξ) (ν := V) ?_).2
    · exact Filter.Eventually.of_forall fun _ => H
    · have hM : MeasurableSet (⋃ a : Table ι n, tableCylinder n a) :=
        MeasurableSet.iUnion (fun _ => cylinder_measurable _ _)
      convert hM.preimage measurable_snd using 1
      ext z; simp
  have eqAE : (fun x : T.Ξ × (ι → ℕ → ℝ) => ENNReal.ofReal (F (scan T x.1 x.2 n []))) =ᵐ[μ]
      fun x => ∑ k, (C k).indicator (fun _ => ENNReal.ofReal (m k)) x := by
    filter_upwards [AE] with x hx
    obtain ⟨a,ha⟩ := hx
    let k0 := (canonicalTree T n x.1,a)
    have H : x ∈ C k0 := ⟨rfl,ha⟩
    rw [Finset.sum_eq_single k0 (fun k _ hk => ?_) (by simp)]
    · rw [indicator_of_mem H]
      simp only [m,k0]
      rw [scan_matches_cylinder T n x.1 x.2 a ha]
    · apply indicator_of_notMem
      rintro ⟨hc,hd⟩
      apply hk
      apply Prod.ext
      · exact hc.symm
      · by_contra hab
        exact (disjoint_left.1 (tableCylinder_disjoint n hab) hd ha)
  change (∫⁻ x, _ ∂μ) = _
  rw [lintegral_congr_ae eqAE, lintegral_finsetSum _ (fun k _ => (measurable_const.indicator (Cmeas k)))]
  have Hlin (k : Tree ι n × Table ι n) := lintegral_indicator_const (μ := μ) (Cmeas k) (ENNReal.ofReal (m k))
  simp_rw [Hlin]
  have Cm (k : Tree ι n × Table ι n) : μ (C k) =
        ENNReal.ofReal (treeWeight T n k.1 * productBinaryMass (fun i : ι × Fin n => p i.1) k.2) := by
    unfold μ C V treeWeight
    rw [Measure.prod_prod,tableCylinder_probability, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [Cm]
  have Em (k : Tree ι n × Table ι n) : ENNReal.ofReal (m k) *
      ENNReal.ofReal (treeWeight T n k.1 * productBinaryMass (fun i : ι × Fin n => p i.1) k.2) =
      ENNReal.ofReal (m k * (treeWeight T n k.1 * productBinaryMass (fun i : ι × Fin n => p i.1) k.2)) :=
    (ENNReal.ofReal_mul (hF _)).symm
  simp_rw [Em]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hF _) (mul_nonneg (weight_pos T n k.1)
    (product_mass_nonneg _ (fun i => hp i.1) k.2)))]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [← distribution_of_run p n n t (fun _ => 0) (by simp) F,expectation,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [Prod.fst, Prod.snd]
  ring

end MetricMinTest.Adapt
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem finite_test_KL_support {I : Type} [Fintype I] [DecidableEq I] (p q : I → ℝ)
    (hp : ∀ i, p i ∈ Ioo (0:ℝ) 1) (hq : ∀ i, q i ∈ Ioo (0:ℝ) 1)
    (f : (I → Bool) → ℝ) (hf : ∀ obs, f obs=0 ∨ f obs=1) (L : ℝ) :
    L*(∑ obs, productBinaryMass p obs*f obs) -
      (Real.log 2 + (1+(Real.exp L-1)*(∑ obs, productBinaryMass q obs*f obs))/2-1)
      ≤ ∑ i, bitKL (p i) (q i) := by
  let P := productBinaryMass p
  let Q := productBinaryMass q
  let R := ∑ obs, Q obs*Real.exp (L*f obs)
  have PP (obs : I → Bool) : 0 < P obs := Finset.prod_pos fun i _ => binary_mass_pos (hp i) _
  have QQ (obs : I → Bool) : 0 < Q obs := Finset.prod_pos fun i _ => binary_mass_pos (hq i) _
  have Rp : 0 < R := Finset.sum_pos (fun obs _ => mul_pos (QQ obs) (Real.exp_pos _)) Finset.univ_nonempty
  have H := finite_variational_lower P Q (fun obs => L*f obs) PP QQ (product_mass_sums_one p)
  have K : (∑ obs, P obs*Real.log (P obs/Q obs)) = ∑ i, bitKL (p i) (q i) := finite_product_KL p q hp hq
  have E : (∑ obs, P obs*(L*f obs))=L*(∑ obs, P obs*f obs) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have B : R = 1+(Real.exp L-1)*(∑ obs, Q obs*f obs) := by
    unfold R
    calc
      _ = ∑ obs, (Q obs+(Real.exp L-1)*(Q obs*f obs)) := by
        apply Finset.sum_congr rfl
        intro obs _
        rcases hf obs with J|J <;> rw [J] <;> simp <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,show (∑ obs, Q obs)=1 from product_mass_sums_one q]
  have D : Real.log R ≤ Real.log 2+R/2-1 := by
    have H := Real.log_le_sub_one_of_pos (div_pos Rp (by norm_num : (0:ℝ) < 2))
    rw [Real.log_div Rp.ne' (by norm_num : (2:ℝ) ≠ 0)] at H
    linarith
  rw [E,K] at H
  change _ - Real.log R ≤ _ at H
  rw [B] at D H
  linarith

theorem boundary_bitKL_upper {b m : ℕ} {γ : ℝ} {g : ℕ → ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hg : IsGapProfile m γ g) (x j : Fin m → Fin b) :
    bitKL (nullProbability γ) (boundaryProbability g x j) ≤ 2*(g (lev j x))^2 := by
  let p := nullProbability γ
  let q := boundaryProbability g x j
  have hp : p ∈ Ioo (0:ℝ) 1 := by
    dsimp [p,nullProbability]
    exact ⟨by linarith [hγ.1],by linarith [hγ.2]⟩
  have D := gap_at_depth hg j x
  have G := gap_at_depth_nonneg hg (lev_le_depth j x)
  have H := finite_gap_antitone hg (Nat.zero_le (lev j x)) (lev_le_depth j x)
  rw [hg.1] at H
  have qmin : (1:ℝ)/2 ≤ q := by dsimp [q,boundaryProbability]; linarith
  have qmax : q ≤ (5:ℝ)/8 := by dsimp [q,boundaryProbability]; linarith [hγ.2]
  have hq : q ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have eq : p-q=g (lev j x)/2 := by dsimp [p,q,nullProbability,boundaryProbability]; linarith
  refine (bitKL_chi_upper hp hq).trans ?_
  have qp : 0 < q*(1-q) := mul_pos hq.1 (sub_pos.mpr hq.2)
  have ql : 1/8 ≤ q*(1-q) := by
    have LL := mul_le_mul (by linarith : (1:ℝ)/2 ≤ q) (by linarith : (3:ℝ)/8 ≤ 1-q)
      (by norm_num : 0 ≤ (3:ℝ)/8) hq.1.le
    linarith
  apply (div_le_iff₀ qp).2
  rw [eq]
  nlinarith only [mul_le_mul_of_nonneg_left ql (sq_nonneg (g (lev j x)))]

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem weighted_total_pos {ι : Type} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (a : ι → ι → ℝ) (h0 : ∀ j, 0 ≤ w j)
    (h : ∀ i, 1 ≤ ∑ j,w j*a i j) : 0 < ∑ j,w j := by
  classical
  by_contra! R
  let i : ι := Classical.choice inferInstance
  have E (j : ι) : w j=0 := by
    have H := Finset.single_le_sum (f:=w) (fun k _ => h0 k) (Finset.mem_univ j)
    exact le_antisymm (H.trans R) (h0 j)
  have F := h i
  norm_num [E] at F

theorem compact_cover_minimum {ι : Type} [Fintype ι] (a : ι → ι → ℝ)
    (w0 : ι → ℝ) (h0 : ∀ j, 0≤ w0 j) (hf : ∀ i, 1≤ ∑ j,w0 j*a i j) :
    ∃ w : ι → ℝ, (∀ j, 0≤ w j) ∧ (∀ i, 1≤ ∑ j,w j*a i j) ∧
      ∑ j,w j = sInf {y : ℝ | ∃ u : ι → ℝ, (∀ j, 0≤ u j) ∧ (∑ j,u j)=y ∧
        ∀ i, 1≤ ∑ j,u j*a i j} := by
  classical
  let X := ι → ℝ
  let cost (w : X) := ∑ j,w j
  let feasible (w : X) : Prop := (∀ j, 0≤ w j) ∧ ∀ i, 1≤ ∑ j,w j*a i j
  let F : Set X := {w | feasible w}
  let K : Set X := Icc (fun _ => 0) (fun _ => cost w0) ∩ F
  have B (w : X) (hw : ∀ j, 0≤ w j) (j : ι) : w j ≤ cost w :=
    Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
  have K0 : w0 ∈ K := ⟨⟨h0,B w0 h0⟩,h0,hf⟩
  have closedF : IsClosed F := by
    have E : F = (⋂ j : ι, {w : X | 0 ≤ w j}) ∩ (⋂ i : ι, {w : X | 1 ≤ ∑ j,w j*a i j}) := by
      ext w
      simp [F,feasible]
    rw [E]
    refine (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_iInter fun i => isClosed_le continuous_const ?_)
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  have compactK : IsCompact K := isCompact_Icc.inter_right closedF
  have C : Continuous cost := continuous_finset_sum _ fun j _ => continuous_apply j
  obtain ⟨v,hv,hmin⟩ := compactK.exists_isMinOn ⟨w0,K0⟩ C.continuousOn
  have v0 : ∀ j, 0≤ v j := hv.2.1
  have vf : ∀ i, 1≤ ∑ j,v j*a i j := hv.2.2
  have LB (w : X) (hw : feasible w) : cost v ≤ cost w := by
    by_cases H : cost w ≤ cost w0
    · exact hmin ⟨⟨hw.1,fun j => (B w hw.1 j).trans H⟩,hw⟩
    · exact (hmin K0).trans (le_of_not_ge H)
  let A : Set ℝ := {y | ∃ u : X, (∀ j, 0≤ u j) ∧ cost u=y ∧ ∀ i, 1≤ ∑ j,u j*a i j}
  have vA : cost v ∈ A := ⟨v,v0,rfl,vf⟩
  have bdd : BddBelow A := ⟨cost v, by
    rintro y ⟨u,hu,rfl,hfu⟩
    exact LB u ⟨hu,hfu⟩⟩
  refine ⟨v,v0,vf,?_⟩
  change cost v = sInf A
  exact le_antisymm (le_csInf ⟨_,vA⟩ (by rintro _ ⟨u,hu,rfl,hfu⟩; exact LB u ⟨hu,hfu⟩)) (csInf_le bdd vA)

theorem infoWorkload_attained {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ w : ι → ℝ, (∀ j, 0≤ w j) ∧ (∀ i, 1≤ ∑ j,w j*(max (γ-d i j) 0)^2) ∧
      ∑ j,w j = infoWorkload d γ := by
  classical
  let a (i j : ι) := (max (γ-d i j) 0)^2
  let w (_ : ι) := (γ^2)⁻¹
  have wp (j : ι) : 0≤ w j := by unfold w; positivity
  have E (i : ι) : w i*a i i=1 := by
    unfold w a
    rw [hd.1 i, sub_zero, max_eq_left hγ.le,inv_mul_cancel₀ (pow_ne_zero _ hγ.ne')]
  have F (i : ι) : 1≤ ∑ j,w j*a i j := by
    rw [←E i]
    exact Finset.single_le_sum (f:=fun j => w j*a i j)
      (fun j (_ : j∈Finset.univ) => mul_nonneg (wp j) (by unfold a; positivity))
      (Finset.mem_univ i)
  exact compact_cover_minimum a w wp F

end MetricMinTest
end

section

open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem lower_metric_nonneg {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d) (i j : ι) :
    0 ≤ d i j := by
  have H := hd.2.2 i j i
  rw [hd.1 i, ← hd.2.1 i j] at H
  linarith

noncomputable def clippedMean {ι : Type} (d : ι → ι → ℝ) (γ ε : ℝ) (i j : ι) : ℝ :=
  min γ (d j i - ε)

noncomputable def clippedProb {ι : Type} (d : ι → ι → ℝ) (γ ε : ℝ) (i j : ι) : ℝ :=
  (1 + clippedMean d γ ε i j) / 2

theorem clipped_mean_mem {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ ε : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hε : ε ∈ Icc (0:ℝ) (1/4)) (i j : ι) :
    clippedMean d γ ε i j ∈ Icc (-(1/4):ℝ) (1/4) := by
  unfold clippedMean
  exact ⟨le_min (by linarith [hγ.1]) (by linarith [lower_metric_nonneg hd j i, hε.2]),
    (min_le_left _ _).trans hγ.2⟩

theorem clipped_prob_mem {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ ε : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hε : ε ∈ Icc (0:ℝ) (1/4)) (i j : ι) :
    clippedProb d γ ε i j ∈ Ioo (0:ℝ) 1 := by
  have H := clipped_mean_mem hd hγ hε i j
  unfold clippedProb
  exact ⟨by linarith [H.1], by linarith [H.2]⟩

noncomputable def clippedInstance {ι : Type} (d : ι → ι → ℝ) (hd : IsPseudometric d)
    {γ ε : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hε : ε ∈ Icc (0:ℝ) (1/4)) (i : ι) : Instance ι :=
  signedInstance (clippedProb d γ ε i) fun j => Ioo_subset_Icc_self (clipped_prob_mem hd hγ hε i j)

theorem clipped_instance_mean {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ ε : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hε : ε ∈ Icc (0:ℝ) (1/4)) (i j : ι) :
    (clippedInstance d hd hγ hε i).mean j = clippedMean d γ ε i j := by
  unfold clippedInstance
  rw [signed_instance_mean]
  unfold clippedProb
  ring

theorem clipped_instance_class {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ ε : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hε : ε ∈ Icc (0:ℝ) (1/4)) (i : ι) :
    InClass d (clippedInstance d hd hγ hε i) := by
  intro x y
  rw [clipped_instance_mean, clipped_instance_mean, abs_le]
  have hxy := hd.2.2 x y i
  have hyx := hd.2.2 y x i
  rw [hd.2.1 y x] at hyx
  have h0 := lower_metric_nonneg hd x y
  dsimp [clippedMean]
  rcases le_total γ (d x i - ε) with hx|hx <;>
    rcases le_total γ (d y i - ε) with hy|hy
  · rw [min_eq_left hx, min_eq_left hy]; constructor <;> linarith
  · rw [min_eq_left hx, min_eq_right hy]; constructor <;> linarith
  · rw [min_eq_right hx, min_eq_left hy]; constructor <;> linarith
  · rw [min_eq_right hx, min_eq_right hy]; constructor <;> linarith

theorem clipped_instance_violating {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ ε : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hε : ε ∈ Icc (0:ℝ) (1/4)) (hε0 : 0 < ε) (i : ι) :
    IsViolating (clippedInstance d hd hγ hε i) := by
  refine ⟨i, ?_⟩
  rw [clipped_instance_mean, clippedMean, hd.1 i]
  exact (min_le_right _ _).trans_lt (by linarith)

theorem clipped_probability_kl {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ ε : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hε : ε ∈ Icc (0:ℝ) (1/4)) (i j : ι) :
    bitKL ((1+γ)/2) (clippedProb d γ ε i j) ≤ 2 * (max (γ + ε - d i j) 0)^2 := by
  let q := clippedProb d γ ε i j
  have hq : q ∈ Ioo (0:ℝ) 1 := clipped_prob_mem hd hγ hε i j
  have hp : (1+γ)/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  have H := clipped_mean_mem hd hγ hε i j
  have qmin : 3/8 ≤ q := by dsimp [q,clippedProb]; linarith [H.1]
  have qmax : q ≤ 5/8 := by dsimp [q,clippedProb]; linarith [H.2]
  have hden : 1/8 ≤ q*(1-q) := by
    have hh := mul_le_mul qmin (show 3/8 ≤ 1-q by linarith)
      (by norm_num : (0:ℝ) ≤ 3/8) hq.1.le
    linarith
  have hpos : 0 < q*(1-q) := by linarith
  have hdiff : (1+γ)/2-q = max (γ+ε-d i j) 0 / 2 := by
    dsimp [q,clippedProb,clippedMean]
    rw [hd.2.1 j i]
    rcases le_total γ (d i j-ε) with h|h
    · rw [min_eq_left h,max_eq_right (by linarith)]; ring
    · rw [min_eq_right h,max_eq_left (by linarith)]; ring
  exact (bitKL_chi_upper hp hq).trans <| (div_le_iff₀ hpos).2 (by
    rw [hdiff]
    nlinarith only [mul_le_mul_of_nonneg_left hden (sq_nonneg (max (γ+ε-d i j) 0))])

end MetricMinTest
end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest.Adapt

noncomputable def mixedAcceptance {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (p : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ t, treeWeight T n t * acceptance p n t

noncomputable def mixedCount {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) (p : ι → ℝ) (n : ℕ) (j : ι) : ℝ :=
  ∑ t, treeWeight T n t * expectedCount p j n t

theorem mixedCount_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (T : Tester ι)
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0:ℝ) 1) (n : ℕ) (j : ι) :
    0 ≤ mixedCount T p n j :=
  Finset.sum_nonneg fun t _ => mul_nonneg (weight_pos T n t) (expectedCount_nonneg hp j n t)

def cutoffEvent {ι : Type} [DecidableEq ι] (T : Tester ι) (n : ℕ) : Set (T.Ξ × (ι → ℕ → ℝ)) :=
  {x | T.Accepts x.1 x.2 ∧ T.stopTime x.1 x.2 ≤ n}

theorem cutoffEvent_meas {ι : Type} [DecidableEq ι] (T : Tester ι)
    {d : ι → ι → ℝ} {γ δ : ℝ} (hT : T.IsValid d γ δ) (n : ℕ) :
    MeasurableSet (cutoffEvent T n) := by
  unfold cutoffEvent
  change MeasurableSet ({x : T.Ξ × (ι → ℕ → ℝ) | T.Accepts x.1 x.2} ∩ {x | T.stopTime x.1 x.2 ≤ n})
  refine hT.2.1.inter ?_
  simpa only [← ENat.toENNReal_coe, ENat.toENNReal_le] using measurableSet_le
    hT.2.2.1 (measurable_const (a := (n : ENNReal)))

theorem cutoff_measure_eq {ι : Type} [Fintype ι] [DecidableEq ι] (T : Tester ι)
    {d : ι → ι → ℝ} {γ δ : ℝ} (hT : T.IsValid d γ δ) (n : ℕ) (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    (T.μξ.prod (streamLaw (signedInstance p hp))) (cutoffEvent T n) =
      ENNReal.ofReal (mixedAcceptance T p n) := by
  let F (a : ℕ × Bool) : ℝ := if a.2 then 1 else 0
  have H := finite_joint_law T hT n p hp F (by intro a; unfold F; split <;> norm_num)
  have E : (fun x : T.Ξ × (ι → ℕ → ℝ) => ENNReal.ofReal (F (scan T x.1 x.2 n []))) =
      (cutoffEvent T n).indicator (fun _ => (1 : ENNReal)) := by
    funext x
    have H := scan_accepted T x.1 x.2 n
    by_cases h : x ∈ cutoffEvent T n
    · simp [F,indicator_of_mem h,H.mpr h]
    · have h' : (scan T x.1 x.2 n []).2 ≠ true := fun h' => h (H.mp h')
      simp [F,indicator_of_notMem h,h']
  rw [E,lintegral_indicator_const (cutoffEvent_meas T hT n),one_mul] at H
  exact H

theorem count_le_expected {ι : Type} [Fintype ι] [DecidableEq ι] (T : Tester ι)
    {d : ι → ι → ℝ} {γ δ : ℝ} (hT : T.IsValid d γ δ) (n : ℕ) (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal (∑ j, mixedCount T p n j) ≤
      ∫⁻ x, ((T.stopTime x.1 x.2 : ℕ∞) : ENNReal) ∂(T.μξ.prod (streamLaw (signedInstance p hp))) := by
  let F (a : ℕ × Bool) : ℝ := (a.1 : ℝ)
  have H := finite_joint_law T hT n p hp F (fun a => Nat.cast_nonneg _)
  have E : (∑ j, mixedCount T p n j) =
      ∑ t, treeWeight T n t * ∑ a : Path n, mass p n t a * F (duration n t a, accepted n t a) := by
    unfold mixedCount
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.mul_sum, expectedCount_total]
  rw [E,← H]
  apply lintegral_mono
  intro x
  simp only [F,ENNReal.ofReal_natCast,scan_duration]
  exact min_le_left _ _

theorem mixed_divergence_lower {ι : Type} [Fintype ι] [DecidableEq ι] (T : Tester ι)
    {d : ι → ι → ℝ} {γ δ η : ℝ} (hT : T.IsValid d γ δ) (hδ : δ ∈ Ioc (0:ℝ) (1/4))
    {p q : ι → ℝ} (hp : ∀ i,p i ∈ Ioo (0:ℝ) 1) (hq : ∀ i,q i ∈ Ioo (0:ℝ) 1) (n : ℕ)
    (ha : 1-δ-η ≤ mixedAcceptance T p n) (hb : mixedAcceptance T q n ≤ δ) :
    Ddelta δ - (2*Real.log ((1-δ)/δ))*η ≤ ∑ j, mixedCount T p n j * bitKL (p j) (q j) := by
  let r := (1-δ)/δ
  let L := 2*Real.log r
  have hr : 0 < r := div_pos (by linarith [hδ.2]) hδ.1
  let A (t : Tree ι n) := acceptance p n t
  let B (t : Tree ι n) := acceptance q n t
  let w := treeWeight T n
  let S (a b : ℝ) := L*a - Real.log r - ((1 + (Real.exp L-1)*b)/r-1)
  have step (t : Tree ι n) : S (A t) (B t) ≤ divergence p q n t :=
    divergence_tangent hp hq n t L r hr
  have sums : ∑ t, w t = 1 := weight_total T hT n
  have E : (∑ t, w t * S (A t) (B t)) = S (mixedAcceptance T p n) (mixedAcceptance T q n) := by
    have E' (a b : ℝ) : S a b = L*a - ((Real.exp L-1)/r)*b - (Real.log r + 1/r - 1) := by
      unfold S; ring
    simp only [E',mul_sub,Finset.sum_sub_distrib]
    have F (x : Tree ι n → ℝ) (c : ℝ) :
        (∑ t, w t * (c*x t)) = c * ∑ t, w t * x t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [F,F,← Finset.sum_mul,sums,one_mul]
    simp only [mul_one,sums,mixedAcceptance,w,A,B]
  have D : (∑ t, w t * divergence p q n t) =
       ∑ j, mixedCount T p n j * bitKL (p j) (q j) := by
    unfold mixedCount
    simp_rw [divergence_eq_counts hp hq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have LB := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => mul_le_mul_of_nonneg_left (step t) (weight_pos T n t))
  rw [E,D] at LB
  exact (delta_tangent_lower hδ.1 hδ.2 ha hb).trans LB

end MetricMinTest.Adapt
end

section

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest
namespace Adapt

theorem cutoff_cover {ι : Type} [DecidableEq ι] (T : Tester ι) :
    (⋃ n, cutoffEvent T n) = {x : T.Ξ × (ι → ℕ → ℝ) | T.Accepts x.1 x.2} := by
  ext x
  simp only [Set.mem_iUnion,cutoffEvent,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,h,_⟩; exact h
  · rintro ⟨k,hn,ha⟩
    exact ⟨k,⟨k,hn,ha⟩,(iInf_le _ k).trans (iInf_le _ hn)⟩

theorem cutoff_mono {ι : Type} [DecidableEq ι] (T : Tester ι) :
    Monotone (cutoffEvent T) := by
  intro m n h x hx
  exact ⟨hx.1,hx.2.trans (by exact_mod_cast h)⟩

theorem positive_acceptance_approx {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {d : ι → ι → ℝ} {γ δ : ℝ} (hT : T.IsValid d γ δ) (hδ : δ ∈ Ioc (0:ℝ) (1/4))
    (p : ι → ℝ) (hp : ∀ i,p i ∈ Icc (0:ℝ) 1) (hP : IsPositive d γ (signedInstance p hp))
    {η : ℝ} (hη : 0 < η) :
    ∃ n, 1-δ-η ≤ mixedAcceptance T p n := by
  let μ := T.μξ.prod (streamLaw (signedInstance p hp))
  have ho : ENNReal.ofReal (1-δ) ≤ μ {x | T.Accepts x.1 x.2} := (hT.2.2.2 _ hP.1).2.2 hP
  rw [← cutoff_cover T, (cutoff_mono T).measure_iUnion] at ho
  by_contra! h
  have H := ho.trans (iSup_le (fun n => (cutoff_measure_eq T hT n p hp).le.trans
    (ENNReal.ofReal_le_ofReal (h n).le)))
  have hp0 : 0 < 1-δ := by linarith [hδ.2]
  rcases ENNReal.ofReal_le_ofReal_iff'.mp H with H|H <;> linarith

theorem negative_acceptance {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Tester ι) {d : ι → ι → ℝ} {γ δ : ℝ} (hT : T.IsValid d γ δ) (hδ : δ ∈ Ioc (0:ℝ) (1/4))
    (p : ι → ℝ) (hp : ∀ i,p i ∈ Icc (0:ℝ) 1)
    (hC : InClass d (signedInstance p hp)) (hN : IsViolating (signedInstance p hp)) (n : ℕ) :
    mixedAcceptance T p n ≤ δ := by
  apply (ENNReal.ofReal_le_ofReal_iff hδ.1.le).mp
  rw [← cutoff_measure_eq T hT n p hp]
  exact (measure_mono (fun _ hx => hx.1)).trans ((hT.2.2.2 _ hC).2.1 hN)

theorem zero_limit_on_interval {f : ℝ → ℝ} (hf : Continuous f) {b a : ℝ}
    (hb : 0 < b) (h : ∀ ε ∈ Ioc 0 b, a ≤ f ε) : a ≤ f 0 := by
  have hc : IsClosed {ε : ℝ | a ≤ f ε} := isClosed_le continuous_const hf
  have H : closure (Ioc 0 b) ⊆ {ε : ℝ | a ≤ f ε} := closure_minimal h hc
  exact H (by rw [closure_Ioc hb.ne]; exact ⟨le_rfl,hb.le⟩)

theorem zero_limit_le_on_interval {f : ℝ → ℝ} (hf : Continuous f) {b a : ℝ}
    (hb : 0 < b) (h : ∀ ε ∈ Ioc 0 b, f ε ≤ a) : f 0 ≤ a := by
  have hc : IsClosed {ε : ℝ | f ε ≤ a} := isClosed_le hf continuous_const
  have H : closure (Ioc 0 b) ⊆ {ε : ℝ | f ε ≤ a} := closure_minimal h hc
  exact H (by rw [closure_Ioc hb.ne]; exact ⟨le_rfl,hb.le⟩)

theorem cover_lower_approx {ι : Type} [Fintype ι] [DecidableEq ι] (T : Tester ι)
    {d : ι → ι → ℝ} (hd : IsPseudometric d) {γ δ : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4))
    (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (hT : T.IsValid d γ δ)
    {p : ι → ℝ} (hp : ∀ i,p i ∈ Ioo (0:ℝ) 1) (hp' : ∀ i,p i=(1+γ)/2)
    {η : ℝ} (n : ℕ) (ha : 1-δ-η ≤ mixedAcceptance T p n) (i : ι) :
    (Ddelta δ - (2*Real.log ((1-δ)/δ))*η)/2 ≤
      ∑ j, mixedCount T p n j * (max (γ - d i j) 0)^2 := by
  let w := mixedCount T p n
  let f (ε : ℝ) := ∑ j, w j*(max (γ + ε - d i j) 0)^2
  have hf : Continuous f := by unfold f; fun_prop
  have H : ∀ ε ∈ Ioc (0:ℝ) (1/4),
      (Ddelta δ - (2*Real.log ((1-δ)/δ))*η)/2 ≤ f ε := by
    intro ε hε
    let q := clippedProb d γ ε i
    have hc : ε ∈ Icc (0:ℝ) (1/4) := ⟨hε.1.le,hε.2⟩
    have hq : ∀ j,q j ∈ Ioo (0:ℝ) 1 := clipped_prob_mem hd hγ hc i
    have hb : mixedAcceptance T q n ≤ δ :=
      negative_acceptance T hT hδ q (fun j => Ioo_subset_Icc_self (hq j))
        (clipped_instance_class hd hγ hc i) (clipped_instance_violating hd hγ hc hε.1 i) n
    have LB := mixed_divergence_lower T hT hδ hp hq n ha hb
    have B : (∑ j, w j * bitKL (p j) (q j)) ≤ 2*f ε := by
      unfold f
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [hp' j,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (clipped_probability_kl hd hγ hc i j) (mixedCount_nonneg T hp n j)
    change _ ≤ ∑ j,w j * bitKL (p j) (q j) at LB
    linarith only [LB,B]
  simpa [f,w] using zero_limit_on_interval hf (by norm_num : (0:ℝ) < 1/4) H

theorem workload_scale {ι : Type} [Fintype ι] {d : ι → ι → ℝ}
    {γ M : ℝ} (hM : 0 < M) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, M ≤ ∑ j,w j * (max (γ - d i j) 0)^2) :
    M * infoWorkload d γ ≤ ∑ j,w j := by
  let s : Set ℝ := {W : ℝ | ∃ v : ι → ℝ, (∀ j, 0 ≤ v j) ∧ (∑ j, v j) = W ∧
    ∀ i, 1 ≤ ∑ j, v j * (max (γ - d i j) 0)^2}
  let v (j : ι) := w j / M
  have V (i : ι) : 1 ≤ ∑ j,v j * (max (γ - d i j) 0)^2 := by
    have L (j : ι) : v j*(max (γ - d i j) 0)^2 = w j*(max (γ - d i j) 0)^2 / M := by
      unfold v
      ring
    simp_rw [L,← Finset.sum_div]
    exact (le_div_iff₀ hM).2 (by simpa using hf i)
  have bd : BddBelow s := ⟨0,by rintro _ ⟨u,hu,rfl,_⟩; exact Finset.sum_nonneg fun _ _ => hu _⟩
  have h := csInf_le bd (show (∑ j,v j) ∈ s from ⟨v,fun j => div_nonneg (hw j) hM.le,rfl,V⟩)
  change infoWorkload d γ ≤ _ at h
  simp_rw [v,← Finset.sum_div] at h
  exact mul_comm M _ ▸ (le_div_iff₀ hM).1 h

theorem baseline_supported {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ : ℝ} (p : ι → ℝ) (hp : ∀ j,p j ∈ Icc (0:ℝ) 1) (he : ∀ j,p j=(1+γ)/2) :
    IsPositive d γ (signedInstance p hp) := by
  have H (j : ι) : (signedInstance p hp).mean j = γ := by rw [signed_instance_mean,he]; ring
  exact ⟨fun i j => by simpa [H] using lower_metric_nonneg hd i j, fun i => by rw [H]⟩

theorem baseline_matches {ι : Type} {γ : ℝ} (p : ι → ℝ) (hp : ∀ j,p j ∈ Icc (0:ℝ) 1)
    (he : ∀ j,p j=(1+γ)/2) (P : Instance ι) (hP : ∀ j, P.law j = signedBernoulli γ) :
    P = signedInstance p hp := by
  have H : P.law = (signedInstance p hp).law := by
    funext j
    rw [hP]
    change signedBernoulli γ = signedBern (p j)
    rw [he,signedBern,signedBernoulli]
    rw [show 1-(1+γ)/2 = (1-γ)/2 by ring]
  generalize signedInstance p hp = Q at H ⊢
  cases P
  cases Q
  congr

end Adapt

theorem theorem31_proof {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ δ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (T : Tester ι) (hT : T.IsValid d γ δ) (P : Instance ι)
    (hP : ∀ i, P.law i = signedBernoulli γ) :
    ENNReal.ofReal (Ddelta δ * infoWorkload d γ / 2) ≤
        ∫⁻ p, ((T.stopTime p.1 p.2 : ℕ∞) : ENNReal) ∂(T.μξ.prod (streamLaw P)) ∧
    infoWorkload d γ * Real.log (1 / δ) / 8 ≤ Ddelta δ * infoWorkload d γ / 2 := by
  open Adapt in
  classical
  have B := MetricDeltaBound.delta_lower hδ.1 hδ.2
  have H0 : 0 ≤ infoWorkload d γ := by
    obtain ⟨w,hw,_,hw'⟩ := infoWorkload_attained d hd hγ.1
    rw [← hw']
    exact Finset.sum_nonneg fun i _ => hw i
  constructor
  · let p (_ : ι) := (1+γ)/2
    have hp : ∀ j, p j ∈ Ioo (0:ℝ) 1 := fun j => ⟨by dsimp [p]; linarith [hγ.1],
      by dsimp [p]; linarith [hγ.2]⟩
    have hp' : ∀ j,p j ∈ Icc (0:ℝ) 1 := fun j => Ioo_subset_Icc_self (hp j)
    have hbase := baseline_supported hd p hp' (fun _ => rfl)
    rw [baseline_matches p hp' (fun _ => rfl) P hP]
    let E := ∫⁻ w, ((T.stopTime w.1 w.2 : ℕ∞) : ENNReal) ∂(T.μξ.prod (streamLaw (signedInstance p hp')))
    change _ ≤ E
    by_cases hE : E = ⊤
    · simp [hE]
    have hEr : ENNReal.ofReal E.toReal = E := ENNReal.ofReal_toReal hE
    let L := 2*Real.log ((1-δ)/δ)
    let M (η : ℝ) := (Ddelta δ - L*η)/2
    have hLo : 0 ≤ L := mul_nonneg (by norm_num) (Real.log_nonneg ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2])))
    have hD : 0 < Ddelta δ := (by
      have hh := Real.log_pos ((lt_div_iff₀ hδ.1).2 (by linarith [hδ.2]) : (1:ℝ) < 1/δ)
      linarith : 0 < Real.log (1/δ)/4).trans_le B
    let b := Ddelta δ/(2*(L+1))
    have hb : 0 < b := div_pos hD (by linarith)
    have hm (η : ℝ) (hη : η ∈ Ioc 0 b) : 0 < M η := by
      have U : η*(2*(L+1)) ≤ Ddelta δ := (le_div_iff₀ (by linarith : 0 < 2*(L+1))).mp hη.2
      have V := mul_nonneg hLo hη.1.le
      unfold M
      nlinarith [hη.1]
    have W (η : ℝ) (hη : η ∈ Ioc 0 b) : M η * infoWorkload d γ ≤ E.toReal := by
      obtain ⟨n,ha⟩ := positive_acceptance_approx T hT hδ p hp' hbase hη.1
      have C := count_le_expected T hT n p hp'
      change ENNReal.ofReal _ ≤ E at C
      rw [← hEr] at C
      have Ch := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp C
      exact (workload_scale (hm η hη) (mixedCount T p n) (mixedCount_nonneg T hp n)
        (cover_lower_approx T hd hγ hδ hT hp (fun _ => rfl) n ha)).trans Ch
    have HC : Continuous (fun η => M η * infoWorkload d γ) := by unfold M; fun_prop
    have hh := zero_limit_le_on_interval HC hb W
    have hh' : Ddelta δ * infoWorkload d γ / 2 ≤ E.toReal := by
      dsimp [M] at hh
      simp only [mul_zero,sub_zero] at hh
      linarith
    rw [← hEr]
    exact ENNReal.ofReal_le_ofReal hh'
  · have H := mul_le_mul_of_nonneg_right B H0
    linarith

end MetricMinTest
end

section

open MeasureTheory MetricMinTest
open scoped ENNReal

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ δ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (T : Tester ι) (hT : T.IsValid d γ δ) (P : Instance ι)
    (hP : ∀ i, P.law i = signedBernoulli γ) :
    ENNReal.ofReal (Ddelta δ * infoWorkload d γ / 2) ≤
        ∫⁻ p, ((T.stopTime p.1 p.2 : ℕ∞) : ENNReal) ∂(T.μξ.prod (streamLaw P)) ∧
    infoWorkload d γ * Real.log (1 / δ) / 8 ≤ Ddelta δ * infoWorkload d γ / 2 := by
  exact theorem31_proof d hd γ δ hγ hδ T hT P hP
end
