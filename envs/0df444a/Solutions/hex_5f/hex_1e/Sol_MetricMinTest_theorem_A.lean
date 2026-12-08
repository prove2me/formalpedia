-- Prove2me | solution 1 for MetricMinTest.theorem_A
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T13:02:58.961499+00:00
-- url     : https://prove2.me/submissions/fe3fa154-a080-4aef-ba37-656a3018b00e

import Definitions.hex_04.hex_d1.Def_MetricMinTest_dm
import Definitions.hex_2f.hex_77.Def_MetricMinTest_IsUltrametric
import Definitions.hex_7f.hex_a5.Def_MetricMinTest_ball
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Definitions.hex_94.hex_cf.Def_MetricMinTest_certWorkload
import Definitions.hex_0f.hex_79.Def_MetricMinTest_certWorkloadInt
import Definitions.hex_91.hex_5b.Def_MetricMinTest_Cna
import Definitions.hex_ed.hex_7e.Def_MetricMinTest_Bna
import Definitions.hex_d0.hex_bd.Def_MetricMinTest_Cround
import Definitions.hex_42.hex_69.Def_MetricMinTest_Bround
import Definitions.hex_e5.hex_1a.Def_MetricMinTest_corrK
import Definitions.hex_82.hex_83.Def_MetricMinTest_corrPsi
import Definitions.hex_a5.hex_6e.Def_MetricMinTest_IsGapProfile
import Definitions.hex_74.hex_12.Def_MetricMinTest_kappa
import Definitions.hex_44.hex_7d.Def_MetricMinTest_twoRound
import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_d2.hex_c6.Def_MetricMinTest_IsRCover
import Definitions.hex_c3.hex_72.Def_MetricMinTest_RoundTester_IsValid
import Definitions.hex_16.hex_21.Def_MetricMinTest_Instance_mean
import Definitions.hex_da.hex_1b.Def_MetricMinTest_RoundTester_naCost
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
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

theorem general_certificate_exact {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} (hγ : 0 < γ) {g : ℕ → ℝ}
    (hg : IsGapProfile m γ g) :
    certWorkload (gapMetric b m g) γ =
      (b:ℝ)^m * ⨅ t : PositiveDepth m g, unitPrice b t := by
  classical
  let V := Fin m → Fin b
  let d := gapMetric b m g
  let E := Finset.univ.filter (fun p : V×V => d p.1 p.2 < γ)
  let Ball (p : V×V) := Finset.univ.filter (fun i : V => d i p.1 ≤ d p.1 p.2)
  let C (p : V×V) := ((γ-d p.1 p.2)^2)⁻¹
  let M := ⨅ t : PositiveDepth m g, unitPrice b t
  let N := (Fintype.card V:ℝ)
  let S : Set ℝ := {c | ∃ y : V×V → ℝ, (∀ p, 0 ≤ y p) ∧ (∑ p ∈ E, y p*C p)=c ∧
    ∀ i, 1 ≤ ∑ p ∈ E.filter (fun p => i ∈ Ball p), y p}
  have HB : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have NN : N=(b:ℝ)^m := by simp [N,V,Fintype.card_pi]
  have NP : 0 < N := by rw [NN]; positivity
  let t0 : PositiveDepth m g := ⟨0,Nat.zero_le _,by rwa [hg.1]⟩
  letI : Nonempty (PositiveDepth m g) := ⟨t0⟩
  have M0 : 0 ≤ M := le_ciInf (by intro t; unfold unitPrice; positivity)
  have distDecl : certWorkload d γ = sInf S := by
    unfold certWorkload
    congr 1
    ext c
    simp only [S,E,Ball,C,Set.mem_setOf_eq,Finset.filter_filter,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have low (c : ℝ) (hc : c ∈ S) : N*M ≤ c := by
    obtain ⟨y,h0,he,hcover⟩ := hc
    have H : N ≤ ∑ p ∈ E, y p * ((Ball p).card:ℝ) := by
      calc
        _ = ∑ _i : V, (1:ℝ) := by simp [N]
        _ ≤ ∑ i : V, ∑ p ∈ E.filter (fun p => i ∈ Ball p), y p :=
          Finset.sum_le_sum (fun i _ => hcover i)
        _ = _ := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [←Finset.sum_filter]
          have K : Finset.univ.filter (fun i => i ∈ Ball p) = Ball p := by ext i; simp
          rw [K,Finset.sum_const,nsmul_eq_mul,mul_comm]
    calc
      _ = M*N := mul_comm _ _
      _ ≤ M*(∑ p ∈ E, y p*((Ball p).card:ℝ)) := mul_le_mul_of_nonneg_left H M0
      _ ≤ c := by
        rw [Finset.mul_sum,←he]
        apply Finset.sum_le_sum
        intro p hp
        have J := gap_price_per_point_lower hb hg p.1 p.2 (Finset.mem_filter.1 hp).2
        have K := mul_le_mul_of_nonneg_left J (h0 p)
        simpa only [M,Ball,C,d,mul_left_comm,mul_assoc] using K
  have up (t : PositiveDepth m g) : N*unitPrice b t ∈ S := by
    let pick (i : V) : V := Classical.choose (general_level_attained hb i t.property.1)
    have P (i : V) : lev i (pick i)=t := Classical.choose_spec (general_level_attained hb i t.property.1)
    let w : ℝ := ((b:ℝ)^(t:ℕ))⁻¹
    let y (p : V×V) : ℝ := if p.2=pick p.1 then w else 0
    have w0 : 0 ≤ w := by unfold w; positivity
    have y0 (p : V×V) : 0 ≤ y p := by unfold y; split <;> first | exact w0 | rfl
    have W (j : V) : γ-d j (pick j)=g t := by rw [gap_at_depth hg,P j]
    have Q (j : V) : d j (pick j) < γ := by
      have K := W j; linarith [t.property.2]
    refine ⟨y,y0,?_,?_⟩
    · simp only [E,Finset.sum_filter]
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ _j : V, w*((g t)^2)⁻¹ := by
          apply Finset.sum_congr rfl
          intro j _
          calc
            _ = (if d j (pick j) < γ then y (j,pick j)*C (j,pick j) else 0) := by
              apply Finset.sum_eq_single_of_mem (pick j) (Finset.mem_univ _)
              intro v _ hv
              by_cases H : d j v < γ <;> simp [H,y,hv]
            _ = _ := by simp [Q,y,C,W]
        _ = _ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          unfold N w unitPrice
          simp only [Finset.card_univ,one_div,mul_inv]
    · intro i
      simp only [E,Finset.filter_filter,Finset.sum_filter]
      rw [Fintype.sum_prod_type]
      have row (j : V) : (if j ∈ levelBall i t then w else 0) ≤
          ∑ v : V, if d j v < γ ∧ i ∈ Ball (j,v) then y (j,v) else 0 := by
        by_cases H : j ∈ levelBall i t
        · have L : lev i j ≤ (t:ℕ) := by
            rw [lev_symm_exact i j]
            exact (mem_levelBall _ _ _).1 H
          have G := finite_gap_antitone hg L t.property.1
          have D : d i j ≤ d j (pick j) := by
            have T := gap_at_depth hg i j
            change γ-d i j = _ at T
            linarith [W j]
          have G' : i ∈ Ball (j,pick j) := by simp [Ball,D]
          rw [if_pos H]
          have Z := Finset.single_le_sum (s := Finset.univ)
            (f := fun v : V => if d j v < γ ∧ i ∈ Ball (j,v) then y (j,v) else 0)
            (fun v _ => by split <;> first | exact y0 _ | rfl) (Finset.mem_univ (pick j))
          simpa [Q,G',y] using Z
        · rw [if_neg H]
          exact Finset.sum_nonneg fun v _ => by split <;> first | exact y0 _ | rfl
      calc
        1 = ∑ j : V, if j ∈ levelBall i t then w else 0 := by
          rw [←Finset.sum_filter]
          have F : Finset.univ.filter (fun j => j ∈ levelBall i t) = levelBall i t := by ext j; simp
          rw [F,Finset.sum_const,nsmul_eq_mul,card_levelBall i t.property.1]
          push_cast
          unfold w
          exact (mul_inv_cancel₀ (show (b:ℝ)^(t:ℕ) ≠ 0 by positivity)).symm
        _ ≤ _ := Finset.sum_le_sum fun j _ => row j
  have HBdd : BddBelow S := ⟨N*M,low⟩
  have SN : S.Nonempty := ⟨_,up t0⟩
  rw [distDecl,←NN]
  change sInf S = N*M
  apply le_antisymm _ (le_csInf SN low)
  have U (t : PositiveDepth m g) : (sInf S)/N ≤ unitPrice b t :=
    (div_le_iff₀ NP).2 (by simpa only [mul_comm] using csInf_le HBdd (up t))
  exact (div_le_iff₀ NP).1 (show (sInf S)/N ≤ M from le_ciInf U) |>.trans_eq (mul_comm M N)

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem critical_base_profile {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} (hγ : 0 < γ) :
    IsGapProfile m γ (geomProfile b (1/2) γ) := by
  let r := Real.sqrt (b:ℝ)
  have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have rp : 0 < r := Real.sqrt_pos.mpr bp
  have r1 : 1 ≤ r := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤ b by omega))
  constructor
  · rw [geom_profile_sqrt_form hb]
    simp
  constructor
  · intro t ht
    rw [geom_profile_sqrt_form hb,geom_profile_sqrt_form hb]
    exact div_le_div_of_nonneg_left hγ.le (pow_pos rp _) (pow_le_pow_right₀ r1 (Nat.le_succ t))
  · rw [geom_profile_sqrt_form hb]
    positivity

theorem critical_base_gap_sq {b : ℕ} (hb : 2 ≤ b) (γ : ℝ) (t : ℕ) :
    (geomProfile b (1/2) γ t)^2 = γ^2/(b:ℝ)^t := by
  rw [geom_profile_sqrt_form hb,div_pow,←pow_mul,mul_comm t, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg b)]

theorem gapMetric_pseudo {b m : ℕ} {γ : ℝ} {g : ℕ → ℝ} (hg : IsGapProfile m γ g) :
    IsPseudometric (gapMetric b m g) := by
  have hnon (x y : Fin m → Fin b) : 0 ≤ gapMetric b m g x y := by
    exact sub_nonneg.mpr (finite_gap_antitone hg (Nat.zero_le _) (lev_le_depth x y))
  have hstrong (x y z : Fin m → Fin b) :
      gapMetric b m g x z ≤ max (gapMetric b m g x y) (gapMetric b m g y z) := by
    have H := lev_triangle_exact x y z
    by_cases C : lev x y ≤ lev y z
    · rw [max_eq_right C] at H
      exact (sub_le_sub_left (finite_gap_antitone hg H (lev_le_depth y z)) _).trans (le_max_right _ _)
    · rw [max_eq_left (le_of_not_ge C)] at H
      exact (sub_le_sub_left (finite_gap_antitone hg H (lev_le_depth x y)) _).trans (le_max_left _ _)
  exact ⟨fun x => by simp [gapMetric,lev_self_exact],
    fun x y => by rw [gapMetric,gapMetric,lev_symm_exact x y],
    fun x y z => (hstrong x y z).trans (max_le
      (le_add_of_nonneg_right (hnon y z)) (le_add_of_nonneg_left (hnon x y)))⟩

theorem critical_base_kappa {b m : ℕ} (hb : 2 ≤ b) (γ : ℝ) :
    kappa b m (geomProfile b (1/2) γ) = γ^2*(1+(1-1/(b:ℝ))*(m:ℝ)) := by
  have bn : (b:ℝ) ≠ 0 := by exact_mod_cast (show b≠0 by omega)
  induction m with
  | zero =>
    simp [kappa,levCount,geomProfile]
  | succ m ih =>
    unfold kappa at ih ⊢
    rw [Finset.sum_range_succ,ih,levCount_succ_exact,critical_base_gap_sq hb,Nat.cast_succ]
    rw [pow_succ]
    field_simp [bn,pow_ne_zero m bn]
    <;> ring

theorem critical_base_info {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} (hγ : 0 < γ) :
    infoWorkload (geomMetric b m (1/2) γ) γ = (b:ℝ)^m/(γ^2*(1+(1-1/(b:ℝ))*(m:ℝ))) := by
  unfold geomMetric
  rw [general_info_exact (by omega) hγ (critical_base_profile hb hγ),critical_base_kappa hb]

theorem critical_base_cert {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} (hγ : 0 < γ) :
    certWorkload (geomMetric b m (1/2) γ) γ = (b:ℝ)^m/γ^2 := by
  let g := geomProfile b (1/2) γ
  have hg := critical_base_profile (m:=m) hb hγ
  have Bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have I : Nonempty (PositiveDepth m g) := by
    refine ⟨⟨0,Nat.zero_le _,?_⟩⟩
    change 0 < geomProfile b (1/2) γ 0
    rw [hg.1]
    exact hγ
  have P (t : PositiveDepth m g) : unitPrice b t = 1/γ^2 := by
    unfold unitPrice
    change 1/((b:ℝ)^(t:ℕ)*(geomProfile b (1/2) γ t)^2) = _
    rw [critical_base_gap_sq hb]
    field_simp [hγ.ne',pow_ne_zero _ Bp.ne']
  change certWorkload (gapMetric b m g) γ = _
  rw [general_certificate_exact hb hγ hg]
  simp_rw [P]
  rw [ciInf_const,mul_one_div]

theorem critical_base_row {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} (hγ : 0 < γ)
    (z : Fin m → Fin b) :
    (∑ j, (max (γ-geomMetric b m (1/2) γ z j) 0)^2) = kappa b m (geomProfile b (1/2) γ) := by
  let g := geomProfile b (1/2) γ
  have hg := critical_base_profile (m:=m) hb hγ
  have E (j : Fin m → Fin b) :
      (max (γ-geomMetric b m (1/2) γ z j) 0)^2 = g (lev j z)^2 := by
    change (max (γ-gapMetric b m g z j) 0)^2 = _
    rw [gap_at_depth hg,max_eq_left (gap_at_depth_nonneg hg (lev_le_depth z j)),lev_symm_exact z j]
  simp_rw [E]
  rw [←levelBall_all z,general_level_sum (by omega) z (fun t => g t^2) m le_rfl]
  rfl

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

theorem finite_design_information {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} {g : ℕ → ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hg : IsGapProfile m γ g)
    (n : (Fin m → Fin b) → ℕ) (f : (Observations n → Bool) → ℝ)
    (hf : ∀ obs, f obs=0 ∨ f obs=1) (L : ℝ) :
    let V := Fin m → Fin b
    let I := Observations n
    let p : I → ℝ := fun _ => nullProbability γ
    let q (x : V) : I → ℝ := fun i => boundaryProbability g x i.1
    let P := ∑ obs : I → Bool, productBinaryMass p obs*f obs
    let E (x : V) := ∑ obs : I → Bool, productBinaryMass (q x) obs*f obs
    let Q := (∑ x : V,E x)/(b:ℝ)^m
    L*P - Real.log 2 + 1/2 - ((Real.exp L-1)/2)*Q ≤
      (2*kappa b m g/(b:ℝ)^m) * (∑ j, (n j:ℝ)) := by
  classical
  intro V I p q P E Q
  let N := (b:ℝ)^m
  let Z := (Real.exp L-1)/2
  let A := L*P-Real.log 2+1/2
  have B : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have Np : 0 < N := by unfold N; positivity
  have NN : (Fintype.card V:ℝ)=N := by simp [V,N,Fintype.card_pi]
  have hp (i : I) : p i ∈ Ioo (0:ℝ) 1 := by
    change nullProbability γ ∈ Ioo (0:ℝ) 1
    unfold nullProbability
    exact ⟨by linarith [hγ.1],by linarith [hγ.2]⟩
  have hq (x : V) (i : I) : q x i ∈ Ioo (0:ℝ) 1 := by
    have H := gap_at_depth hg i.1 x
    have G := gap_at_depth_nonneg hg (lev_le_depth i.1 x)
    have C := finite_gap_antitone hg (Nat.zero_le (lev i.1 x)) (lev_le_depth i.1 x)
    rw [hg.1] at C
    change boundaryProbability g x i.1 ∈ Ioo (0:ℝ) 1
    unfold boundaryProbability
    exact ⟨by linarith,by linarith [hγ.2]⟩
  have row (x : V) : A-Z*E x ≤ ∑ j : V, (n j:ℝ)*(2*(g (lev j x))^2) := by
    have H := finite_test_KL_support p (q x) hp (hq x) f hf L
    have E' : A-Z*E x = L*P-(Real.log 2+(1+(Real.exp L-1)*E x)/2-1) := by dsimp [A,Z]; ring
    rw [E']
    apply H.trans
    have K : (∑ i : I, bitKL (p i) (q x i)) ≤ ∑ i : I, 2*(g (lev i.1 x))^2 :=
      Finset.sum_le_sum fun i _ => boundary_bitKL_upper hγ hg x i.1
    apply K.trans_eq
    change (∑ i : (j : V) × Fin (n j), 2*(g (lev i.1 x))^2) = _
    rw [Fintype.sum_sigma]
    simp [nsmul_eq_mul]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ => row x)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,NN,←Finset.mul_sum] at H
  have S (j : V) : (∑ x : V, (g (lev j x))^2)=kappa b m g := by
    simp_rw [lev_symm_exact j]
    rw [←levelBall_all j,general_level_sum (by omega) j (fun t => (g t)^2) m le_rfl]
    rfl
  have ER : (∑ j : V, ∑ x : V, (n j:ℝ)*(2*(g (lev j x))^2))=2*kappa b m g*(∑ j, (n j:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum,←Finset.mul_sum,S]
    ring
  have ER' := ER
  rw [Finset.sum_comm] at ER'
  rw [ER'] at H
  change A-Z*Q ≤ _
  apply (mul_le_mul_iff_right₀ Np).mp
  have Qeq : N*Q=∑ x : V,E x := by unfold Q; change N * ((∑ x : V,E x) / N) = _; field_simp [Np.ne']
  have XE : N*(A-Z*Q)=N*A-Z*(∑ x : V,E x) := by
    rw [mul_sub,mul_left_comm N Z,Qeq]
  rw [XE]
  have RE : N*((2*kappa b m g/N)*(∑ j, (n j:ℝ)))=2*kappa b m g*(∑ j, (n j:ℝ)) := by field_simp [Np.ne']
  rwa [RE]

end MetricMinTest
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem general_gap_pseudometric {b m : ℕ} {γ : ℝ} {g : ℕ → ℝ} (hg : IsGapProfile m γ g) :
    IsPseudometric (gapMetric b m g) := by
  let d := gapMetric b m g
  have N (i j : Fin m → Fin b) : 0 ≤ d i j := by
    exact sub_nonneg.mpr (finite_gap_antitone hg (Nat.zero_le _) (lev_le_depth i j))
  refine ⟨?_,?_,?_⟩
  · intro i
    simp [gapMetric,lev_self_exact]
  · intro i j
    simp only [gapMetric]
    rw [lev_symm_exact i j]
  · intro i j k
    have H := lev_triangle_exact i j k
    by_cases Q : lev i j ≤ lev j k
    · rw [max_eq_right Q] at H
      have K := finite_gap_antitone hg H (lev_le_depth j k)
      change d i k ≤ d i j+d j k
      unfold d gapMetric
      have U := N i j
      dsimp [d,gapMetric] at U
      linarith
    · rw [max_eq_left (le_of_not_ge Q)] at H
      have K := finite_gap_antitone hg H (lev_le_depth i j)
      change d i k ≤ d i j+d j k
      unfold d gapMetric
      have U := N j k
      dsimp [d,gapMetric] at U
      linarith

noncomputable def lowerProbability {b m : ℕ} (g : ℕ → ℝ) (ε : ℝ) (x j : Fin m → Fin b) : ℝ :=
  (1+gapMetric b m g j x-ε)/2

theorem lowerProbability_mem {b m : ℕ} {γ ε : ℝ} {g : ℕ → ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hg : IsGapProfile m γ g) (hε : ε ∈ Icc (0:ℝ) 1)
    (x j : Fin m → Fin b) :
    lowerProbability g ε x j ∈ Icc (0:ℝ) 1 := by
  have H := gap_at_depth hg j x
  have A := gap_at_depth_nonneg hg (lev_le_depth j x)
  have B := finite_gap_antitone hg (Nat.zero_le (lev j x)) (lev_le_depth j x)
  rw [hg.1] at B
  unfold lowerProbability
  exact ⟨by linarith [hε.2],by linarith [hγ.2,hε.1]⟩

theorem lower_signed_inClass {b m : ℕ} {γ ε : ℝ} {g : ℕ → ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hg : IsGapProfile m γ g) (hε : ε ∈ Icc (0:ℝ) 1)
    (x : Fin m → Fin b) :
    InClass (gapMetric b m g) (signedInstance (lowerProbability g ε x)
      (lowerProbability_mem hγ hg hε x)) := by
  intro i j
  simp only [signed_instance_mean,lowerProbability]
  have H := general_gap_pseudometric (b := b) hg
  have A := H.2.2 i j x
  have B := H.2.2 j i x
  rw [H.2.1 j i] at B
  exact abs_le.2 ⟨by linarith,by linarith⟩

theorem lower_signed_violating {b m : ℕ} {γ ε : ℝ} {g : ℕ → ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hg : IsGapProfile m γ g) (hε : ε ∈ Icc (0:ℝ) 1) (hεp : 0 < ε)
    (x : Fin m → Fin b) :
    IsViolating (signedInstance (lowerProbability g ε x) (lowerProbability_mem hγ hg hε x)) := by
  refine ⟨x,?_⟩
  simp only [signed_instance_mean,lowerProbability,(general_gap_pseudometric (b := b) hg).1 x]
  linarith

theorem null_signed_positive {b m : ℕ} {γ : ℝ} {g : ℕ → ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hg : IsGapProfile m γ g)
    (hp : ∀ _i : Fin m → Fin b, nullProbability γ ∈ Icc (0:ℝ) 1) :
    IsPositive (gapMetric b m g) γ (signedInstance (fun _ => nullProbability γ) hp) := by
  constructor
  · intro i j
    simp only [signed_instance_mean,sub_self,abs_zero]
    exact sub_nonneg.mpr (finite_gap_antitone hg (Nat.zero_le _) (lev_le_depth i j))
  · intro i
    rw [signed_instance_mean]
    unfold nullProbability
    linarith

end MetricMinTest
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

noncomputable def acceptanceSection {V : Type} (A : RoundTester V 1) (P : Instance V) (ξ : A.Ξ) : ℝ :=
  (streamLaw P).real {ω | A.accept ξ ω = true}

theorem measurable_acceptanceSection {V : Type} (A : RoundTester V 1)
    (hA : MeasurableSet {p : A.Ξ × (V → ℕ → ℝ) | A.accept p.1 p.2 = true}) (P : Instance V) :
    Measurable (acceptanceSection A P) := by
  exact (measurable_measure_prodMk_left (ν := streamLaw P) hA).ennreal_toReal

theorem acceptanceSection_mem {V : Type} (A : RoundTester V 1) (P : Instance V) (ξ : A.Ξ) :
    acceptanceSection A P ξ ∈ Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,by simpa [acceptanceSection] using probReal_le_one (μ := streamLaw P)⟩

theorem acceptance_integral_eq {V : Type} (A : RoundTester V 1)
    (hA : MeasurableSet {p : A.Ξ × (V → ℕ → ℝ) | A.accept p.1 p.2 = true}) (P : Instance V) :
    (∫ ξ, acceptanceSection A P ξ ∂A.μξ) =
      (A.μξ.prod (streamLaw P)).real {p | A.accept p.1 p.2 = true} := by
  rw [Measure.real_def,Measure.prod_apply hA]
  exact integral_toReal (measurable_measure_prodMk_left (ν := streamLaw P) hA).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)

theorem continuous_boundary_polynomial {b m : ℕ} (g : ℕ → ℝ) (x : Fin m → Fin b)
    (A : RoundTester (Fin m → Fin b) 1) (ξ : A.Ξ) :
    let n := A.totalCount ξ (fun _ _ => 0)
    Continuous (fun ε : ℝ =>
      ∑ obs : Observations n → Bool, productBinaryMass (fun i => lowerProbability g ε x i.1) obs *
        acceptanceOnBits A ξ n obs) := by
  intro n
  apply continuous_finset_sum
  intro obs _
  apply Continuous.mul _ continuous_const
  unfold productBinaryMass
  apply continuous_finset_prod
  intro i _
  cases E : obs i <;> simp only [binaryMass,E,if_false,if_true,Bool.false_eq_true,lowerProbability] <;> fun_prop

noncomputable def perturbation (k : ℕ) : ℝ := 1/((k:ℝ)+1)
theorem perturbation_pos (k : ℕ) : 0 < perturbation k := by unfold perturbation; positivity
theorem perturbation_mem (k : ℕ) : perturbation k ∈ Icc (0:ℝ) 1 := by
  refine ⟨(perturbation_pos k).le,?_⟩
  apply div_le_self (by norm_num)
  have H : 0 ≤ (k:ℝ) := by positivity
  linarith
theorem perturbation_limit : Tendsto perturbation atTop (𝓝 0) := by
  unfold perturbation
  exact tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1:ℝ))))

theorem boundary_false_accept {b m : ℕ} {γ δ : ℝ} {g : ℕ → ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4))
    (hδ : 0 ≤ δ) (hg : IsGapProfile m γ g) (A : RoundTester (Fin m → Fin b) 1)
    (hA : A.IsValid (gapMetric b m g) γ δ) (x : Fin m → Fin b) :
    let P := signedInstance (boundaryProbability g x) (boundaryProbability_mem hγ hg x)
    (∫ ξ, acceptanceSection A P ξ ∂A.μξ) ≤ δ := by
  intro P
  letI : IsProbabilityMeasure A.μξ := hA.1
  let alt (k : ℕ) := signedInstance (lowerProbability g (perturbation k) x)
    (lowerProbability_mem hγ hg (perturbation_mem k) x)
  let F (k : ℕ) := acceptanceSection A (alt k)
  have mm : ∀ k, Measurable (F k) := fun k => measurable_acceptanceSection A hA.2.2.1 _
  have B (k : ℕ) : (∫ ξ, F k ξ ∂A.μξ) ≤ δ := by
    have H := (hA.2.2.2.2 (alt k) (lower_signed_inClass hγ hg (perturbation_mem k) x)).1
      (lower_signed_violating hγ hg (perturbation_mem k) (perturbation_pos k) x)
    rw [acceptance_integral_eq A hA.2.2.1 (alt k)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq (ENNReal.toReal_ofReal hδ)
  have C : ∀ ξ, Tendsto (fun k => F k ξ) atTop (𝓝 (acceptanceSection A P ξ)) := by
    intro ξ
    have H := ((continuous_boundary_polynomial g x A ξ).continuousAt (x := (0:ℝ))).tendsto.comp
      perturbation_limit
    have L (k : ℕ) : F k ξ =
        ∑ obs : Observations (A.totalCount ξ (fun _ _ => 0)) → Bool,
          productBinaryMass (fun i => lowerProbability g (perturbation k) x i.1) obs *
          acceptanceOnBits A ξ _ obs :=
      finite_accept_section A hA.2.1 ξ _ _
    have E : acceptanceSection A P ξ =
        ∑ obs : Observations (A.totalCount ξ (fun _ _ => 0)) → Bool,
          productBinaryMass (fun i => lowerProbability g 0 x i.1) obs *
          acceptanceOnBits A ξ _ obs := by
      have U := finite_accept_section A hA.2.1 ξ (boundaryProbability g x) (boundaryProbability_mem hγ hg x)
      simpa only [acceptanceSection,P,lowerProbability,sub_zero,boundaryProbability] using U
    simp only [Function.comp_def,←L,←E] at H
    exact H
  have conv := tendsto_integral_of_dominated_convergence (μ := A.μξ)
    (F := F) (f := acceptanceSection A P) (fun _ => 1)
    (fun k => (mm k).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ (fun ξ => by
      have H := acceptanceSection_mem A (alt k) ξ
      change ‖acceptanceSection A (alt k) ξ‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg H.1]
      exact H.2)) (ae_of_all _ C)
  exact le_of_tendsto conv (Eventually.of_forall B)

end MetricMinTest
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem cheap_seed_measurable {V : Type} [Fintype V] (A : RoundTester V 1)
    {d : V → V → ℝ} {γ δ T : ℝ} (hA : A.IsValid d γ δ) (hT : 0 ≤ T) :
    MeasurableSet {ξ | (A.naCost ξ:ℝ) ≤ T} := by
  let c : A.Ξ → A.Ξ × (V → ℕ → ℝ) := fun ξ => (ξ,fun _ _ => 0)
  have hc : Measurable c := measurable_id.prodMk measurable_const
  have H : MeasurableSet {p : A.Ξ × (V → ℕ → ℝ) | (A.cost p.1 p.2 : ENNReal) ≤ ENNReal.ofReal T} :=
    measurableSet_le hA.2.2.2.1 measurable_const
  have E : {ξ | (A.naCost ξ:ℝ) ≤ T} =
      c ⁻¹' {p : A.Ξ × (V → ℕ → ℝ) | (A.cost p.1 p.2 : ENNReal) ≤ ENNReal.ofReal T} := by
    ext ξ
    change (A.naCost ξ:ℝ) ≤ T ↔ (A.naCost ξ:ENNReal) ≤ _
    rw [←ENNReal.ofReal_natCast,ENNReal.ofReal_le_ofReal_iff hT]
  rw [E]
  exact hc H

theorem nonadaptive_cheap_seed_bound {b m : ℕ} (hb : 2 ≤ b) {γ δ : ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hδ : δ ∈ Ioc (0:ℝ) (1/5)) {g : ℕ → ℝ}
    (hg : IsGapProfile m γ g) {T : ℝ} (hT : 0 < T)
    (hΨ : corrPsi b m g (2*(1-γ^2)⁻¹*T/(b:ℝ)^m) ≤ 2/9)
    (A : RoundTester (Fin m → Fin b) 1) (hA : A.IsValid (gapMetric b m g) γ δ) :
    A.μξ {ξ | (A.naCost ξ:ℝ) ≤ T} ≤ ENNReal.ofReal ((9/2)*δ) := by
  classical
  let V := Fin m → Fin b
  letI : IsProbabilityMeasure A.μξ := hA.1
  let N := (b:ℝ)^m
  have B : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have Np : 0 < N := by unfold N; positivity
  have NN : (Fintype.card V:ℝ)=N := by simp [V,N,Fintype.card_pi]
  have hp (_i : V) : nullProbability γ ∈ Icc (0:ℝ) 1 := by
    unfold nullProbability
    exact ⟨by linarith [hγ.1],by linarith [hγ.2]⟩
  let P := signedInstance (fun _ : V => nullProbability γ) hp
  let Q (x : V) := signedInstance (boundaryProbability g x) (boundaryProbability_mem hγ hg x)
  let p := acceptanceSection A P
  let q (ξ : A.Ξ) := (∑ x : V, acceptanceSection A (Q x) ξ)/N
  let G : Set A.Ξ := {ξ | (A.naCost ξ:ℝ) ≤ T}
  have mG : MeasurableSet G := cheap_seed_measurable A hA hT.le
  have mp : Measurable p := measurable_acceptanceSection A hA.2.2.1 P
  have mQ (x : V) : Measurable (acceptanceSection A (Q x)) := measurable_acceptanceSection A hA.2.2.1 (Q x)
  have mq : Measurable q := (Finset.measurable_sum _ fun x _ => mQ x).div_const _
  have bp (ξ : A.Ξ) : p ξ ∈ Icc (0:ℝ) 1 := acceptanceSection_mem A P ξ
  have bq (ξ : A.Ξ) : q ξ ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => (acceptanceSection_mem A (Q x) ξ).1) Np.le,?_⟩
    apply (div_le_iff₀ Np).2
    rw [one_mul,←NN]
    exact (Finset.sum_le_sum (fun x _ => (acceptanceSection_mem A (Q x) ξ).2)).trans_eq (by simp)
  have HP : 1-δ ≤ ∫ ξ, p ξ ∂A.μξ := by
    have H := null_signed_positive hγ hg hp
    have U := (hA.2.2.2.2 P H.1).2 H
    change 1-δ ≤ ∫ ξ, acceptanceSection A P ξ ∂A.μξ
    rw [acceptance_integral_eq A hA.2.2.1]
    have Z := ENNReal.toReal_mono (measure_ne_top (A.μξ.prod (streamLaw P)) _) U
    rwa [ENNReal.toReal_ofReal (by linarith [hδ.2])] at Z
  have HQ : (∫ ξ, q ξ ∂A.μξ) ≤ δ := by
    have I (x : V) : Integrable (acceptanceSection A (Q x)) A.μξ :=
      Integrable.of_mem_Icc _ _ (mQ x).aemeasurable (ae_of_all _ (acceptanceSection_mem A (Q x)))
    unfold q
    rw [integral_div,integral_finsetSum _ (fun x _ => I x)]
    apply (div_le_iff₀ Np).2
    have E (x : V) : (∫ ξ, acceptanceSection A (Q x) ξ ∂A.μξ) ≤ δ :=
      boundary_false_accept hγ hδ.1.le hg A hA x
    exact (Finset.sum_le_sum (fun x _ => E x)).trans_eq (by simp [nsmul_eq_mul,NN,mul_comm])
  have HG (ξ : A.Ξ) (hξ : ξ∈G) : (2:ℝ)/3 ≤ 1 - p ξ + 2*q ξ := by
    let n := A.totalCount ξ (fun _ _ => 0)
    let f := acceptanceOnBits A ξ n
    have W : ∑ i, (n i:ℝ) ≤ T := by
      change ((A.naCost ξ:ℕ):ℝ) ≤ T at hξ
      unfold RoundTester.naCost RoundTester.cost at hξ
      push_cast at hξ
      exact hξ
    have R := finite_boundary_accept_bound hb hγ hg n hT W hΨ f (acceptanceOnBits_mem A ξ n)
    have EP : p ξ = ∑ obs : Observations n → Bool, productBinaryMass (fun _ => nullProbability γ) obs*f obs :=
      finite_accept_section A hA.2.1 ξ _ _
    have EQ (x : V) : acceptanceSection A (Q x) ξ =
        ∑ obs : Observations n → Bool, productBinaryMass (fun i => boundaryProbability g x i.1) obs*f obs :=
      finite_accept_section A hA.2.1 ξ _ _
    rw [EP]
    unfold q
    simp_rw [EQ]
    exact R
  exact cheap_seed_mass_from_testing A.μξ mG p q mp mq bp bq hδ.1.le HP HQ HG

theorem cheap_count_expected_bound {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (n : Ξ → ℕ) {T δ : ℝ} (hT : 0 < T) (hδ : δ ∈ Ioc (0:ℝ) (1/5))
    (hm : MeasurableSet {ξ | (n ξ:ℝ) ≤ T})
    (hl : μ {ξ | (n ξ:ℝ) ≤ T} ≤ ENNReal.ofReal ((9/2)*δ)) :
    ENNReal.ofReal ((1-(9/2)*δ)*T) ≤ ∫⁻ ξ, (n ξ:ENNReal) ∂μ := by
  let G : Set Ξ := {ξ | (n ξ:ℝ) ≤ T}
  have E : ENNReal.ofReal (1-(9/2)*δ) ≤ μ Gᶜ := by
    rw [measure_compl hm (measure_ne_top _ _),measure_univ,
      ENNReal.ofReal_sub 1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 9/2) hδ.1.le),ENNReal.ofReal_one]
    exact tsub_le_tsub_left hl _
  calc
    _ = ENNReal.ofReal T*ENNReal.ofReal (1-(9/2)*δ) := by
      rw [mul_comm,←ENNReal.ofReal_mul (by linarith [hδ.2])]
    _ ≤ ENNReal.ofReal T*μ Gᶜ := mul_le_mul_right E _
    _ = ∫⁻ ξ, Gᶜ.indicator (fun _ => ENNReal.ofReal T) ξ ∂μ :=
      (lintegral_indicator_const hm.compl _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro ξ
      by_cases H : ξ∈G
      · rw [Set.indicator_of_notMem (by simpa using H)]
        exact bot_le
      · rw [Set.indicator_of_mem H]
        change ENNReal.ofReal T ≤ (n ξ:ENNReal)
        rw [←ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (le_of_not_ge H)

end MetricMinTest
end

section
open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem nonadaptive_information_lower {b m : ℕ} (hb : 2 ≤ b) {γ δ : ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hδ : δ ∈ Ioc (0:ℝ) (1/5)) {g : ℕ → ℝ}
    (hg : IsGapProfile m γ g) (A : RoundTester (Fin m → Fin b) 1) (hA : A.IsValid (gapMetric b m g) γ δ) :
    ENNReal.ofReal (infoWorkload (gapMetric b m g) γ*Real.log (1/δ)/8) ≤
      ∫⁻ ξ, (A.naCost ξ:ENNReal) ∂A.μξ := by
  classical
  let V := Fin m → Fin b
  letI : IsProbabilityMeasure A.μξ := hA.1
  let N := (b:ℝ)^m
  let κ := kappa b m g
  let L := Real.log (1/δ)
  let c (ξ : A.Ξ) := (A.naCost ξ:ℝ)
  let E := ∫⁻ ξ, (A.naCost ξ:ENNReal) ∂A.μξ
  change _ ≤ E
  by_cases Ei : E = ∞
  · rw [Ei]; exact le_top
  have B : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have Np : 0 < N := by unfold N; positivity
  have κp : 0 < κ := kappa_pos_exact (by omega) hγ.1 hg
  have NN : (Fintype.card V:ℝ)=N := by simp [V,N,Fintype.card_pi]
  have mp (_i : V) : nullProbability γ ∈ Icc (0:ℝ) 1 := by
    unfold nullProbability
    exact ⟨by linarith [hγ.1],by linarith [hγ.2]⟩
  let P := signedInstance (fun _ : V => nullProbability γ) mp
  let Q (x : V) := signedInstance (boundaryProbability g x) (boundaryProbability_mem hγ hg x)
  let p := acceptanceSection A P
  let q (ξ : A.Ξ) := (∑ x : V, acceptanceSection A (Q x) ξ)/N
  have pM : Measurable p := measurable_acceptanceSection A hA.2.2.1 P
  have qM (x : V) : Measurable (acceptanceSection A (Q x)) := measurable_acceptanceSection A hA.2.2.1 (Q x)
  have qMa : Measurable q := (Finset.measurable_sum _ fun x _ => qM x).div_const _
  have pI : Integrable p A.μξ :=
      Integrable.of_mem_Icc _ _ pM.aemeasurable (ae_of_all _ (acceptanceSection_mem A P))
  have qB (ξ : A.Ξ) : q ξ ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => (acceptanceSection_mem A (Q x) ξ).1) Np.le,?_⟩
    apply (div_le_iff₀ Np).2
    rw [one_mul,←NN]
    exact (Finset.sum_le_sum (fun x _ => (acceptanceSection_mem A (Q x) ξ).2)).trans_eq (by simp)
  have qI : Integrable q A.μξ := Integrable.of_mem_Icc _ _ qMa.aemeasurable (ae_of_all _ qB)
  have HP : 1-δ ≤ ∫ ξ, p ξ ∂A.μξ := by
    have H := null_signed_positive hγ hg mp
    have U := (hA.2.2.2.2 P H.1).2 H
    change 1-δ ≤ ∫ ξ, acceptanceSection A P ξ ∂A.μξ
    rw [acceptance_integral_eq A hA.2.2.1]
    have Z := ENNReal.toReal_mono (measure_ne_top (A.μξ.prod (streamLaw P)) _) U
    rwa [ENNReal.toReal_ofReal (by linarith [hδ.2])] at Z
  have HQ : (∫ ξ, q ξ ∂A.μξ) ≤ δ := by
    have I (x : V) : Integrable (acceptanceSection A (Q x)) A.μξ :=
      Integrable.of_mem_Icc _ _ (qM x).aemeasurable (ae_of_all _ (acceptanceSection_mem A (Q x)))
    unfold q
    rw [integral_div,integral_finsetSum _ (fun x _ => I x)]
    apply (div_le_iff₀ Np).2
    have R (x : V) : (∫ ξ, acceptanceSection A (Q x) ξ ∂A.μξ) ≤ δ :=
      boundary_false_accept hγ hδ.1.le hg A hA x
    exact (Finset.sum_le_sum (fun x _ => R x)).trans_eq (by simp [nsmul_eq_mul,NN,mul_comm])
  have cM : Measurable c := by
    apply measurable_of_Iic
    intro x
    change MeasurableSet {ξ | (A.naCost ξ:ℝ) ≤ x}
    by_cases H : 0 ≤ x
    · exact cheap_seed_measurable A hA H
    · have R : {ξ | (A.naCost ξ:ℝ) ≤ x} = ∅ := by
        ext ξ
        simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
        intro E
        exact H ((Nat.cast_nonneg _).trans E)
      rw [R]
      exact MeasurableSet.empty
  have cI : Integrable c A.μξ := by
    refine ⟨cM.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simpa [c,Real.enorm_eq_ofReal (Nat.cast_nonneg _),ENNReal.ofReal_natCast,E] using
      (lt_top_iff_ne_top.2 Ei)
  have cE : (∫ ξ, c ξ ∂A.μξ)=E.toReal := by
    have H := integral_toReal (μ := A.μξ) (f := fun ξ => (A.naCost ξ:ENNReal))
      (by simpa only [c,ENNReal.ofReal_natCast] using cM.ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun _ => ENNReal.natCast_lt_top _)
    simpa [c,E] using H
  let Z := (Real.exp L-1)/2
  have H (ξ : A.Ξ) : L*p ξ - Real.log 2 + 1/2 - Z*q ξ ≤ (2*κ/N)*c ξ := by
    let n := A.totalCount ξ (fun _ _ => 0)
    let f := acceptanceOnBits A ξ n
    have F (obs : Observations n → Bool) : f obs=0 ∨ f obs=1 := by unfold f acceptanceOnBits; split <;> simp
    have R := finite_design_information hb hγ hg n f F L
    have EP : p ξ = ∑ obs : Observations n → Bool, productBinaryMass (fun _ => nullProbability γ) obs*f obs :=
      finite_accept_section A hA.2.1 ξ _ _
    have EQ (x : V) : acceptanceSection A (Q x) ξ =
        ∑ obs : Observations n → Bool, productBinaryMass (fun i => boundaryProbability g x i.1) obs*f obs :=
      finite_accept_section A hA.2.1 ξ _ _
    have EC : c ξ = ∑ j : V, (n j:ℝ) := by
      unfold c RoundTester.naCost RoundTester.cost n
      simp only [Nat.cast_sum]
      rfl
    rw [EP,EC]
    unfold q
    simp_rw [EQ]
    exact R
  let f (ξ : A.Ξ) := L*p ξ - Real.log 2 + 1/2 - Z*q ξ
  have fi : Integrable f A.μξ := (((pI.const_mul L).sub (integrable_const _)).add (integrable_const _)).sub (qI.const_mul Z)
  have Fint := integral_mono fi (cI.const_mul (2*κ/N)) H
  have EF : (∫ ξ, f ξ ∂A.μξ) =
      L*(∫ ξ,p ξ ∂A.μξ) - Real.log 2 + 1/2 - Z*(∫ ξ,q ξ ∂A.μξ) := by
    let u (ξ : A.Ξ) := L * p ξ - Real.log 2
    let v (ξ : A.Ξ) := u ξ + 1/2
    have hu : Integrable u A.μξ := (pI.const_mul L).sub (integrable_const _)
    have hv : Integrable v A.μξ := hu.add (integrable_const _)
    change (∫ ξ, v ξ - Z*q ξ ∂A.μξ) = _
    rw [integral_sub hv (qI.const_mul Z)]
    unfold v
    rw [integral_add hu (integrable_const (1/2))]
    unfold u
    rw [integral_sub (pI.const_mul L) (integrable_const (Real.log 2))]
    simp [integral_const_mul]
  rw [EF,integral_const_mul,cE] at Fint
  have Llo : 2*Real.log 2 ≤ L := by
    rw [←show Real.log (4:ℝ)=2*Real.log 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num]
    apply Real.log_le_log (by norm_num)
    exact (le_div_iff₀ hδ.1).2 (by linarith [hδ.2])
  have L0 : 0 ≤ L := (by positivity : 0 ≤ 2*Real.log 2).trans Llo
  have EZ : Real.exp L=1/δ := Real.exp_log (one_div_pos.mpr hδ.1)
  have Z0 : 0 ≤ Z := by unfold Z; linarith [Real.one_le_exp L0]
  have Zδ : Z*δ=(1-δ)/2 := by unfold Z; rw [EZ]; field_simp [hδ.1.ne'] <;> ring
  have LL := mul_le_mul_of_nonneg_left HP L0
  have QQ := mul_le_mul_of_nonneg_left HQ Z0
  have Hlo : L/4 ≤ (2*κ/N)*E.toReal := by
    have J : (4/5:ℝ)*L ≤ (1-δ)*L := mul_le_mul_of_nonneg_right (by linarith [hδ.2]) L0
    linarith only [Fint,LL,QQ,Zδ,Llo,J,hδ.1.le,L0]
  rw [general_info_exact (by omega) hγ.1 hg]
  change ENNReal.ofReal (N/κ*L/8) ≤ E
  rw [←ENNReal.ofReal_toReal Ei]
  apply ENNReal.ofReal_le_ofReal
  have H1 := (mul_le_mul_iff_right₀ (show 0 < 2*κ/N by positivity)).1
    (show (2*κ/N)*(N/κ*L/8) ≤ (2*κ/N)*E.toReal by
      rw [show (2*κ/N)*(N/κ*L/8)=L/4 by field_simp [κp.ne',Np.ne'] <;> ring]
      exact Hlo)
  exact H1

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
open MetricMinTest
theorem theorem45_exact (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 5)) (g : ℕ → ℝ)
    (hg : IsGapProfile m γ g) (T : ℝ) (hT : 0 < T)
    (hΨ : corrPsi b m g (2 * (1 - γ ^ 2)⁻¹ * T / (b : ℝ) ^ m) ≤ 2 / 9) :
    (∀ A : RoundTester (Fin m → Fin b) 1, A.IsValid (gapMetric b m g) γ δ →
      A.μξ {ξ | (A.naCost ξ : ℝ) ≤ T} ≤ ENNReal.ofReal (9 / 2 * δ) ∧
      ENNReal.ofReal ((1 - 9 / 2 * δ) * T) ≤ ∫⁻ ξ, (A.naCost ξ : ENNReal) ∂A.μξ) ∧
    ENNReal.ofReal T < Bna (gapMetric b m g) γ δ ∧
    (δ ≤ 1 / 10 → ENNReal.ofReal (11 / 20 * T) ≤ Cna (gapMetric b m g) γ δ) ∧
    ENNReal.ofReal (infoWorkload (gapMetric b m g) γ * Real.log (1 / δ) / 8) ≤
      Cna (gapMetric b m g) γ δ := by
  have HC (A : RoundTester (Fin m → Fin b) 1) (ha : A.IsValid (gapMetric b m g) γ δ) :=
    nonadaptive_cheap_seed_bound hb hγ hδ hg hT hΨ A ha
  have HE (A : RoundTester (Fin m → Fin b) 1) (ha : A.IsValid (gapMetric b m g) γ δ) :
      ENNReal.ofReal ((1-9/2*δ)*T) ≤ ∫⁻ ξ, (A.naCost ξ:ENNReal) ∂A.μξ := by
    letI : IsProbabilityMeasure A.μξ := ha.1
    exact cheap_count_expected_bound A.μξ A.naCost hT hδ (cheap_seed_measurable A ha hT.le) (HC A ha)
  refine ⟨fun A ha => ⟨HC A ha, HE A ha⟩, ?_, ?_, ?_⟩
  · have Hlt : ENNReal.ofReal T < ((⌊T⌋₊+1 : ℕ):ENNReal) := by
      rw [←ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by simpa using Nat.lt_floor_add_one T)
    refine Hlt.trans_le ?_
    unfold Bna
    refine le_iInf fun n => le_iInf fun ⟨A,ha,H⟩ => ?_
    have X : T < (n:ℝ) := by
      by_contra! R
      letI : IsProbabilityMeasure A.μξ := ha.1
      have U : {ξ | (A.naCost ξ:ℝ) ≤ T} = univ := eq_univ_of_forall fun ξ =>
        (show (A.naCost ξ:ℝ) ≤ n by exact_mod_cast H ξ).trans R
      have J := HC A ha
      rw [U,measure_univ] at J
      have Z : ENNReal.ofReal ((9/2)*δ) < 1 := by
        rw [←ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith [hδ.2])
      exact (not_lt_of_ge J) Z
    exact_mod_cast (show ⌊T⌋₊+1 ≤ n from Nat.succ_le_of_lt ((Nat.floor_lt hT.le).2 X))
  · intro hs
    unfold Cna
    refine le_iInf fun A => le_iInf fun ha => (ENNReal.ofReal_le_ofReal ?_).trans (HE A ha)
    exact mul_le_mul_of_nonneg_right (by linarith) hT.le
  · unfold Cna
    exact le_iInf fun A => le_iInf fun ha => nonadaptive_information_lower hb hγ hδ hg A ha
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem metric_distance_nonneg {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d) (i j : ι) :
    0 ≤ d i j := by
  have H := hd.2.2 i j i
  rw [hd.1 i,hd.2.1 j i] at H
  linarith

theorem workload_lower_upper {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ r : ℝ} (hr : r < γ) {Z : Finset ι} (hZ : Z.Nonempty)
    {w : ι → ℝ} (hw0 : ∀ j, 0 ≤ w j)
    (hwZ : ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (γ-r-d z j) 0)^2)
    (hwopt : ∑ j, w j = regionWorkload d γ Z r) :
    ((γ-r)^2)⁻¹ ≤ regionWorkload d γ Z r ∧
    regionWorkload d γ Z r ≤ (Z.card:ℝ)*((γ-r)^2)⁻¹ := by
  classical
  let η := γ-r
  have ηp : 0 < η := sub_pos.mpr hr
  have η2 : 0 < η^2 := by positivity
  obtain ⟨z,hz⟩ := hZ
  have Y : 1 ≤ (∑ j, w j)*η^2 := calc
    1 ≤ ∑ j, w j * (max (η-d z j) 0)^2 := hwZ z hz
    _ ≤ ∑ j, w j * η^2 := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith [metric_distance_nonneg hd z j]) ηp.le) 2)
        (hw0 j)
    _ = _ := (Finset.sum_mul ..).symm
  have lower : (η^2)⁻¹ ≤ regionWorkload d γ Z r := by
    rw [←hwopt,←one_div]
    exact (div_le_iff₀ η2).2 Y
  let u : ι → ℝ := fun j => if j ∈ Z then (η^2)⁻¹ else 0
  have u0 (j : ι) : 0 ≤ u j := by unfold u; split <;> positivity
  have uZ (x : ι) (hx : x ∈ Z) : 1 ≤ ∑ j, u j * (max (γ-r-d x j) 0)^2 := by
    have H := Finset.single_le_sum (f := fun j => u j * (max (γ-r-d x j) 0)^2)
      (fun j (_ : j ∈ Finset.univ) => mul_nonneg (u0 j) (sq_nonneg _)) (Finset.mem_univ x)
    change u x * (max (η-d x x) 0)^2 ≤ _ at H
    simpa [u,hx,hd.1 x,max_eq_left ηp.le,η2.ne'] using H
  have uS : (∑ j, u j) = (Z.card:ℝ)*(η^2)⁻¹ := by
    simp [u, ←Finset.sum_filter, nsmul_eq_mul]
  refine ⟨lower,?_⟩
  unfold regionWorkload
  refine csInf_le ⟨0,?_⟩ ⟨u,u0,uS,uZ⟩
  rintro q ⟨v,h0,rfl,_⟩
  exact Finset.sum_nonneg fun j _ => h0 j

theorem drawLaw_probability {ι : Type} [Fintype ι] [MeasurableSpace ι] (w : ι → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j, w j) : IsProbabilityMeasure (drawLaw w) := by
  classical
  refine ⟨?_⟩
  unfold drawLaw
  let W := ∑ j, w j
  rw [Measure.finsetSum_apply _ _ _]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (hw0 j) hW.le)]
  simp_rw [div_eq_mul_inv,←Finset.sum_mul]
  rw [mul_inv_cancel₀ hW.ne', ENNReal.ofReal_one]

def screenCount {ι : Type} [DecidableEq ι] (T : ℕ) (I : ℕ → ι) (j : ι) : ℕ :=
  ((Finset.range T).filter (fun s => I s = j)).card

theorem screenCount_step {ι : Type} [DecidableEq ι] (T : ℕ) (I : ℕ → ι) (j : ι) :
    screenCount (T+1) I j = screenCount T I j + if I T = j then 1 else 0 := by
  unfold screenCount
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases h : I T = j <;> simp [h, Finset.notMem_range_self]

theorem screenCount_mono {ι : Type} [DecidableEq ι] (I : ℕ → ι) (j : ι) {s T : ℕ}
    (h : s ≤ T) : screenCount s I j ≤ screenCount T I j :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem screenIndex_lt {ι : Type} [DecidableEq ι] (I : ℕ → ι) {s T : ℕ}
    (h : s < T) : screenCount s I (I s) < screenCount T I (I s) := by
  have H := screenCount_mono I (I s) (show s+1 ≤ T by omega)
  rw [screenCount_step,if_pos rfl] at H
  omega

theorem screen_stat_congr {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ r : ℝ)
    (z : ι) (I : ℕ → ι) (ω ω' : ι → ℕ → ℝ) (T : ℕ)
    (h : ∀ j t, t < screenCount T I j → ω j t = ω' j t) :
    screenStat d γ r z I ω T = screenStat d γ r z I ω' T := by
  unfold screenStat
  apply Finset.sum_congr rfl
  intro s hs
  have H : screenObs I ω s = screenObs I ω' s :=
    h (I s) (screenCount s I (I s)) (screenIndex_lt I (Finset.mem_range.mp hs))
  rw [H]

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem stream_slot_measurable {ι : Type} (i : ι × ℕ) :
    Measurable (fun ω : ι → ℕ → ℝ => ω i.1 i.2) :=
  (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)

theorem stream_slot_map {ι : Type} (P : Instance ι) (i : ι × ℕ) :
    (streamLaw P).map (fun ω : ι → ℕ → ℝ => ω i.1 i.2) = P.law i.1 := by
  change (streamLaw P).map (((fun v : ℕ → ℝ => v i.2)) ∘ (fun ω : ι → ℕ → ℝ => ω i.1)) = _
  rw [← Measure.map_map (measurable_pi_apply i.2) (measurable_pi_apply i.1)]
  unfold streamLaw
  rw [Measure.infinitePi_map_eval,Measure.infinitePi_map_eval]

theorem stream_slot_indep {ι : Type} (P : Instance ι) :
    iIndepFun (fun (i : ι × ℕ) (ω : ι → ℕ → ℝ) => ω i.1 i.2) (streamLaw P) :=
  iIndepFun_uncurry_infinitePi' (fun i (_ : ℕ) => P.law i)
    (X := fun _ _ x => x) (fun _ _ => measurable_id)

def roundOneSlot {ι : Type} [DecidableEq ι] (I : ℕ → ι) (s : ℕ) : ι × ℕ :=
  (I s, screenCount s I (I s))

theorem roundOneSlot_injective {ι : Type} [DecidableEq ι] (I : ℕ → ι) :
    Function.Injective (roundOneSlot I) := by
  intro s t H
  have E := congrArg Prod.fst H
  have C := congrArg Prod.snd H
  change I s = I t at E
  change screenCount s I (I s) = screenCount t I (I t) at C
  rcases lt_trichotomy s t with Hst|He|Hts
  · have Q := screenIndex_lt I Hst
    rw [E] at C Q
    omega
  · exact He
  · have Q := screenIndex_lt I Hts
    rw [← E] at C Q
    omega

theorem roundOneSlot_separated {ι : Type} [DecidableEq ι] (I : ℕ → ι)
    {s T : ℕ} (hs : s < T) {j : ι} {t : ℕ} (ht : screenCount T I j ≤ t) :
    roundOneSlot I s ≠ (j,t) := by
  intro H
  have E := congrArg Prod.fst H
  have C := congrArg Prod.snd H
  change I s = j at E
  change screenCount s I (I s) = t at C
  have Q := screenIndex_lt I hs
  rw [C,E] at Q
  exact (not_lt_of_ge ht) Q

theorem stream_slots_integral_prod {ι α : Type} [Fintype α] (P : Instance ι)
    (i : α → ι × ℕ) (hi : Function.Injective i) (f : α → ℝ → ℝ)
    (hf : ∀ j, Measurable (f j)) :
    (∫ ω, ∏ j, f j (ω (i j).1 (i j).2) ∂streamLaw P) =
      ∏ j, ∫ x, f j x ∂P.law (i j).1 := by
  have X := (stream_slot_indep P).precomp hi
  have E := X.integral_fun_prod_comp (f := f)
    (fun j => (stream_slot_measurable (i j)).aemeasurable)
    (fun j => (hf j).aestronglyMeasurable)
  rw [E]
  apply Finset.prod_congr rfl
  intro j _
  rw [← integral_map (stream_slot_measurable (i j)).aemeasurable (hf j).aestronglyMeasurable,
    stream_slot_map]

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false
namespace MetricMinTest

noncomputable def score (a c x : ℝ) : ℝ := a*(x-c)-a^2/2

theorem law_ae_unit {ι : Type} (P : Instance ι) (j : ι) :
    ∀ᵐ x ∂P.law j, x ∈ Icc (-1:ℝ) 1 :=
  ae_iff.mpr (P.support j)

theorem score_law_centered {ι : Type} (P : Instance ι) (j : ι) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t*(x-P.mean j))) (P.law j) ∧
    (∫ x, Real.exp (t*(x-P.mean j)) ∂P.law j) ≤ Real.exp (t^2/2) := by
  have H := hasSubgaussianMGF_of_mem_Icc (X := fun x : ℝ => x)
    aemeasurable_id (law_ae_unit P j)
  have HI := H.integrable_exp_mul t
  have HB := H.mgf_le t
  have C : (‖(1:ℝ) - (-1)‖₊ / 2)^2 = (1:ℝ≥0) := by norm_num
  rw [C] at HB
  simpa [Instance.mean,mgf] using And.intro HI HB

theorem score_law_exp_upper {ι : Type} (P : Instance ι) (j : ι) (a c s : ℝ) :
    Integrable (fun x : ℝ => Real.exp (s*score a c x)) (P.law j) ∧
    (∫ x, Real.exp (s*score a c x) ∂P.law j) ≤
      Real.exp (s*(a*(P.mean j-c)-a^2/2)+(s*a)^2/2) := by
  have H := score_law_centered P j (s*a)
  let C := s*(a*(P.mean j-c)-a^2/2)
  have E (x : ℝ) : Real.exp (s*score a c x) =
      Real.exp C * Real.exp ((s*a)*(x-P.mean j)) := by
    rw [←Real.exp_add]
    congr 1
    unfold score C
    ring
  simp_rw [E]
  refine ⟨H.1.const_mul _,?_⟩
  rw [integral_const_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_left H.2 (Real.exp_pos _).le

theorem score_law_null {ι : Type} (P : Instance ι) (j : ι) {a c : ℝ}
    (ha : 0 ≤ a) (hc : P.mean j ≤ c) :
    (∫ x, Real.exp (score a c x) ∂P.law j) ≤ 1 := by
  have H := (score_law_exp_upper P j a c 1).2
  simp only [one_mul] at H
  exact H.trans (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hc)]))

theorem score_law_positive {ι : Type} (P : Instance ι) (j : ι) {a c : ℝ}
    (ha : 0 ≤ a) (hc : c+a ≤ P.mean j) :
    (∫ x, Real.exp (-(score a c x)/2) ∂P.law j) ≤ Real.exp (-a^2/8) := by
  have H := (score_law_exp_upper P j a c (-1/2)).2
  have E (x : ℝ) : -score a c x/2 = (-1/2)*score a c x := by ring
  simp_rw [E]
  apply H.trans
  apply Real.exp_le_exp.mpr
  have R : 0 ≤ a * (P.mean j-c-a) := mul_nonneg ha (by linarith)
  nlinarith only [R]

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

noncomputable def screenWeight {ι : Type} (d : ι → ι → ℝ) (γ r : ℝ) (z j : ι) : ℝ :=
  max (γ-r-d z j) 0

theorem cover_violator {ι : Type} (d : ι → ι → ℝ) {r : ℝ} {Z : Finset ι}
    (hZ : IsRCover d Z r) {P : Instance ι} (hP : InClass d P) (hV : IsViolating P) :
    ∃ z ∈ Z, P.mean z < r := by
  obtain ⟨i,hi⟩ := hV
  obtain ⟨z,hz,hd⟩ := hZ.2 i
  have E := (neg_le_of_abs_le (hP i z))
  exact ⟨z,hz,by linarith⟩

theorem screen_null_center {ι : Type} (d : ι → ι → ℝ) {r : ℝ} {P : Instance ι}
    (hp : InClass d P) {z : ι} (hz : P.mean z ≤ r) (j : ι) :
    P.mean j ≤ r+d z j := by
  have E := neg_le_of_abs_le (hp z j)
  linarith

theorem exp_neg_eighth_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.exp (-u/8) ≤ 1-u/16 := by
  have P : 0 < 1+u/8 := by positivity
  calc
    Real.exp (-u/8) = (Real.exp (u/8))⁻¹ := by rw [←Real.exp_neg]; congr 1; ring
    _ ≤ (1+u/8)⁻¹ := inv_anti₀ P (by simpa [add_comm] using Real.add_one_le_exp (u/8))
    _ ≤ 1-u/16 := by
      rw [←one_div]
      apply (div_le_iff₀ P).2
      nlinarith only [mul_nonneg h0 (show 0 ≤ 8-u by linarith)]

theorem screen_weight_sq_le {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ r : ℝ} (hγ : γ ≤ 1/4) (hr : 0 ≤ r) (z j : ι) : (screenWeight d γ r z j)^2 ≤ 1 := by
  unfold screenWeight
  have H := metric_distance_nonneg hd z j
  have R : max (γ-r-d z j) 0 ≤ 1 := max_le (by linarith) zero_le_one
  simpa using pow_le_pow_left₀ (le_max_right (γ-r-d z j) 0) R 2

theorem screen_row_null {ι : Type} (d : ι → ι → ℝ) (γ r : ℝ) {P : Instance ι}
    (hp : InClass d P) {z : ι} (hz : P.mean z ≤ r) (j : ι) :
    (∫ x, Real.exp (score (screenWeight d γ r z j) (r+d z j) x) ∂P.law j) ≤ 1 := by
  exact score_law_null P j (le_max_right _ _) (screen_null_center d hp hz j)

theorem screen_row_positive {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ r : ℝ} (hγ : γ ≤ 1/4) (hr : 0 ≤ r) {P : Instance ι} (hp : IsPositive d γ P)
    (z j : ι) :
    (∫ x, Real.exp (-score (screenWeight d γ r z j) (r+d z j) x/2) ∂P.law j) ≤
      1-(screenWeight d γ r z j)^2/16 := by
  by_cases H : γ-r-d z j ≤ 0
  · simp [screenWeight,max_eq_right H,score]
  · have H0 : 0 ≤ γ-r-d z j := le_of_lt (lt_of_not_ge H)
    have HS : r+d z j+screenWeight d γ r z j ≤ P.mean j := by
      rw [screenWeight,max_eq_left H0]
      linarith [hp.2 j]
    exact (score_law_positive P j (le_max_right _ _) HS).trans
      (exp_neg_eighth_le (sq_nonneg _) (screen_weight_sq_le hd hγ hr z j))

theorem weighted_average_screen_row {ι : Type} [Fintype ι] (w a x : ι → ℝ)
    (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) (hX : ∀ j, x j ≤ 1-(a j)^2/16)
    (ha : 1 ≤ ∑ j,w j*(a j)^2) :
    (∑ j,(w j/(∑ i,w i))*x j) ≤ Real.exp (-(16*(∑ i,w i))⁻¹) := by
  let W := ∑ i,w i
  have W0 : 0 < W := hW
  have E (j : ι) :
      (w j/W)*(1-(a j)^2/16) = w j/W-(w j*(a j)^2)/(W*16) := by ring
  change (∑ j, (w j/W)*x j) ≤ Real.exp (-(16*W)⁻¹)
  calc
    _ ≤ ∑ j, (w j/W)*(1-(a j)^2/16) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hX j) (div_nonneg (h0 _) W0.le)
    _ = 1-(∑ j,w j*(a j)^2)/(W*16) := by
      simp_rw [E,Finset.sum_sub_distrib,←Finset.sum_div]
      change W/W-(∑ j,w j*a j^2)/(W*16) = _
      rw [div_self W0.ne']
    _ ≤ 1-(16*W)⁻¹ := by
      simp only [←one_div]
      rw [mul_comm 16 W]
      gcongr
    _ ≤ _ := by simpa [add_comm,sub_eq_add_neg] using Real.add_one_le_exp (-(16*W)⁻¹)

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

noncomputable def screenCandidates {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ)
    (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) : Finset ι := by
  classical
  exact Z.filter fun z => screenStat d γ r z I ω T < L

noncomputable def screenSecond (η L : ℝ) (M : ℕ) : ℕ :=
  ⌈32*(η^2)⁻¹*(L+Real.log (M:ℝ))⌉₊

def screenCap (K : Option ℕ) (M : ℕ) : Prop :=
  match K with | none => True | some n => M ≤ n

noncomputable def screenTester {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (K : Option ℕ) : RoundTester ι 2 := by
  classical
  exact {
    Ξ := ℕ → ι
    μξ := Measure.infinitePi fun _ : ℕ => drawLaw w
    counts := fun s I ω j =>
      let S := screenCandidates d γ r L Z T I ω
      if s = 0 then screenCount T I j else if screenCap K S.card ∧ j ∈ S
      then screenSecond (γ-r) L S.card else 0
    accept := fun I ω =>
      let S := screenCandidates d γ r L Z T I ω
      decide (screenCap K S.card ∧ ∀ z ∈ S, L ≤ oneStreamStat (γ-r) r
        (fun t => ω z (screenCount T I z + t)) (screenSecond (γ-r) L S.card)) }

theorem screenCandidates_congr {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ)
    (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (I : ℕ → ι) (ω ω' : ι → ℕ → ℝ)
    (h : ∀ j t, t < screenCount T I j → ω j t = ω' j t) :
    screenCandidates d γ r L Z T I ω = screenCandidates d γ r L Z T I ω' := by
  classical
  ext j
  simp only [screenCandidates,Finset.mem_filter]
  rw [screen_stat_congr d γ r j I ω ω' T h]

theorem screenTester_counts_first {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (K : Option ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) (j : ι) :
    (screenTester d γ r L Z T w K).counts 0 I ω j = screenCount T I j := by
  simp [screenTester]

theorem screenTester_counts_second {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (K : Option ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) (j : ι) :
    (screenTester d γ r L Z T w K).counts 1 I ω j =
      let S := screenCandidates d γ r L Z T I ω
      open Classical in
      if screenCap K S.card ∧ j ∈ S then screenSecond (γ-r) L S.card else 0 := by
  simp [screenTester]

theorem screenTester_prefix_second {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (K : Option ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) (j : ι) :
    (screenTester d γ r L Z T w K).prefixCount 1 I ω j = screenCount T I j := by
  have E : Finset.univ.filter (fun s : Fin 2 => s < 1) = {0} := by decide
  simp only [RoundTester.prefixCount,E,Finset.sum_singleton,screenTester_counts_first]

theorem screenTester_total {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (K : Option ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) (j : ι) :
    (screenTester d γ r L Z T w K).totalCount I ω j =
      screenCount T I j + (screenTester d γ r L Z T w K).counts 1 I ω j := by
  simp only [RoundTester.totalCount,Fin.sum_univ_two,screenTester_counts_first]

theorem screenTester_adapted {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ) (K : Option ℕ) :
    (screenTester d γ r L Z T w K).IsAdapted := by
  classical
  constructor
  · intro s I ω ω' h
    change (ℕ → ι) at I
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl|rfl
    · funext j
      simp only [screenTester_counts_first]
    · funext j
      have HE : screenCandidates d γ r L Z T I ω = screenCandidates d γ r L Z T I ω' := by
        apply screenCandidates_congr
        simpa only [screenTester_prefix_second] using h
      simp only [screenTester_counts_second,HE]
  · intro I ω ω' h
    change (ℕ → ι) at I
    let S := screenCandidates d γ r L Z T I ω
    have H0 (j : ι) (t : ℕ) (ht : t < screenCount T I j) : ω j t = ω' j t := by
      apply h
      rw [screenTester_total]
      omega
    have HE : S = screenCandidates d γ r L Z T I ω' := screenCandidates_congr d γ r L Z T I ω ω' H0
    have step (z : ι) (hz : z ∈ S) (hc : screenCap K S.card) :
        oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) (screenSecond (γ-r) L S.card) =
        oneStreamStat (γ-r) r (fun t => ω' z (screenCount T I z+t)) (screenSecond (γ-r) L S.card) := by
      unfold oneStreamStat
      congr 2
      apply Finset.sum_congr rfl
      intro i hi
      have H : ω z (screenCount T I z+i) = ω' z (screenCount T I z+i) := by
        apply h
        rw [screenTester_total,screenTester_counts_second]
        change screenCount T I z+i < screenCount T I z+
          (if screenCap K S.card ∧ z ∈ S then screenSecond (γ-r) L S.card else 0)
        rw [if_pos ⟨hc,hz⟩]
        exact Nat.add_lt_add_left (Finset.mem_range.mp hi) _
      simpa only [H]
    have P :
        (screenCap K S.card ∧ ∀ z ∈ S, L ≤ oneStreamStat (γ-r) r
          (fun t => ω z (screenCount T I z + t)) (screenSecond (γ-r) L S.card)) ↔
        (screenCap K S.card ∧ ∀ z ∈ S, L ≤ oneStreamStat (γ-r) r
          (fun t => ω' z (screenCount T I z + t)) (screenSecond (γ-r) L S.card)) := by
      constructor
      · rintro ⟨hc,hp⟩
        exact ⟨hc,fun z hz => (step z hz hc) ▸ (hp z hz)⟩
      · rintro ⟨hc,hp⟩
        exact ⟨hc,fun z hz => (step z hz hc).symm ▸ (hp z hz)⟩
    simp only [screenTester,←HE]
    exact Bool.decide_congr P

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem measurable_lookup {α β κ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Countable κ] (idx : α → κ) (f : κ → α → β)
    (hi : ∀ i, MeasurableSet {x | idx x = i}) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (idx x) x) := by
  intro s hs
  have E : (fun x => f (idx x) x) ⁻¹' s = ⋃ i, {x | idx x = i} ∩ (f i ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨idx x,rfl,h⟩,fun ⟨i,he,h⟩ => he.symm ▸ h⟩
  rw [E]
  exact MeasurableSet.iUnion fun i => (hi i).inter (hf i hs)

theorem measurable_screenCount {ι : Type} [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (j : ι) (T : ℕ) : Measurable (fun I : ℕ → ι => screenCount T I j) := by
  induction T with
  | zero => simp [screenCount]
  | succ T ih =>
      simp_rw [screenCount_step]
      apply ih.add
      have h : Measurable (fun I : ℕ → ι => I T) := measurable_pi_apply T
      have E : MeasurableSet {I : ℕ → ι | I T = j} := h (measurableSet_singleton j)
      exact measurable_const.ite E measurable_const

abbrev ScreenSpace (ι : Type) := (ℕ → ι) × (ι → ℕ → ℝ)

theorem measurable_stack_at {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (j : ScreenSpace ι → ι) (t : ι → ScreenSpace ι → ℕ)
    (hj : Measurable j) (ht : ∀ i, Measurable (t i)) :
    Measurable (fun p : ScreenSpace ι => p.2 (j p) (t (j p) p)) := by
  apply measurable_lookup j (fun i p => p.2 i (t i p))
    (fun i => hj (measurableSet_singleton i))
  intro i
  apply measurable_lookup (t i) (fun n p => p.2 i n) (fun n => ht i (measurableSet_singleton n))
  intro n
  have hi : Measurable (fun ω : ι → ℕ → ℝ => ω i) := measurable_pi_apply i
  have hn : Measurable (fun u : ℕ → ℝ => u n) := measurable_pi_apply n
  exact (hn.comp hi).comp measurable_snd

theorem measurable_screenObs {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (s : ℕ) :
    Measurable (fun p : ScreenSpace ι => screenObs p.1 p.2 s) :=
  measurable_stack_at (fun p => p.1 s) (fun i p => screenCount s p.1 i)
    ((measurable_pi_apply s).comp measurable_fst)
    (fun i => (measurable_screenCount i s).comp measurable_fst)

theorem measurable_screenStat {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r : ℝ) (z : ι) (T : ℕ) :
    Measurable (fun p : ScreenSpace ι => screenStat d γ r z p.1 p.2 T) := by
  unfold screenStat
  apply Finset.measurable_fun_sum
  intro s _
  have D : Measurable (fun p : ScreenSpace ι => d z (p.1 s)) :=
    (measurable_of_countable (d z)).comp ((measurable_pi_apply s).comp measurable_fst)
  have O := measurable_screenObs (ι:=ι) s
  fun_prop

theorem measurableSet_screenCandidates_fiber {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (S : Finset ι) :
    MeasurableSet {p : ScreenSpace ι | screenCandidates d γ r L Z T p.1 p.2=S} := by
  classical
  let V (j : ι) : Set (ScreenSpace ι) := {p | j ∈ Z ∧ screenStat d γ r j p.1 p.2 T < L}
  have VM (j : ι) : MeasurableSet (V j) := by
    by_cases H : j ∈ Z
    · simpa [V,H] using measurableSet_lt (measurable_screenStat d γ r j T) measurable_const
    · simp [V,H]
  let F (j : ι) : Set (ScreenSpace ι) := if j ∈ S then V j else (V j)ᶜ
  have E : {p : ScreenSpace ι | screenCandidates d γ r L Z T p.1 p.2=S} = ⋂ j, F j := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Finset.ext_iff,screenCandidates,Finset.mem_filter]
    refine forall_congr' fun j => ?_
    by_cases H : j ∈ S <;> simp [F,V,H]
  rw [E]
  exact MeasurableSet.iInter fun j => by
    unfold F
    split
    · exact VM j
    · exact (VM j).compl

theorem measurable_second_stat {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (η r : ℝ) (j : ι) (T n : ℕ) :
    Measurable (fun p : ScreenSpace ι =>
      oneStreamStat η r (fun t => p.2 j (screenCount T p.1 j+t)) n) := by
  unfold oneStreamStat
  apply Measurable.sub _ measurable_const
  apply Measurable.const_mul _
  apply Finset.measurable_fun_sum
  intro t _
  apply Measurable.sub _ measurable_const
  let f (p : ScreenSpace ι) := screenCount T p.1 j + t
  exact measurable_lookup f (fun k (p : ScreenSpace ι) => p.2 j k)
    (fun k => (((measurable_screenCount j T).comp measurable_fst).add_const t) (measurableSet_singleton k))
    (fun k => by
      have hj : Measurable (fun ω : ι → ℕ → ℝ => ω j) := measurable_pi_apply j
      have hk : Measurable (fun u : ℕ → ℝ => u k) := measurable_pi_apply k
      exact (hk.comp hj).comp measurable_snd)

theorem measurableSet_screen_accept_fixed {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (η r L : ℝ) (T : ℕ) (K : Option ℕ) (S : Finset ι) :
    MeasurableSet {p : ScreenSpace ι | screenCap K S.card ∧ ∀ z ∈ S,
      L ≤ oneStreamStat η r (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond η L S.card)} := by
  by_cases H : screenCap K S.card
  · simp only [H,true_and]
    let F (z : ι) : Set (ScreenSpace ι) := {p | L ≤ oneStreamStat η r
      (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond η L S.card)}
    have E : {p : ScreenSpace ι | ∀ z ∈ S, L ≤ oneStreamStat η r
        (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond η L S.card)} =
        ⋂ z : ι, ⋂ _hz : z ∈ S, F z := by ext p; simp [F]
    rw [E]
    exact MeasurableSet.iInter (fun z => MeasurableSet.iInter fun _hz : z ∈ S =>
      measurableSet_le measurable_const (measurable_second_stat η r z T (screenSecond η L S.card)))
  · simp [H]

theorem measurableSet_screenTester_accept {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ)
    (w : ι → ℝ) (K : Option ℕ) :
    MeasurableSet {p : (screenTester d γ r L Z T w K).Ξ × (ι → ℕ → ℝ) |
      (screenTester d γ r L Z T w K).accept p.1 p.2 = true} := by
  classical
  change MeasurableSet {p : ScreenSpace ι | _}
  let idx (p : ScreenSpace ι) := screenCandidates d γ r L Z T p.1 p.2
  let A (S : Finset ι) : Set (ScreenSpace ι) := {p | screenCap K S.card ∧ ∀ z ∈ S,
      L ≤ oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond (γ-r) L S.card)}
  have E : {p : ScreenSpace ι | (screenTester d γ r L Z T w K).accept p.1 p.2 = true} =
      ⋃ S : Finset ι, {p | idx p = S} ∩ A S := by
    ext p
    simp only [Set.mem_setOf_eq,screenTester,decide_eq_true_eq,Set.mem_iUnion,Set.mem_inter_iff]
    change p ∈ A (idx p) ↔ ∃ S, idx p = S ∧ p ∈ A S
    exact ⟨fun h => ⟨idx p,rfl,h⟩,fun ⟨S,h,e⟩ => h.symm ▸ e⟩
  rw [E]
  exact MeasurableSet.iUnion fun S =>
    (measurableSet_screenCandidates_fiber d γ r L Z T S).inter (measurableSet_screen_accept_fixed _ _ _ _ _ _)

theorem measurable_screenTester_cost {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ)
    (w : ι → ℝ) (K : Option ℕ) :
    Measurable (fun p : (screenTester d γ r L Z T w K).Ξ × (ι → ℕ → ℝ) =>
      ((screenTester d γ r L Z T w K).cost p.1 p.2 : ENNReal)) := by
  classical
  change Measurable (fun p : ScreenSpace ι => ((screenTester d γ r L Z T w K).cost p.1 p.2 : ENNReal))
  refine (measurable_of_countable (fun n : ℕ => (n : ENNReal))).comp ?_
  simp only [RoundTester.cost,screenTester_total]
  refine Finset.measurable_fun_sum _ fun j _ => ((measurable_screenCount j T).comp measurable_fst).add ?_
  simp only [screenTester_counts_second]
  let idx (p : ScreenSpace ι) := screenCandidates d γ r L Z T p.1 p.2
  exact measurable_lookup idx
    (fun S _ => if screenCap K S.card ∧ j ∈ S then screenSecond (γ-r) L S.card else 0)
    (fun S => measurableSet_screenCandidates_fiber d γ r L Z T S) fun _ => measurable_const


end MetricMinTest

end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem stream_slot_ae_unit {ι : Type} (P : Instance ι) (i : ι × ℕ) :
    ∀ᵐ ω ∂streamLaw P, ω i.1 i.2 ∈ Icc (-1:ℝ) 1 := by
  rw [ae_iff]
  change streamLaw P ((fun ω => ω i.1 i.2) ⁻¹' (Icc (-1:ℝ) 1)ᶜ) = 0
  rw [← Measure.map_apply (stream_slot_measurable i) measurableSet_Icc.compl,stream_slot_map]
  exact P.support i.1

theorem stream_all_ae_unit {ι : Type} [Fintype ι] (P : Instance ι) :
    ∀ᵐ ω ∂streamLaw P, ∀ j n, ω j n ∈ Icc (-1:ℝ) 1 :=
  ae_all_iff.2 fun j => ae_all_iff.2 fun n => stream_slot_ae_unit P (j,n)

theorem score_bound_on_unit (a c x v : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    v*score a c x ≤ |v| * (|a| * (1+|c|)+a^2/2) := by
  have B : |x| ≤ 1 := abs_le.mpr hx
  calc
    v*score a c x ≤ |v*score a c x| := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        |score a c x| ≤ |a*(x-c)|+|a^2/2| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a^2/2)]
          gcongr
          exact (abs_sub _ _).trans (by linarith)

theorem measurable_screenMgf_integrand {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r : ℝ) (z : ι) (T : ℕ) (v : ℝ) :
    Measurable (fun p : ScreenSpace ι => Real.exp (v*screenStat d γ r z p.1 p.2 T)) :=
  Real.measurable_exp.comp ((measurable_screenStat d γ r z T).const_mul v)

theorem screenMgf_integrable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r : ℝ) (z : ι) (T : ℕ) (v : ℝ)
    {μ : Measure (ℕ → ι)} [IsProbabilityMeasure μ] (P : Instance ι) :
    Integrable (fun p : ScreenSpace ι => Real.exp (v*screenStat d γ r z p.1 p.2 T)) (μ.prod (streamLaw P)) := by
  let a := screenWeight d γ r z
  let c (j : ι) := r+d z j
  let M := ∑ j : ι, |v| * (|a j| * (1+|c j|)+(a j)^2/2)
  have K : ∀ᵐ p : ScreenSpace ι ∂μ.prod (streamLaw P), ∀ j n, p.2 j n ∈ Icc (-1:ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).2
    · exact ae_of_all _ fun _ => stream_all_ae_unit P
    · have E : {p : ScreenSpace ι | ∀ j n, p.2 j n ∈ Icc (-1:ℝ) 1} =
          ⋂ j : ι, ⋂ n : ℕ, (fun p : ScreenSpace ι => p.2 j n) ⁻¹' Icc (-1:ℝ) 1 := by
        ext p
        simp
      rw [E]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun n =>
        ((stream_slot_measurable (j,n)).comp measurable_snd) measurableSet_Icc
  apply Integrable.of_mem_Icc (0:ℝ) (Real.exp (T*M))
    (measurable_screenMgf_integrand d γ r z T v).aemeasurable
  filter_upwards [K] with p hp
  refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
  have H (s : ℕ) : v*score (a (p.1 s)) (c (p.1 s)) (screenObs p.1 p.2 s) ≤ M := by
    apply (score_bound_on_unit _ _ _ _ (hp (p.1 s) _)).trans
    exact Finset.single_le_sum (f := fun j => |v| * (|a j| * (1+|c j|)+(a j)^2/2))
      (fun j (_ : j ∈ Finset.univ) => by positivity) (Finset.mem_univ _)
  have E : screenStat d γ r z p.1 p.2 T =
      ∑ s ∈ Finset.range T, score (a (p.1 s)) (c (p.1 s)) (screenObs p.1 p.2 s) := by
    unfold screenStat
    apply Finset.sum_congr rfl
    intro s _
    simp [a,c,score,screenWeight,sub_sub]
  rw [E,Finset.mul_sum]
  calc
    _ ≤ ∑ _s ∈ Finset.range T, M := Finset.sum_le_sum fun s _ => H s
    _ = _ := by simp [nsmul_eq_mul]

theorem drawLaw_integral {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (w f : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) :
    (∫ j, f j ∂drawLaw w) = ∑ j, (w j/(∑ i,w i))*f j := by
  unfold drawLaw
  rw [integral_finsetSum_measure]
  · simp [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (div_nonneg (h0 _) hW.le)]
  · intro j _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem screen_seed_mgf {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ r v : ℝ)
    (z : ι) (T : ℕ) (I : ℕ → ι) (P : Instance ι) :
    (∫ ω, Real.exp (v*screenStat d γ r z I ω T) ∂streamLaw P) =
      ∏ s : Fin T, ∫ x, Real.exp (v*score (screenWeight d γ r z (I s))
        (r+d z (I s)) x) ∂P.law (I s) := by
  let g (s : Fin T) (x : ℝ) := Real.exp
    (v*score (screenWeight d γ r z (I s)) (r+d z (I s)) x)
  have E (ω : ι → ℕ → ℝ) :
      Real.exp (v*screenStat d γ r z I ω T) = ∏ s : Fin T, g s (screenObs I ω s) := by
    unfold screenStat g
    rw [Finset.mul_sum,←Fin.sum_univ_eq_sum_range,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro s _
    simp [score,screenWeight,sub_sub]
  simp_rw [E]
  apply stream_slots_integral_prod P (fun s : Fin T => roundOneSlot I s)
  · exact (roundOneSlot_injective I).comp Fin.val_injective
  · intro s
    unfold g score
    fun_prop

theorem draws_integral_prod {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure ι} [IsProbabilityMeasure μ] (f : ι → ℝ) (T : ℕ) :
    (∫ I : ℕ → ι, (∏ s : Fin T, f (I s)) ∂Measure.infinitePi (fun _ : ℕ => μ)) =
      (∫ x, f x ∂μ)^T := by
  let D := Measure.infinitePi (fun _ : ℕ => μ)
  have H := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ x => x)
    (fun _ => measurable_id)
  have J := (H.precomp (Fin.val_injective (n:=T))).integral_fun_prod_comp
    (f := fun _ => f) (fun s => (measurable_pi_apply (s:ℕ)).aemeasurable)
    (fun _ => (measurable_of_countable f).aestronglyMeasurable)
  rw [J]
  have E (s : Fin T) : (∫ I : ℕ → ι, f (I s) ∂D) = ∫ x, f x ∂μ := by
    rw [← integral_map (measurable_pi_apply (s:ℕ)).aemeasurable (measurable_of_countable f).aestronglyMeasurable]
    rw [Measure.infinitePi_map_eval]
  change (∏ s : Fin T, ∫ I : ℕ → ι, f (I s) ∂D) = _
  simp_rw [E]
  simp

theorem screen_joint_mgf {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r v : ℝ) (z : ι) (T : ℕ)
    (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) (P : Instance ι) :
    (∫ p : ScreenSpace ι, Real.exp (v*screenStat d γ r z p.1 p.2 T)
        ∂(Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P)) =
      (∑ j,(w j/(∑ i,w i))*(∫ x, Real.exp (v*score (screenWeight d γ r z j)
        (r+d z j) x) ∂P.law j))^T := by
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
  rw [integral_prod _ (screenMgf_integrable d γ r z T v P)]
  simp_rw [screen_seed_mgf]
  let f (j : ι) := ∫ x, Real.exp (v*score (screenWeight d γ r z j) (r+d z j) x) ∂P.law j
  change (∫ I : ℕ → ι, ∏ s : Fin T, f (I s) ∂Measure.infinitePi (fun _ : ℕ => drawLaw w)) =
    (∑ j,(w j/(∑ i,w i))*f j)^T
  rw [draws_integral_prod f T,drawLaw_integral w f h0 hW]

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

noncomputable def screeningLaw {ι : Type} [Fintype ι] [MeasurableSpace ι] (w : ι → ℝ)
    (P : Instance ι) : Measure (ScreenSpace ι) :=
  (Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P)

theorem screeningLaw_probability {ι : Type} [Fintype ι] [MeasurableSpace ι] (w : ι → ℝ)
    (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) (P : Instance ι) :
    IsProbabilityMeasure (screeningLaw w P) := by
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
  unfold screeningLaw
  infer_instance

theorem screening_null_tail {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (z : ι) (T : ℕ)
    (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j)
    (P : Instance ι) (hp : InClass d P) (hz : P.mean z ≤ r) :
    (screeningLaw w P) {p | L ≤ screenStat d γ r z p.1 p.2 T} ≤ ENNReal.ofReal (Real.exp (-L)) := by
  let μ := screeningLaw w P
  letI : IsProbabilityMeasure μ := screeningLaw_probability w h0 hW P
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
  let X (p : ScreenSpace ι) := screenStat d γ r z p.1 p.2 T
  have E : (∑ j,(w j/(∑ i,w i))*(∫ x, Real.exp (score (screenWeight d γ r z j)
      (r+d z j) x) ∂P.law j)) ≤ 1 := by
    calc
      _ ≤ ∑ j,w j/(∑ i,w i) := Finset.sum_le_sum fun j _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (screen_row_null d γ r hp hz j)
          (div_nonneg (h0 j) hW.le)
      _ = 1 := by rw [←Finset.sum_div,div_self hW.ne']
  have F : 0 ≤ ∑ j,(w j/(∑ i,w i))*(∫ x, Real.exp (score (screenWeight d γ r z j)
      (r+d z j) x) ∂P.law j) := by
    exact Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (h0 j) hW.le)
      (integral_nonneg fun _ => (Real.exp_pos _).le)
  have C : mgf X μ 1 ≤ 1 := by
    change (∫ p : ScreenSpace ι, Real.exp (1*screenStat d γ r z p.1 p.2 T)
        ∂(Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P)) ≤ 1
    rw [screen_joint_mgf d γ r 1 z T w h0 hW P]
    simp only [one_mul]
    simpa using pow_le_pow_left₀ F E T
  have I : Integrable (fun p => Real.exp (1*X p)) μ := screenMgf_integrable d γ r z T 1 P
  have H := measure_ge_le_exp_mul_mgf (X:=X) L (by norm_num : (0:ℝ) ≤ 1) I
  have Q : μ.real {p | L ≤ X p} ≤ Real.exp (-L) := calc
    _ ≤ Real.exp (-1*L)*mgf X μ 1 := H
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left C (Real.exp_pos (-1*L)).le
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
    using ENNReal.ofReal_le_ofReal Q

theorem screening_positive_tail {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ r : ℝ} (hγ : γ ≤ 1/4) (hr : 0 ≤ r) (L : ℝ) (z : ι) (T : ℕ)
    (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j)
    (hZ : 1 ≤ ∑ j,w j*(screenWeight d γ r z j)^2)
    (P : Instance ι) (hp : IsPositive d γ P) :
    (screeningLaw w P) {p | screenStat d γ r z p.1 p.2 T < L} ≤
      ENNReal.ofReal (Real.exp (L/2-(T:ℝ)/(16*(∑ j,w j)))) := by
  let μ := screeningLaw w P
  let W := ∑ j,w j
  letI : IsProbabilityMeasure μ := screeningLaw_probability w h0 hW P
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
  let X (p : ScreenSpace ι) := screenStat d γ r z p.1 p.2 T
  let f (j : ι) := ∫ x, Real.exp ((-1/2)*score (screenWeight d γ r z j) (r+d z j) x) ∂P.law j
  have fB (j : ι) : f j ≤ 1-(screenWeight d γ r z j)^2/16 := by
    have H := screen_row_positive hd hγ hr hp z j
    have E (x : ℝ) : -score (screenWeight d γ r z j) (r+d z j) x/2 =
        (-1/2)*score (screenWeight d γ r z j) (r+d z j) x := by ring
    simp_rw [E] at H
    exact H
  have av := weighted_average_screen_row w (screenWeight d γ r z) f h0 hW fB hZ
  have av0 : 0 ≤ ∑ j,(w j/W)*f j := Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (h0 j) hW.le) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have MG : mgf X μ (-1/2) ≤ Real.exp (-(T:ℝ)/(16*W)) := by
    change (∫ p : ScreenSpace ι, Real.exp ((-1/2)*screenStat d γ r z p.1 p.2 T)
        ∂(Measure.infinitePi (fun _ : ℕ => drawLaw w)).prod (streamLaw P)) ≤ _
    rw [screen_joint_mgf d γ r (-1/2) z T w h0 hW P]
    calc
      _ ≤ (Real.exp (-(16*W)⁻¹))^T := pow_le_pow_left₀ av0 av T
      _ = _ := by rw [←Real.exp_nat_mul]; congr 1; simp [div_eq_mul_inv]
  have I : Integrable (fun p => Real.exp ((-1/2)*X p)) μ := screenMgf_integrable d γ r z T (-1/2) P
  have H := measure_le_le_exp_mul_mgf (X:=X) L (by norm_num : (-1/2:ℝ) ≤ 0) I
  have Q : μ.real {p | X p < L} ≤ Real.exp (L/2-(T:ℝ)/(16*W)) := calc
    _ ≤ μ.real {p | X p ≤ L} := by
      refine measureReal_mono ?_ (measure_ne_top μ _)
      intro p h
      change X p ≤ L
      exact le_of_lt (show X p < L from h)
    _ ≤ Real.exp (-(-1/2)*L)*mgf X μ (-1/2) := H
    _ ≤ Real.exp (-(-1/2)*L)*Real.exp (-(T:ℝ)/(16*W)) :=
      mul_le_mul_of_nonneg_left MG (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; ring_nf
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
    using ENNReal.ofReal_le_ofReal Q

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem sum_screenCount {ι : Type} [Fintype ι] [DecidableEq ι] (I : ℕ → ι) (T : ℕ) :
    (∑ j,screenCount T I j)=T := by
  induction T with
  | zero => simp [screenCount]
  | succ T ih => simp [screenCount_step,Finset.sum_add_distrib,ih]

theorem screenTester_cost_eq {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ) (K : Option ℕ)
    (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    (screenTester d γ r L Z T w K).cost I ω =
      let S := screenCandidates d γ r L Z T I ω
      open Classical in (T + if screenCap K S.card then S.card*screenSecond (γ-r) L S.card else 0) := by
  classical
  simp only [RoundTester.cost,screenTester_total,screenTester_counts_second,
    Finset.sum_add_distrib,sum_screenCount]
  let S := screenCandidates d γ r L Z T I ω
  by_cases H : screenCap K S.card <;> simp [H,S,nsmul_eq_mul]

theorem screen_card_le {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ r L : ℝ)
    (Z : Finset ι) (T : ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    (screenCandidates d γ r L Z T I ω).card ≤ Z.card := Finset.card_le_card (Finset.filter_subset _ _)

theorem screening_card_lintegral {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ)
    (μ : Measure (ScreenSpace ι)) :
    (∫⁻ p, ((screenCandidates d γ r L Z T p.1 p.2).card : ENNReal) ∂μ) =
      ∑ z ∈ Z, μ {p | screenStat d γ r z p.1 p.2 T < L} := by
  classical
  let A (z : ι) : Set (ScreenSpace ι) := {p | screenStat d γ r z p.1 p.2 T < L}
  have AM (z : ι) : MeasurableSet (A z) :=
    measurableSet_lt (measurable_screenStat d γ r z T) measurable_const
  have E (p : ScreenSpace ι) : ((screenCandidates d γ r L Z T p.1 p.2).card : ENNReal) =
      ∑ z ∈ Z, (A z).indicator (fun _ => (1:ENNReal)) p := by
    unfold screenCandidates
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases H : p ∈ A z
    · have R : screenStat d γ r z p.1 p.2 T < L := H
      simp [Set.indicator_of_mem H,R]
    · have R : ¬screenStat d γ r z p.1 p.2 T < L := H
      simp [Set.indicator_of_notMem H,R]
  simp_rw [E]
  rw [lintegral_finsetSum]
  · simp [AM,lintegral_indicator,A]
  · intro j _
    exact measurable_const.indicator (AM j)

theorem twoRound_eq_uncapped {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ δ : ℝ) (Z : Finset ι) (r : ℝ) (w : ι → ℝ) :
    let L := Real.log (2/δ)
    let T := ⌈(8*L+16*Real.log (regionRatio d γ Z r)+16*Real.log (1+Real.log (Z.card:ℝ)))*
      regionWorkload d γ Z r⌉₊
    twoRound d γ δ Z r w = screenTester d γ r L Z T w none := by
  classical
  dsimp only
  simp only [twoRound,screenTester,screenCap,screenCandidates,screenSecond,screenCount,true_and]
  congr <;> try rfl
  all_goals first | apply Subsingleton.elim | (funext; congr)

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

noncomputable def screeningOne {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ) : RoundTester ι 1 := by
  classical
  exact {
    Ξ := ℕ → ι
    μξ := Measure.infinitePi fun _ : ℕ => drawLaw w
    counts := fun _ I _ j => screenCount T I j
    accept := fun I ω => decide (screenCandidates d γ r L Z T I ω = ∅) }

theorem screeningOne_total {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (I : ℕ → ι) (ω : ι → ℕ → ℝ) (j : ι) :
    (screeningOne d γ r L Z T w).totalCount I ω j = screenCount T I j := by
  simp [RoundTester.totalCount,screeningOne]

theorem screeningOne_cost {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    (screeningOne d γ r L Z T w).cost I ω = T := by
  simp [RoundTester.cost,screeningOne_total,sum_screenCount]

theorem screeningOne_adapted {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) (w : ι → ℝ) :
    (screeningOne d γ r L Z T w).IsAdapted := by
  classical
  constructor
  · intro s I ω ω' H
    rfl
  · intro I ω ω' H
    change (ℕ → ι) at I
    have H0 : ∀ j n, n < screenCount T I j → ω j n = ω' j n := by
      simpa only [screeningOne_total] using H
    have E := screenCandidates_congr d γ r L Z T I ω ω' H0
    simp [screeningOne,E]

theorem screeningOne_valid {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ r L δ : ℝ} (hγ : γ ≤ 1/4) (hr : 0 ≤ r) (hδ : 0 < δ) (hE : Real.exp (-L)=δ)
    (Z : Finset ι) (hZ : IsRCover d Z r) (T : ℕ) (w : ι → ℝ)
    (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j)
    (hF : ∀ z ∈ Z, 1 ≤ ∑ j,w j*(screenWeight d γ r z j)^2)
    (hT : L/2-(T:ℝ)/(16*(∑ j,w j)) ≤ -L-Real.log (Z.card:ℝ)) :
    (screeningOne d γ r L Z T w).IsValid d γ δ := by
  classical
  let A := screeningOne d γ r L Z T w
  have P0 : IsProbabilityMeasure A.μξ := by
    letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => drawLaw w))
    infer_instance
  let acc : Set (ScreenSpace ι) := {p | screenCandidates d γ r L Z T p.1 p.2=∅}
  have accM : MeasurableSet acc := measurableSet_screenCandidates_fiber d γ r L Z T ∅
  have Eacc : {p : A.Ξ × (ι → ℕ → ℝ) | A.accept p.1 p.2=true} = acc := by
    change _ = acc
    ext p
    simp [A,screeningOne,acc]
  have CM : Measurable (fun p : A.Ξ × (ι → ℕ → ℝ) => (A.cost p.1 p.2:ENNReal)) := by
    change Measurable (fun p : ScreenSpace ι => (A.cost p.1 p.2:ENNReal))
    simp [A,screeningOne_cost,measurable_const]
  refine ⟨P0,screeningOne_adapted d γ r L Z T w,by rw [Eacc]; exact accM,CM,?_⟩
  intro P hp
  let μ := screeningLaw w P
  letI : IsProbabilityMeasure μ := screeningLaw_probability w h0 hW P
  rw [Eacc]
  change ((IsViolating P → μ acc ≤ ENNReal.ofReal δ) ∧ (IsPositive d γ P → ENNReal.ofReal (1-δ) ≤ μ acc))
  constructor
  · intro hv
    obtain ⟨z,hz,hN⟩ := cover_violator d hZ hp hv
    have sub : acc ⊆ {p | L ≤ screenStat d γ r z p.1 p.2 T} := by
      intro p h
      change L ≤ screenStat d γ r z p.1 p.2 T
      apply le_of_not_gt
      intro F
      have zc : z ∈ screenCandidates d γ r L Z T p.1 p.2 := by simp [screenCandidates,hz,F]
      change screenCandidates d γ r L Z T p.1 p.2=∅ at h
      simp [h] at zc
    exact (measure_mono sub).trans (by simpa only [hE] using screening_null_tail d γ r L z T w h0 hW P hp hN.le)
  · intro hv
    let D (z : ι) : Set (ScreenSpace ι) := {p | screenStat d γ r z p.1 p.2 T < L}
    have sub : accᶜ ⊆ ⋃ z ∈ Z,D z := by
      intro p h
      have S : (screenCandidates d γ r L Z T p.1 p.2).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr h
      obtain ⟨z,hz⟩ := S
      have F : z ∈ Z ∧ screenStat d γ r z p.1 p.2 T < L := by simpa [screenCandidates] using hz
      exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨F.1,F.2⟩⟩
    have zp : (0:ℝ) < Z.card := by exact_mod_cast Finset.card_pos.mpr hZ.1
    have E := screening_positive_tail hd hγ hr L
    have hR : μ accᶜ ≤ ENNReal.ofReal δ := calc
      _ ≤ μ (⋃ z ∈ Z,D z) := measure_mono sub
      _ ≤ ∑ z ∈ Z, μ (D z) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ Z, ENNReal.ofReal (δ/(Z.card:ℝ)) := Finset.sum_le_sum fun z hz => by
        refine (E z T w h0 hW (hF z hz) P hv).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hT |>.trans_eq ?_))
        rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg (Real.log _),Real.exp_log zp,hE,div_eq_mul_inv]
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul zp.le]
        congr 1
        field_simp [zp.ne']
    have RH := ENNReal.toReal_mono ENNReal.ofReal_ne_top hR
    rw [ENNReal.toReal_ofReal hδ.le] at RH
    change μ.real accᶜ ≤ δ at RH
    rw [measureReal_compl accM] at RH
    have rr : 1-δ ≤ μ.real acc := by
      have E : μ.real univ = 1 := by simp
      linarith
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
      using ENNReal.ofReal_le_ofReal rr

theorem Nonadaptive_screening_budget {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ r δ : ℝ} (hγ : γ ≤ 1/4) (hr : 0 ≤ r) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (Z : Finset ι) (hZ : IsRCover d Z r) (w : ι → ℝ)
    (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j)
    (hF : ∀ z ∈ Z, 1 ≤ ∑ j,w j*(screenWeight d γ r z j)^2) :
    Bna d γ δ ≤ ENNReal.ofReal ((24*Real.log (1/δ)+16*Real.log (Z.card:ℝ))*(∑ j,w j)+1) := by
  let L := Real.log (1/δ)
  let W := ∑ j,w j
  let C := (24*L+16*Real.log (Z.card:ℝ))*W
  let T := ⌈C⌉₊
  let A := screeningOne d γ r L Z T w
  have E : Real.exp (-L)=δ := by
    unfold L
    rw [Real.exp_neg,Real.exp_log (one_div_pos.mpr hδ.1)]
    simp [one_div]
  have TL : C ≤ (T:ℝ) := Nat.le_ceil _
  have H0 : 0 < W := hW
  have L0 : 0 ≤ L := Real.log_nonneg ((one_le_div hδ.1).2 hδ.2)
  have Z0 : 0 ≤ Real.log (Z.card:ℝ) := Real.log_nonneg (by exact_mod_cast Finset.card_pos.mpr hZ.1)
  have C0 : 0≤ C := by dsimp [C]; positivity
  have hT : L/2-(T:ℝ)/(16*W) ≤ -L-Real.log (Z.card:ℝ) := by
    have H : 3*L/2+Real.log (Z.card:ℝ) ≤ (T:ℝ)/(16*W) :=
      (le_div_iff₀ (by positivity)).2 (by dsimp [C] at TL; nlinarith only [TL])
    linarith
  have V : A.IsValid d γ δ := screeningOne_valid hd hγ hr hδ.1 E Z hZ T w h0 hW hF hT
  have U (I : A.Ξ) : A.naCost I ≤ T := by
    change (ℕ → ι) at I
    exact (screeningOne_cost d γ r L Z T w I (fun _ _ => 0)).le
  have J : Bna d γ δ ≤ (T:ENNReal) := by
    unfold Bna
    exact (iInf_le _ T).trans (iInf_le _ ⟨A,V,U⟩)
  refine J.trans ?_
  rw [←ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one C0).le

end MetricMinTest

end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem expected_nonadaptive_le_budget {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ δ : ℝ) :
    Cna d γ δ ≤ Bna d γ δ := by
  unfold Bna
  refine le_iInf fun N => le_iInf fun ⟨A,hA,hN⟩ => ?_
  letI : IsProbabilityMeasure A.μξ := hA.1
  have E : Cna d γ δ ≤ ∫⁻ ξ, (A.naCost ξ:ENNReal) ∂A.μξ :=
    (iInf_le _ A).trans (iInf_le _ hA)
  exact E.trans ((lintegral_mono (g:=fun _ => (N:ENNReal)) (fun ξ => by change (A.naCost ξ:ENNReal) ≤ (N:ENNReal); exact_mod_cast hN ξ)).trans_eq (by simp))

theorem critical_threshold_exponent {b m : ℕ} (hb : 2≤ b) {γ : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4)) :
    let T := ((b:ℝ)^m/γ^2)/256
    let u := 2*(1-γ^2)⁻¹*T/(b:ℝ)^m
    0≤ u ∧ u*γ^2≤ 1/120 := by
  intro T u
  have hp := hγ.1
  have hs : γ^2 ≤ 1/16 := by nlinarith [hγ.2,mul_nonneg hp.le (sub_nonneg.mpr hγ.2)]
  have H : 0 < 1-γ^2 := by linarith
  have hpB : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  refine ⟨by unfold u T; positivity,?_⟩
  have E : u*γ^2 = (128*(1-γ^2))⁻¹ := by
    unfold u T
    field_simp [hp.ne',H.ne',pow_ne_zero _ hpB.ne'] <;> ring
  rw [E,one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem critical_base_lower {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) {γ δ : ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hδ : δ ∈ Ioc (0:ℝ) (1/5)) :
    let d := geomMetric b m (1/2) γ
    let F := certWorkload d γ
    let H := infoWorkload d γ
    let L := Real.log (1/δ)
    (∀ A : RoundTester (Fin m → Fin b) 1, A.IsValid d γ δ →
      A.μξ {ξ | (A.naCost ξ:ℝ) ≤ F/256} ≤ ENNReal.ofReal (4.5*δ)) ∧
    ENNReal.ofReal (max (F/256) (H*L/8)) ≤ Bna d γ δ ∧
    (δ ≤ 1/10 → ENNReal.ofReal (max (F/512) (H*L/8)) ≤ Cna d γ δ) := by
  intro d F H L
  let g := geomProfile b (1/2) γ
  have E : F=(b:ℝ)^m/γ^2 := critical_base_cert hb hγ.1
  have hg : IsGapProfile m γ g := critical_base_profile hb hγ.1
  have gp := hγ.1
  have Bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have Fp : 0 < F := by rw [E]; positivity
  have Tpos : 0 < F/256 := by positivity
  have U := critical_threshold_exponent (m:=m) hb hγ
  have hψ : corrPsi b m g (2*(1-γ^2)⁻¹*(F/256)/(b:ℝ)^m) ≤ 2/9 := by
    rw [E]
    exact critical_corrPsi_le hb hγ.1 U.1 U.2
  obtain ⟨prob,strict,ex,infL⟩ := theorem45_exact b m hb hm γ δ hγ hδ g hg (F/256) Tpos hψ
  refine ⟨?_,?_,?_⟩
  · intro A hA
    have X := (prob A hA).1
    norm_num at X ⊢
    exact X
  · rw [ENNReal.ofReal_max]
    exact max_le strict.le (infL.trans (expected_nonadaptive_le_budget d γ δ))
  · intro hs
    rw [ENNReal.ofReal_max]
    refine max_le ?_ infL
    apply LE.le.trans (b := ENNReal.ofReal ((11/20:ℝ)*(F/256))) _ (ex hs)
    exact ENNReal.ofReal_le_ofReal (by linarith [Fp.le])

theorem critical_base_workload_positive {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} (hγ : 0 < γ) :
    0 < certWorkload (geomMetric b m (1/2) γ) γ ∧
    0 < infoWorkload (geomMetric b m (1/2) γ) γ := by
  have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have A : 0 ≤ 1-1/(b:ℝ) := sub_nonneg.mpr ((div_le_iff₀ bp).2 (by simpa only [one_mul] using (show (1:ℝ)≤ b by exact_mod_cast (show 1≤ b by omega))))
  rw [critical_base_cert hb hγ,critical_base_info hb hγ]
  exact ⟨by positivity,by positivity⟩

theorem critical_base_info_mass {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ} (hγ : 0 < γ) :
    infoWorkload (geomMetric b m (1/2) γ) γ *
      (1+(1-1/(b:ℝ))*(m:ℝ)) = certWorkload (geomMetric b m (1/2) γ) γ := by
  have bp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have A : 0 ≤ 1-1/(b:ℝ) := sub_nonneg.mpr ((div_le_iff₀ bp).2 (by simpa only [one_mul] using (show (1:ℝ)≤ b by exact_mod_cast (show 1≤ b by omega))))
  have S : 0 < 1+(1-1/(b:ℝ))*(m:ℝ) := by positivity
  rw [critical_base_info hb hγ,critical_base_cert hb hγ]
  rw [←div_div,div_mul_cancel₀ _ S.ne']

theorem critical_base_upper {b m : ℕ} (hb : 2 ≤ b) {γ δ : ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hδ : δ ∈ Ioc (0:ℝ) (1/5)) :
    Bna (geomMetric b m (1/2) γ) γ δ ≤
      ENNReal.ofReal (24*(b:ℝ)*Real.log b/((b:ℝ)-1)*certWorkload (geomMetric b m (1/2) γ) γ+
        24*infoWorkload (geomMetric b m (1/2) γ) γ*Real.log (1/δ)+1) := by
  classical
  let V := Fin m → Fin b
  let d := geomMetric b m (1/2) γ
  let F := certWorkload d γ
  let H := infoWorkload d γ
  let g := geomProfile b (1/2) γ
  let K := kappa b m g
  let L := Real.log (1/δ)
  let Z : Finset V := Finset.univ
  let w (_ : V) := K⁻¹
  have bp : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  letI : Nonempty V := ⟨fun _ => ⟨0,by omega⟩⟩
  have hg : IsGapProfile m γ g := critical_base_profile hb hγ.1
  have hD : IsPseudometric d := gapMetric_pseudo hg
  have ZC : IsRCover d Z 0 := ⟨Finset.univ_nonempty,fun i => ⟨i,Finset.mem_univ _,(hD.1 i).le⟩⟩
  have Kp : 0 < K := kappa_pos_exact (by omega) hγ.1 hg
  have ⟨Fp,Hp⟩ := critical_base_workload_positive (m:=m) hb hγ.1
  have w0 (j : V) : 0≤ w j := by unfold w; positivity
  have we : (∑ j,w j)=H := by
    change (∑ _j : V,K⁻¹) = infoWorkload (gapMetric b m g) γ
    rw [general_info_exact (by omega) hγ.1 hg]
    simp [V,K,nsmul_eq_mul,div_eq_mul_inv,Fintype.card_pi]
  have wP : 0 < ∑ j,w j := by rw [we]; exact Hp
  have wz (z : V) (_ : z∈Z) : 1 ≤ ∑ j,w j*(screenWeight d γ 0 z j)^2 := by
    unfold w screenWeight
    simp only [sub_zero,←Finset.mul_sum]
    rw [critical_base_row hb hγ.1 z]
    exact (inv_mul_cancel₀ Kp.ne').ge
  have main := Nonadaptive_screening_budget hD hγ.2 (r:=0) le_rfl
    (show δ ∈ Ioc (0:ℝ) 1 from ⟨hδ.1,by linarith [hδ.2]⟩) Z ZC w w0 wP wz
  rw [we] at main
  have NE : (Z.card:ℝ)=(b:ℝ)^m := by simp [Z,V,Fintype.card_pi]
  rw [NE,Real.log_pow] at main
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have Fb : 0 ≤ (1-1/(b:ℝ)) := sub_nonneg.mpr ((div_le_iff₀ (lt_trans zero_lt_one bp)).2 (by linarith))
  have Lb : 0 ≤ Real.log (b:ℝ) := Real.log_nonneg bp.le
  have Fto := critical_base_info_mass (m:=m) hb hγ.1
  change H*(1+(1-1/(b:ℝ))*(m:ℝ))=F at Fto
  have T : (m:ℝ)*H ≤ ((b:ℝ)/((b:ℝ)-1))*F := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (show 0 < (b:ℝ)-1 by linarith)).mpr
    change (m:ℝ)*H*((b:ℝ)-1) ≤ (b:ℝ)*F
    rw [←Fto]
    have X : (m:ℝ)*H*((b:ℝ)-1) = ((b:ℝ)*H)*((1-1/(b:ℝ))*(m:ℝ)) := by
      field_simp [show (b:ℝ)≠0 by linarith]
      <;> ring
    rw [X,←mul_assoc (b:ℝ) H]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have A := mul_le_mul_of_nonneg_left T (show 0≤ 16*Real.log (b:ℝ) by positivity)
  have B := mul_nonneg (show 0≤ (b:ℝ)/(b-1)*F by positivity) (show 0≤ 8*Real.log (b:ℝ) by positivity)
  change (24*L+16*((m:ℝ)*Real.log b))*H+1 ≤ 24*(b:ℝ)*Real.log b/((b:ℝ)-1)*F+24*H*L+1
  simp only [div_eq_mul_inv] at A B ⊢
  nlinarith only [A,B]

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem critical_base_cert_ge_two {b m : ℕ} (hb : 2 ≤ b) {γ : ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) : 2 ≤ certWorkload (geomMetric b m (1/2) γ) γ := by
  have B : (1:ℝ) ≤ b := by exact_mod_cast (show 1≤ b by omega)
  have BP : (1:ℝ) ≤ (b:ℝ)^m := one_le_pow₀ B
  have GS : γ^2 ≤ 1/16 := by
    nlinarith only [mul_nonneg hγ.1.le (sub_nonneg.mpr hγ.2),hγ.2]
  rw [critical_base_cert hb hγ.1]
  apply (le_div_iff₀ (sq_pos_of_pos hγ.1)).mpr
  linarith

theorem critical_four_constants {F Q : ℝ} (hF : 2 ≤ F) :
    24*(4:ℝ)*Real.log 4/(4-1)*F+Q+1 ≤ 45*F+Q := by
  have J : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  have K : 24*(4:ℝ)*Real.log 4/(4-1) ≤ 89/2 := by
    rw [J]
    linarith [Real.log_two_lt_d9]
  have S := mul_le_mul_of_nonneg_right K (show 0≤ F by linarith)
  linarith only [S,hF]

theorem critical_base_log_bracket {b m : ℕ} (hb : 2≤ b) (hm : 1≤ m)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ ∈ Ioc (0:ℝ) 1) :
    let d := geomMetric b m (1/2) γ
    let H := infoWorkload d γ
    let F := certWorkload d γ
    let L := Real.log (1/δ)
    let X := H*Real.log ((b:ℝ)^m/δ)
    X ≤ (2*Real.log (b:ℝ)+1)*(F+H*L) ∧
    F+H*L ≤ (2/Real.log (b:ℝ)+1)*X := by
  intro d H F L X
  let J := Real.log (b:ℝ)
  let a := 1-1/(b:ℝ)
  have B : (2:ℝ)≤ b := by exact_mod_cast hb
  have Bp : (0:ℝ) < b := by linarith
  have m1 : (1:ℝ)≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ)≤ m := by linarith
  have Jp : 0 < J := Real.log_pos (by linarith)
  have Fp : 0 < F := (critical_base_workload_positive (m:=m) hb hγ).1
  have Hp : 0 < H := (critical_base_workload_positive (m:=m) hb hγ).2
  have a1 : a≤ 1 := sub_le_self _ (by positivity)
  have ah : 1/2≤ a := by
    dsimp [a]
    have T : 1/(b:ℝ)≤ 1/2 := (div_le_iff₀ Bp).2 (by linarith)
    linarith
  have FE : H*(1+a*(m:ℝ))=F := critical_base_info_mass (m:=m) hb hγ
  have low : (m:ℝ)/2 ≤ 1+a*(m:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right ah m0]
  have high : 1+a*(m:ℝ) ≤ 2*(m:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right a1 m0,m1]
  have half : H*(m:ℝ) ≤ 2*F := by
    have := mul_le_mul_of_nonneg_left low Hp.le
    rw [FE] at this
    linarith
  have dbl : F ≤ 2*(H*(m:ℝ)) := by
    have T := mul_le_mul_of_nonneg_left high Hp.le
    rw [FE] at T
    linarith
  have L0 : 0≤ L := Real.log_nonneg ((one_le_div hδ.1).2 hδ.2)
  have E : X=H*((m:ℝ)*J+L) := by
    dsimp [X,J,L]
    rw [Real.log_div (pow_ne_zero _ Bp.ne') hδ.1.ne',Real.log_div one_ne_zero hδ.1.ne',
      Real.log_pow,Real.log_one]
    ring
  have T1 := mul_le_mul_of_nonneg_left half Jp.le
  have T2 : F ≤ (2/J)*(J*(H*(m:ℝ))) :=
    dbl.trans_eq (by field_simp [Jp.ne'])
  constructor
  · rw [E]
    nlinarith only [T1,mul_nonneg Jp.le (mul_nonneg Hp.le L0),Fp.le]
  · have R : 0 ≤ 2/J := by positivity
    rw [E]
    nlinarith only [T2,mul_nonneg R (mul_nonneg Hp.le L0),mul_nonneg Jp.le (mul_nonneg Hp.le m0)]

theorem critical_base_theta {b : ℕ} (hb : 2 ≤ b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 1≤ m → ∀ γ δ : ℝ,
      γ ∈ Ioc (0:ℝ) (1/4) → δ ∈ Ioc (0:ℝ) (1/10) →
      let d := geomMetric b m (1/2) γ
      let F := certWorkload d γ
      let H := infoWorkload d γ
      let L := Real.log (1/δ)
      ENNReal.ofReal (c*(F+H*L)) ≤ Cna d γ δ ∧
      Cna d γ δ ≤ Bna d γ δ ∧
      Bna d γ δ ≤ ENNReal.ofReal (C*(F+H*L)) ∧
      c*(H*Real.log ((b:ℝ)^m/δ)) ≤ F+H*L ∧
      F+H*L ≤ C*(H*Real.log ((b:ℝ)^m/δ)) := by
  let J := Real.log (b:ℝ)
  have b1 : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have Jp : 0 < J := Real.log_pos b1
  let M := 24*(b:ℝ)*J/((b:ℝ)-1)
  have M0 : 0≤ M := by dsimp [M]; positivity
  let c := min (1/1024) ((2*J+1)⁻¹)
  let C := M+26+2/J
  have cpos : 0 < c := lt_min (by norm_num) (by positivity)
  have Cpos : 0 < C := by dsimp [C]; positivity
  refine ⟨c,C,cpos,Cpos,?_⟩
  intro m hm γ δ hγ hd d F H L
  have ⟨Fp,Hp⟩ := critical_base_workload_positive (m:=m) hb hγ.1
  have hδ1 : δ ∈ Ioc (0:ℝ) 1 := ⟨hd.1,by linarith [hd.2]⟩
  have hδ2 : δ ∈ Ioc (0:ℝ) (1/5) := ⟨hd.1,by linarith [hd.2]⟩
  have L0 : 0≤ L := Real.log_nonneg ((one_le_div hd.1).2 hδ1.2)
  have HL0 : 0≤ H*L := mul_nonneg Hp.le L0
  let v := max (F/512) (H*L/8)
  have v0 : 0≤ v := (by positivity : 0 ≤ F/512).trans (le_max_left _ _)
  have vh : F+H*L ≤ 1024*v := by
    linarith only [(le_max_left (F/512) (H*L/8) : F/512≤ v),
      (le_max_right (F/512) (H*L/8) : H*L/8≤ v),v0]
  have clow : c*(F+H*L) ≤ v := calc
    _ ≤ (1/1024)*(F+H*L) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    _ ≤ _ := by linarith
  have down := (critical_base_lower hb hm hγ hδ2).2.2 hd.2
  have Bupper := critical_base_upper (m:=m) hb hγ hδ2
  have FB : 2≤ F := critical_base_cert_ge_two hb hγ
  have EC : M*F+24*H*L+1 ≤ C*(F+H*L) := by
    have W : 0≤ 2/J := by positivity
    dsimp only [C]
    nlinarith only [mul_nonneg M0 HL0,mul_nonneg W Fp.le,mul_nonneg W HL0,HL0,FB]
  let X := H*Real.log ((b:ℝ)^m/δ)
  have BC := critical_base_log_bracket hb hm hγ.1 hδ1
  have X0 : 0≤ X := by
    have E : (1:ℝ) ≤ (b:ℝ)^m/δ := (le_div_iff₀ hd.1).2 (by
      have U : (1:ℝ) ≤ (b:ℝ)^m := one_le_pow₀ b1.le
      linarith [hd.2])
    exact mul_nonneg Hp.le (Real.log_nonneg E)
  refine ⟨(ENNReal.ofReal_le_ofReal clow).trans down,expected_nonadaptive_le_budget d γ δ,
    Bupper.trans (ENNReal.ofReal_le_ofReal EC),?_,?_⟩
  · change c*X ≤ F+H*L
    calc
      _ ≤ ((2*J+1)⁻¹)*X := mul_le_mul_of_nonneg_right (min_le_right _ _) X0
      _ ≤ _ := by
        have K : 0 < 2*J+1 := by positivity
        rw [←one_div,div_mul_eq_mul_div]
        apply (div_le_iff₀ K).mpr
        linarith only [BC.1]
  · change F+H*L ≤ C*X
    refine BC.2.trans ?_
    apply mul_le_mul_of_nonneg_right _ X0
    dsimp only [C]
    linarith

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem critical_ball_cost {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (p : (Fin m → Fin 4) × (Fin m → Fin 4)) :
    ((γ-dm m γ p.1 p.2)^2)⁻¹ = ((ball (dm m γ) p.1 (dm m γ p.1 p.2)).card:ℝ)/γ^2 := by
  have B : ball (dm m γ) p.1 (dm m γ p.1 p.2) = levelBall p.1 (lev p.1 p.2) := by
    rw [dm_criticalDistance]
    ext y
    rw [mem_dm_level_ball hγ,mem_levelBall]
  rw [reciprocal_gap_sq hγ,B,card_levelBall _ (lev_le_depth p.1 p.2)]
  push_cast
  rfl

theorem critical_cert_optima {m : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    certWorkload (dm m γ) γ = (4:ℝ)^m/γ^2 ∧
    certWorkloadInt (dm m γ) γ = (4:ℝ)^m/γ^2 := by
  classical
  let V := Fin m → Fin 4
  let d := dm m γ
  let cost (p : V×V) := ((γ-d p.1 p.2)^2)⁻¹
  let ballP (p : V×V) := ball d p.1 (d p.1 p.2)
  let N := (Fintype.card V:ℝ)/γ^2
  have hC (p : V×V) : cost p = ((ballP p).card:ℝ)/γ^2 := critical_ball_cost hγ p
  have hOK (p : V×V) : d p.1 p.2 < γ := dm_below_margin hγ _ _
  have B (p : V×V) (i : V) : i ∈ ballP p ↔ d i p.1 ≤ d p.1 p.2 := by simp [ballP,ball]
  let X (p : V×V) : ℕ := if p.1=p.2 then 1 else 0
  have hf (i : V) : Finset.univ.filter (fun p : V×V => d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2) =
      Finset.univ.filter (fun p : V×V => i ∈ ballP p) := by
    ext p
    simp [B,hOK]
  have hfU : Finset.univ.filter (fun p : V×V => d p.1 p.2 < γ) = Finset.univ := by
    ext p
    simp [hOK]
  have hSingle (i : V) :
      ∑ p ∈ Finset.univ.filter (fun p : V×V => i ∈ ballP p), (X p:ℝ) = 1 := by
    have d0 (j : V) : d j j=0 := (dm_ultrametric hγ).1.1 j
    have S : (i,i) ∈ Finset.univ.filter (fun p : V×V => i ∈ ballP p) := by simp [B]
    calc
      _ = (X (i,i):ℝ) := by
        apply Finset.sum_eq_single_of_mem (i,i) S
        intro p hp hne
        by_cases H : p.1=p.2
        · have Q := (B p i).1 (Finset.mem_filter.1 hp).2
          rw [←H,d0] at Q
          have D : 0 ≤ d i p.1 := by
            change 0 ≤ dm m γ i p.1
            rw [dm_criticalDistance,←criticalDistance_zero γ]
            exact (criticalDistance_strictMono hγ).monotone (Nat.zero_le _)
          have E : i = p.1 := (dm_ultrametric hγ).2.1 i p.1 (le_antisymm Q D)
          exact (hne (Prod.ext E.symm (H.symm.trans E.symm))).elim
        · simp [X,H]
      _ = 1 := by simp [X]
  have hObjective : ∑ p : V×V, (X p:ℝ)*cost p = N := by
    have d0 (i : V) : d i i = 0 := (dm_ultrametric hγ).1.1 i
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _i : V, (γ^2)⁻¹ := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = (X (i,i):ℝ)*cost (i,i) := by
            apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
            intro j _ hj
            simp [X,Ne.symm hj]
          _ = _ := by simp [X,cost,d0]
      _ = N := by simp [N,nsmul_eq_mul,div_eq_mul_inv]
  have lower (y : V×V → ℝ)
      (hcov : ∀ i : V, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : V×V => i ∈ ballP p), y p) :
      N ≤ ∑ p, y p*cost p := by
    have H : (Fintype.card V:ℝ) ≤ ∑ p, y p * ((ballP p).card:ℝ) := by
      calc
        _ = ∑ _i : V, (1:ℝ) := by simp
        _ ≤ ∑ i : V, ∑ p ∈ Finset.univ.filter (fun p : V×V => i ∈ ballP p), y p :=
          Finset.sum_le_sum (fun i _ => hcov i)
        _ = _ := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p _
          rw [←Finset.sum_filter]
          have E : Finset.univ.filter (fun i : V => i ∈ ballP p) = ballP p := by ext i; simp
          rw [E,Finset.sum_const,nsmul_eq_mul,mul_comm]
    unfold N
    simp_rw [hC,←mul_div_assoc]
    rw [←Finset.sum_div]
    exact div_le_div_of_nonneg_right H (by positivity)
  have fUp : N ∈ {C : ℝ | ∃ y : V×V → ℝ, (∀ p, 0 ≤ y p) ∧
      (∑ p ∈ Finset.univ.filter (fun p : V×V => d p.1 p.2 < γ), y p * cost p) = C ∧
      ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : V×V => d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p} := by
    refine ⟨fun p => (X p:ℝ),fun _ => by positivity,?_,?_⟩
    · rwa [hfU]
    · intro i; rw [hf,hSingle]
  have iUp : N ∈ {C : ℝ | ∃ y : V×V → ℕ,
      (∑ p ∈ Finset.univ.filter (fun p : V×V => d p.1 p.2 < γ), (y p:ℝ) * cost p) = C ∧
      ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : V×V => d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), (y p:ℝ)} := by
    refine ⟨X,?_,?_⟩
    · rwa [hfU]
    · intro i; rw [hf,hSingle]
  have fLo (C : ℝ) (H : C ∈ {C : ℝ | ∃ y : V×V → ℝ, (∀ p, 0 ≤ y p) ∧
      (∑ p ∈ Finset.univ.filter (fun p : V×V => d p.1 p.2 < γ), y p * cost p) = C ∧
      ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : V×V => d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p}) : N ≤ C := by
    obtain ⟨y,_,he,hv⟩ := H
    rw [hfU] at he
    rw [←he]
    exact lower y (by intro i; simpa only [hf] using hv i)
  have iLo (C : ℝ) (H : C ∈ {C : ℝ | ∃ y : V×V → ℕ,
      (∑ p ∈ Finset.univ.filter (fun p : V×V => d p.1 p.2 < γ), (y p:ℝ) * cost p) = C ∧
      ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : V×V => d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), (y p:ℝ)}) : N ≤ C := by
    obtain ⟨y,he,hv⟩ := H
    rw [hfU] at he
    rw [←he]
    exact lower (fun p => (y p:ℝ)) (by intro i; simpa only [hf] using hv i)
  have Hf : certWorkload d γ = N := le_antisymm (csInf_le ⟨N,fLo⟩ fUp) (le_csInf ⟨N,fUp⟩ fLo)
  have Hi : certWorkloadInt d γ = N := le_antisymm (csInf_le ⟨N,iLo⟩ iUp) (le_csInf ⟨N,iUp⟩ iLo)
  have HN : N = (4:ℝ)^m/γ^2 := by simp [N,V,Fintype.card_pi]
  exact ⟨Hf.trans HN,Hi.trans HN⟩

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem screening_gap_scale {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ι → ℝ}
    (hd : IsPseudometric d) {γ r : ℝ} (hγ : γ ≤ 1/4) (hr : r ∈ Ico 0 γ)
    {Z : Finset ι} (hZ : IsRCover d Z r) {w : ι → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hwZ : ∀ z ∈ Z, 1 ≤ ∑ j,w j*(max (γ-r-d z j) 0)^2)
    (hwopt : ∑ j,w j = regionWorkload d γ Z r) :
    0 < γ-r ∧ (γ-r)^2 ≤ 1/16 ∧ 16 ≤ regionWorkload d γ Z r ∧
      1 ≤ regionRatio d γ Z r := by
  let η := γ-r
  let H := regionWorkload d γ Z r
  have E := workload_lower_upper d hd hr.2 hZ.1 hw0 hwZ hwopt
  have ep : 0 < η := sub_pos.mpr hr.2
  have es : η^2 ≤ 1/16 := by
    have H1 : η ≤ 1/4 := by dsimp [η]; linarith [hr.1]
    nlinarith only [mul_nonneg ep.le (sub_nonneg.mpr H1),H1]
  have H16 : 16 ≤ H := by
    refine le_trans ?_ E.1
    calc
      (16:ℝ) = (1/16)⁻¹ := by norm_num
      _ ≤ (η^2)⁻¹ := inv_anti₀ (by positivity) es
  refine ⟨ep,es,H16,?_⟩
  apply (le_div_iff₀ (show 0 < H by linarith)).mpr
  simpa [H,η,regionRatio] using E.2

theorem screening_log_scales {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) (1/4)) :
    1 ≤ Real.log (1/δ) ∧ 1 ≤ Real.log (2/δ) ∧
    Real.log (2/δ) ≤ (3/2)*Real.log (1/δ) ∧
    Real.exp (-Real.log (2/δ)) = δ/2 := by
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at H
    norm_num at H ⊢
    linarith
  have h4 : 2*Real.log 2 ≤ Real.log (1/δ) := by
    rw [←show Real.log (4:ℝ)=2*Real.log 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num]
    apply Real.log_le_log (by norm_num)
    exact (le_div_iff₀ hδ.1).2 (by linarith [hδ.2])
  have E : Real.log (2/δ) = Real.log 2+Real.log (1/δ) := by
    rw [show (2:ℝ)/δ=2*(1/δ) by ring,Real.log_mul (by norm_num) (one_div_ne_zero hδ.1.ne')]
  refine ⟨by linarith, by linarith, by linarith,?_⟩
  rw [Real.exp_neg,Real.exp_log (div_pos (by norm_num) hδ.1)]
  field_simp [hδ.1.ne']

theorem screenSecond_uniform {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    {M Q : ℕ} (hM : 0 < M) (hQ : M ≤ Q) :
    (screenSecond η L M:ℝ) ≤ 32*(η^2)⁻¹*(L+Real.log (Q:ℝ))+1 := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  have hl : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hc : 0 ≤ 32*(η^2)⁻¹*(L+Real.log (M:ℝ)) := by positivity
  have E := (Nat.ceil_lt_add_one hc).le
  have R : Real.log (M:ℝ) ≤ Real.log (Q:ℝ) := Real.log_le_log hp (by exact_mod_cast hQ)
  refine E.trans ?_
  gcongr

theorem second_scale_control {η H L s : ℝ} (hη : 0 < η) (hH : 0 ≤ H) (hL : 1 ≤ L)
    (hs : 0 ≤ s) :
    (32*(η^2)⁻¹*(L+s)+1)*(H*η^2/(1+s)) ≤ (32*L+η^2)*H := by
  have D : 0 < 1+s := by positivity
  have p : η^2 ≠ 0 := by positivity
  rw [←mul_div_assoc]
  apply (div_le_iff₀ D).mpr
  have E : (32*(η^2)⁻¹*(L+s)+1)*(H*η^2) = (32*(L+s)+η^2)*H := by
    field_simp [p]
    <;> ring
  rw [E, mul_right_comm (32*L+η^2) H (1+s)]
  apply mul_le_mul_of_nonneg_right _ hH
  nlinarith only [mul_nonneg hs (sub_nonneg.mpr hL),mul_nonneg hs (sq_nonneg η)]

theorem second_cost_rounding {H η : ℝ} (hH : 16 ≤ H) (hη : η^2 ≤ 1/16) :
    1 + H*η^2 ≤ H := by
  have E := mul_le_mul_of_nonneg_left hη (show 0≤ H by linarith)
  linarith

theorem screening_launch_tail {L ρ lam x H : ℝ} (hH : 0 < H) :
    let T := ⌈(8*L+16*ρ+16*lam+16*x)*H⌉₊
    L/2-(T:ℝ)/(16*H) ≤ -(ρ+lam+x) := by
  intro T
  have E : (8*L+16*ρ+16*lam+16*x)*H ≤ (T:ℝ) := Nat.le_ceil _
  have J : L/2+(ρ+lam+x) ≤ (T:ℝ)/(16*H) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [E])
  linarith

theorem screening_launch_cost {η L ρ lam x H s : ℝ}
    (hη : 0 < η) (he : η^2≤ 1/16) (hH : 16≤ H) (hL : 1≤ L)
    (hρ : 0≤ ρ) (hlam : 0≤ lam) (hx : 0≤ x) (hs : 0≤ s) :
    let T := ⌈(8*L+16*ρ+16*lam+16*x)*H⌉₊
    let B := 32*(η^2)⁻¹*(L+s)+1
    let q := H*η^2/(1+s)
    (T:ℝ)+B*q ≤ (40*L+16*ρ+16*lam+16*x+1)*H := by
  intro T B q
  have H0 : 0≤ H := by linarith
  have L0 : 0≤ L := by linarith
  have U : (T:ℝ) ≤ (8*L+16*ρ+16*lam+16*x)*H+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have V : B*q ≤ (32*L+η^2)*H := second_scale_control hη H0 hL hs
  have J := second_cost_rounding hH he
  nlinarith only [U,V,J]

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem one_stream_score_sum {ι : Type} (j : ι) (η r : ℝ) (start n : ℕ) (ω : ι → ℕ → ℝ) :
    oneStreamStat η r (fun t => ω j (start+t)) n =
      ∑ t : Fin n, score η r (ω j (start+t)) := by
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => score η r (ω j (start+t))) n]
  unfold oneStreamStat score
  conv_rhs => rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  simp [nsmul_eq_mul]
  ring

theorem one_stream_stack_measurable {ι : Type} (j : ι) (η r : ℝ) (start n : ℕ) :
    Measurable (fun ω : ι → ℕ → ℝ => oneStreamStat η r (fun t => ω j (start+t)) n) := by
  simp_rw [one_stream_score_sum]
  apply Finset.measurable_fun_sum
  intro t _
  have M := stream_slot_measurable (j,start+(t:ℕ))
  unfold score
  fun_prop

theorem one_stream_mgf_integrable {ι : Type} (P : Instance ι) (j : ι) (η r v : ℝ) (start n : ℕ) :
    Integrable (fun ω : ι → ℕ → ℝ => Real.exp (v*oneStreamStat η r (fun t => ω j (start+t)) n))
      (streamLaw P) := by
  let C := |v| * (|η| * (1+|r|)+η^2/2)
  have H : ∀ᵐ ω : ι → ℕ → ℝ ∂streamLaw P, ∀ t : Fin n, ω j (start+t) ∈ Icc (-1:ℝ) 1 :=
    ae_all_iff.2 fun t => stream_slot_ae_unit P (j,start+t)
  apply Integrable.of_mem_Icc (0:ℝ) (Real.exp (n*C))
    (Real.measurable_exp.comp ((one_stream_stack_measurable j η r start n).const_mul v)).aemeasurable
  filter_upwards [H] with ω ho
  refine ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr ?_⟩
  change v*oneStreamStat η r (fun t => ω j (start+t)) n ≤ (n:ℝ)*C
  rw [one_stream_score_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ t : Fin n,C := Finset.sum_le_sum fun t _ => score_bound_on_unit _ _ _ _ (ho t)
    _ = _ := by simp [nsmul_eq_mul]

theorem one_stream_mgf {ι : Type} (P : Instance ι) (j : ι) (η r v : ℝ) (start n : ℕ) :
    (∫ ω : ι → ℕ → ℝ, Real.exp (v*oneStreamStat η r (fun t => ω j (start+t)) n)
      ∂streamLaw P) = (∫ x, Real.exp (v*score η r x) ∂P.law j)^n := by
  simp_rw [one_stream_score_sum,Finset.mul_sum,Real.exp_sum]
  let slot (t : Fin n) : ι × ℕ := (j,start+t)
  have inj : Function.Injective slot := by
    intro a b h
    apply Fin.ext
    have H := congrArg Prod.snd h
    change start+a.val = start+b.val at H
    omega
  have E := stream_slots_integral_prod P slot inj (fun _ x => Real.exp (v*score η r x))
    (fun _ => by unfold score; fun_prop)
  change (∫ ω, ∏ t : Fin n, Real.exp (v*score η r (ω (slot t).1 (slot t).2)) ∂streamLaw P) = _
  rw [E]
  simp [slot]

theorem one_stream_null_tail {ι : Type} (P : Instance ι) (j : ι) {η r : ℝ} (L : ℝ)
    (hη : 0 ≤ η) (hm : P.mean j ≤ r) (start n : ℕ) :
    streamLaw P {ω | L ≤ oneStreamStat η r (fun t => ω j (start+t)) n} ≤
      ENNReal.ofReal (Real.exp (-L)) := by
  let X (ω : ι → ℕ → ℝ) := oneStreamStat η r (fun t => ω j (start+t)) n
  have H := measure_ge_le_exp_mul_mgf (X:=X) L (by norm_num : (0:ℝ) ≤ 1)
    (one_stream_mgf_integrable P j η r 1 start n)
  have C : mgf X (streamLaw P) 1 ≤ 1 := by
    unfold mgf X
    rw [one_stream_mgf]
    simp only [one_mul]
    simpa using pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) (score_law_null P j hη hm) n
  have Q : (streamLaw P).real {ω | L ≤ X ω} ≤ Real.exp (-L) := calc
    _ ≤ Real.exp (-1*L)*mgf X (streamLaw P) 1 := H
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left C (Real.exp_pos (-1*L)).le
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top (streamLaw P) _)]
    using ENNReal.ofReal_le_ofReal Q

theorem one_stream_positive_tail {ι : Type} (P : Instance ι) (j : ι) {η r : ℝ} (L : ℝ)
    (hη : 0 ≤ η) (hm : r+η ≤ P.mean j) (start n : ℕ) :
    streamLaw P {ω | oneStreamStat η r (fun t => ω j (start+t)) n < L} ≤
      ENNReal.ofReal (Real.exp (L/2-(n:ℝ)*η^2/8)) := by
  let X (ω : ι → ℕ → ℝ) := oneStreamStat η r (fun t => ω j (start+t)) n
  have H := measure_le_le_exp_mul_mgf (X:=X) L (by norm_num : (-1/2:ℝ) ≤ 0)
    (one_stream_mgf_integrable P j η r (-1/2) start n)
  have C : mgf X (streamLaw P) (-1/2) ≤ Real.exp (-(n:ℝ)*η^2/8) := by
    unfold mgf X
    rw [one_stream_mgf]
    have E (x : ℝ) : -score η r x/2 = (-1/2)*score η r x := by ring
    have R := score_law_positive P j hη hm
    simp_rw [E] at R
    apply (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) R n).trans_eq
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  have Q : (streamLaw P).real {ω | X ω < L} ≤ Real.exp (L/2-(n:ℝ)*η^2/8) := calc
    _ ≤ (streamLaw P).real {ω | X ω ≤ L} := by
      refine measureReal_mono ?_ (measure_ne_top (streamLaw P) _)
      intro p h
      change X p ≤ L
      exact le_of_lt (show X p < L from h)
    _ ≤ Real.exp (-(-1/2)*L)*mgf X (streamLaw P) (-1/2) := H
    _ ≤ Real.exp (-(-1/2)*L)*Real.exp (-(n:ℝ)*η^2/8) :=
      mul_le_mul_of_nonneg_left C (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; ring_nf
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top (streamLaw P) _)]
    using ENNReal.ofReal_le_ofReal Q

theorem screenSecond_positive_budget {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    {M : ℕ} (hM : 0 < M) :
    L/2-(screenSecond η L M:ℝ)*η^2/8 ≤ -L-Real.log (M:ℝ) := by
  have p : 0 < η^2 := by positivity
  have E : 32*(η^2)⁻¹*(L+Real.log (M:ℝ)) ≤ (screenSecond η L M:ℝ) := Nat.le_ceil _
  have F := mul_le_mul_of_nonneg_right E p.le
  have J : 32*(η^2)⁻¹*(L+Real.log (M:ℝ))*η^2 = 32*(L+Real.log (M:ℝ)) := by
    field_simp [p.ne']
  rw [J] at F
  have K : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  linarith

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem screening_fresh_independence {ι : Type} [DecidableEq ι] (P : Instance ι)
    (I : ℕ → ι) (T : ℕ) (z : ι) (n : ℕ) :
    IndepFun (fun ω : ι → ℕ → ℝ => fun s : Fin T => screenObs I ω s)
      (fun ω : ι → ℕ → ℝ => fun t : Fin n => ω z (screenCount T I z+t)) (streamLaw P) := by
  classical
  let f (s : Fin T) := roundOneSlot I s
  let g (t : Fin n) : ι × ℕ := (z,screenCount T I z+t)
  let A := Finset.univ.image f
  let B := Finset.univ.image g
  have H : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro u hu hb
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨t,_,Q⟩ := Finset.mem_image.mp hb
    exact roundOneSlot_separated I s.isLt (show screenCount T I z ≤ screenCount T I z+t by omega)
      Q.symm
  have F := (stream_slot_indep P).indepFun_finset A B H stream_slot_measurable
  let a (x : A → ℝ) (s : Fin T) := x ⟨f s, Finset.mem_image_of_mem f (Finset.mem_univ s)⟩
  let b (x : B → ℝ) (t : Fin n) := x ⟨g t, Finset.mem_image_of_mem g (Finset.mem_univ t)⟩
  have ma : Measurable a := measurable_pi_lambda _ fun s => measurable_pi_apply _
  have mb : Measurable b := measurable_pi_lambda _ fun t => measurable_pi_apply _
  exact F.comp ma mb

noncomputable def screeningVectorStat {ι : Type} (d : ι → ι → ℝ) (γ r : ℝ)
    (z : ι) (I : ℕ → ι) {T : ℕ} (x : Fin T → ℝ) : ℝ :=
  ∑ s : Fin T, score (screenWeight d γ r z (I s)) (r+d z (I s)) (x s)

theorem screeningVectorStat_eq {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ r : ℝ)
    (z : ι) (I : ℕ → ι) (T : ℕ) (ω : ι → ℕ → ℝ) :
    screeningVectorStat d γ r z I (fun s : Fin T => screenObs I ω s) = screenStat d γ r z I ω T := by
  unfold screeningVectorStat screenStat
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => score (screenWeight d γ r z (I t)) (r+d z (I t)) (screenObs I ω t)) T]
  apply Finset.sum_congr rfl
  intro s _
  simp [score,screenWeight,sub_sub]

theorem screeningVectorStat_measurable {ι : Type} (d : ι → ι → ℝ) (γ r : ℝ)
    (z : ι) (I : ℕ → ι) (T : ℕ) :
    Measurable (screeningVectorStat d γ r z I (T:=T)) := by
  unfold screeningVectorStat
  apply Finset.measurable_fun_sum
  intro s _
  have h : Measurable (fun x : Fin T → ℝ => x s) := measurable_pi_apply s
  unfold score
  fun_prop

theorem measurableSet_filter_eq {ι α : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    (Z S : Finset ι) (q : ι → α → Prop) [∀ x : α, DecidablePred (fun j => q j x)]
    (hm : ∀ j, MeasurableSet {x | q j x}) :
    MeasurableSet {x | Z.filter (fun j => q j x) = S} := by
  classical
  let V (j : ι) : Set α := if j ∈ Z then {x | q j x} else ∅
  have VM (j : ι) : MeasurableSet (V j) := by
    unfold V
    split
    · exact hm j
    · exact MeasurableSet.empty
  let F (j : ι) : Set α := if j ∈ S then V j else (V j)ᶜ
  have E : {x | Z.filter (fun j => q j x)=S} = ⋂ j, F j := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Finset.ext_iff,Finset.mem_filter]
    refine forall_congr' fun j => ?_
    by_cases H : j ∈ S <;> by_cases J : j ∈ Z <;> simp [F,V,H,J]
  rw [E]
  exact MeasurableSet.iInter fun j => by
    unfold F
    split
    · exact VM j
    · exact (VM j).compl

theorem candidates_second_factor {ι : Type} [Fintype ι] [DecidableEq ι] (P : Instance ι)
    (d : ι → ι → ℝ) (γ r L : ℝ) (Z S : Finset ι) (T : ℕ) (I : ℕ → ι)
    (z : ι) (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    streamLaw P ({ω | screenCandidates d γ r L Z T I ω=S} ∩
      {ω | oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) n ∈ A}) =
      streamLaw P {ω | screenCandidates d γ r L Z T I ω=S} *
      streamLaw P {ω | oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) n ∈ A} := by
  classical
  let f (ω : ι → ℕ → ℝ) (s : Fin T) := screenObs I ω s
  let g (ω : ι → ℕ → ℝ) (t : Fin n) := ω z (screenCount T I z+t)
  let V : Set (Fin T → ℝ) :=
    {x | Z.filter (fun j => screeningVectorStat d γ r j I x < L)=S}
  let y (x : Fin n → ℝ) := ∑ t : Fin n, score (γ-r) r (x t)
  have my : Measurable y := by
    apply Finset.measurable_fun_sum
    intro t _
    have E : Measurable (fun x : Fin n → ℝ => x t) := measurable_pi_apply t
    unfold score
    fun_prop
  have hV : MeasurableSet V := measurableSet_filter_eq Z S _ (fun j =>
    measurableSet_lt (screeningVectorStat_measurable d γ r j I T) measurable_const)
  have F : {ω | screenCandidates d γ r L Z T I ω=S} = f ⁻¹' V := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,V,f,screenCandidates,screeningVectorStat_eq]
  have G : {ω | oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) n ∈ A} =
      g ⁻¹' (y ⁻¹' A) := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,g,y,one_stream_score_sum]
  rw [F,G]
  exact (screening_fresh_independence P I T z n).measure_inter_preimage_eq_mul V (y ⁻¹' A) hV (my hA)

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem measure_le_partition {α κ : Type} [MeasurableSpace α] [Countable κ]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → κ) (hm : ∀ k, MeasurableSet {x | f x=k})
    (E : Set α) (b : ENNReal)
    (h : ∀ k, μ (E ∩ {x | f x=k}) ≤ μ {x | f x=k} * b) : μ E ≤ b := by
  let V (k : κ) : Set α := {x | f x=k}
  have U : (⋃ k, V k) = univ := by ext x; simp [V]
  have P : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j he
    exact Set.disjoint_left.mpr fun x (hi : f x=i) (hj : f x=j) => he (hi.symm.trans hj)
  have EU : E = ⋃ k, E ∩ V k := by ext x; simp [V]
  calc
    μ E = μ (⋃ k, E ∩ V k) := congrArg (fun s => μ s) EU
    _ ≤ ∑' k, μ (E ∩ V k) := measure_iUnion_le _
    _ ≤ ∑' k, μ (V k)*b := ENNReal.tsum_le_tsum h
    _ = _ := by
      rw [ENNReal.tsum_mul_right,← measure_iUnion P hm,U,measure_univ,one_mul]

theorem cases_with_candidate_fiber {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ)
    (A : Finset ι → Set (ScreenSpace ι)) (ha : ∀ S, MeasurableSet (A S)) :
    MeasurableSet {p : ScreenSpace ι | p ∈ A (screenCandidates d γ r L Z T p.1 p.2)} := by
  have E : {p : ScreenSpace ι | p ∈ A (screenCandidates d γ r L Z T p.1 p.2)} =
      ⋃ S : Finset ι, {p : ScreenSpace ι | screenCandidates d γ r L Z T p.1 p.2=S} ∩ A S := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,eq,h⟩ => eq.symm ▸ h⟩
  rw [E]
  exact MeasurableSet.iUnion fun S =>
    (measurableSet_screenCandidates_fiber d γ r L Z T S).inter (ha S)

theorem section_bound_to_prod {ι : Type} [Fintype ι] [MeasurableSpace ι]
    (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) (P : Instance ι)
    {E : Set (ScreenSpace ι)} (hE : MeasurableSet E) (b : ENNReal)
    (h : ∀ I : ℕ → ι, streamLaw P {ω | (I,ω) ∈ E} ≤ b) :
    screeningLaw w P E ≤ b := by
  letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
  unfold screeningLaw
  rw [Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ _ : ℕ → ι,b ∂Measure.infinitePi (fun _ : ℕ => drawLaw w) := lintegral_mono h
    _ = _ := by simp

theorem second_selected_positive {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) {γ r L : ℝ}
    (hη : r < γ) (hL : 0 ≤ L) (Z : Finset ι) (T : ℕ) (w : ι → ℝ)
    (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) (P : Instance ι) (hp : IsPositive d γ P) :
    screeningLaw w P {p | let S := screenCandidates d γ r L Z T p.1 p.2
      ∃ z ∈ S, oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t))
        (screenSecond (γ-r) L S.card) < L} ≤ ENNReal.ofReal (Real.exp (-L)) := by
  classical
  let A (S : Finset ι) : Set (ScreenSpace ι) := {p | ∃ z ∈ S,
    oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond (γ-r) L S.card) < L}
  have AM (S : Finset ι) : MeasurableSet (A S) := by
    have E : A S = ⋃ z : ι, ⋃ _hz : z ∈ S,
        {p : ScreenSpace ι | oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t))
          (screenSecond (γ-r) L S.card) < L} := by ext p; simp [A]
    rw [E]
    exact MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ : z ∈ S =>
      measurableSet_lt (measurable_second_stat _ _ z T _) measurable_const
  apply section_bound_to_prod w h0 hW P (cases_with_candidate_fiber d γ r L Z T A AM)
  intro I
  let f := screenCandidates d γ r L Z T I
  let E : Set (ι → ℕ → ℝ) := {ω | (I,ω) ∈ A (f ω)}
  change streamLaw P E ≤ _
  have fib (S : Finset ι) : MeasurableSet {ω | f ω=S} :=
    (measurable_const.prodMk measurable_id) (measurableSet_screenCandidates_fiber d γ r L Z T S)
  apply measure_le_partition (streamLaw P) f fib
  intro S
  let n := screenSecond (γ-r) L S.card
  let B (z : ι) : Set (ι → ℕ → ℝ) :=
    {ω | oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) n < L}
  let C : Set (ι → ℕ → ℝ) := {ω | f ω=S}
  have sub : E ∩ C ⊆ ⋃ z ∈ S, C ∩ B z := by
    intro ω h
    have he : f ω=S := h.2
    have ht : ∃ z ∈ f ω, oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t))
          (screenSecond (γ-r) L (f ω).card) < L := h.1
    rw [he] at ht
    obtain ⟨z,hz,hb⟩ := ht
    exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hz,h.2,hb⟩⟩
  refine (measure_mono sub).trans ?_
  by_cases hS : S.Nonempty
  · have Hpos : 0 < S.card := Finset.card_pos.mpr hS
    have HposR : 0 < (S.card:ℝ) := by exact_mod_cast Hpos
    have tail (z : ι) : streamLaw P (B z) ≤ ENNReal.ofReal (Real.exp (-L)/(S.card:ℝ)) := by
      apply (one_stream_positive_tail P z L (sub_nonneg.mpr hη.le) (by linarith [hp.2 z])
        (screenCount T I z) n).trans
      apply ENNReal.ofReal_le_ofReal
      apply (Real.exp_le_exp.mpr (screenSecond_positive_budget (sub_pos.mpr hη) hL Hpos)).trans_eq
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg (Real.log (S.card:ℝ)),Real.exp_log HposR,div_eq_mul_inv]
    calc
      _ ≤ ∑ z ∈ S, streamLaw P (C ∩ B z) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ S, streamLaw P C * ENNReal.ofReal (Real.exp (-L)/(S.card:ℝ)) :=
        Finset.sum_le_sum fun z _ => by
          have F := candidates_second_factor P d γ r L Z S T I z n (Iio L) measurableSet_Iio
          change streamLaw P (C ∩ B z) = streamLaw P C * streamLaw P (B z) at F
          rw [F]
          exact mul_le_mul_right (tail z) _
      _ = streamLaw P C * ENNReal.ofReal (Real.exp (-L)) := by
        rw [Finset.sum_const,nsmul_eq_mul,←mul_left_comm,←ENNReal.ofReal_natCast,
          ←ENNReal.ofReal_mul HposR.le]
        congr 2
        field_simp [HposR.ne']
  · have E : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [E]

theorem second_selected_null {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) {γ r L : ℝ} (hη : r ≤ γ)
    (Z : Finset ι) (T : ℕ) (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j)
    (P : Instance ι) (z : ι) (hz : P.mean z ≤ r) :
    screeningLaw w P {p | let S := screenCandidates d γ r L Z T p.1 p.2
      z ∈ S ∧ L ≤ oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t))
          (screenSecond (γ-r) L S.card)} ≤ ENNReal.ofReal (Real.exp (-L)) := by
  classical
  let A (S : Finset ι) : Set (ScreenSpace ι) := {p | z ∈ S ∧ L ≤
    oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond (γ-r) L S.card)}
  have AM (S : Finset ι) : MeasurableSet (A S) := by
    by_cases H : z ∈ S
    · simpa [A,H] using measurableSet_le measurable_const
        (measurable_second_stat (γ-r) r z T (screenSecond (γ-r) L S.card))
    · simp [A,H]
  apply section_bound_to_prod w h0 hW P (cases_with_candidate_fiber d γ r L Z T A AM)
  intro I
  let f := screenCandidates d γ r L Z T I
  let E : Set (ι → ℕ → ℝ) := {ω | (I,ω) ∈ A (f ω)}
  change streamLaw P E ≤ _
  have fib (S : Finset ι) : MeasurableSet {ω | f ω=S} :=
    (measurable_const.prodMk measurable_id) (measurableSet_screenCandidates_fiber d γ r L Z T S)
  apply measure_le_partition (streamLaw P) f fib
  intro S
  let n := screenSecond (γ-r) L S.card
  let B : Set (ι → ℕ → ℝ) :=
    {ω | oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t)) n ∈ Ici L}
  let C : Set (ι → ℕ → ℝ) := {ω | f ω=S}
  have sub : E ∩ C ⊆ C ∩ B := by
    intro ω h
    have he : f ω=S := h.2
    have ht : z ∈ f ω ∧ L ≤ oneStreamStat (γ-r) r (fun t => ω z (screenCount T I z+t))
          (screenSecond (γ-r) L (f ω).card) := h.1
    rw [he] at ht
    exact ⟨h.2,ht.2⟩
  refine (measure_mono sub).trans ?_
  change streamLaw P ({ω | screenCandidates d γ r L Z T I ω=S} ∩ B) ≤ _
  rw [candidates_second_factor P d γ r L Z S T I z n (Ici L) measurableSet_Ici]
  exact mul_le_mul_right (one_stream_null_tail P z L (sub_nonneg.mpr hη) hz (screenCount T I z) n) _

end MetricMinTest
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem screenTester_valid_of_cap {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) {γ r L δ : ℝ} (hη : r < γ)
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hE : Real.exp (-L)=δ/2) (Z : Finset ι)
    (hZ : IsRCover d Z r) (T : ℕ) (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j)
    (K : Option ℕ)
    (hcap : ∀ P : Instance ι, IsPositive d γ P →
      screeningLaw w P {p | ¬screenCap K (screenCandidates d γ r L Z T p.1 p.2).card} ≤ ENNReal.ofReal (δ/2)) :
    (screenTester d γ r L Z T w K).IsValid d γ δ := by
  classical
  let A := screenTester d γ r L Z T w K
  have P0 : IsProbabilityMeasure A.μξ := by
    letI : IsProbabilityMeasure (drawLaw w) := drawLaw_probability w h0 hW
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => drawLaw w))
    infer_instance
  let acc : Set (ScreenSpace ι) := {p | A.accept p.1 p.2 = true}
  have accM : MeasurableSet acc := measurableSet_screenTester_accept d γ r L Z T w K
  refine ⟨P0,screenTester_adapted d γ r L Z T w K,accM,
    measurable_screenTester_cost d γ r L Z T w K,?_⟩
  intro P hp
  let μ := screeningLaw w P
  letI : IsProbabilityMeasure μ := screeningLaw_probability w h0 hW P
  have Hsum : ENNReal.ofReal (δ/2)+ENNReal.ofReal (δ/2)=ENNReal.ofReal δ := by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  constructor
  · intro hn
    obtain ⟨z,hz,hN⟩ := cover_violator d hZ hp hn
    let B : Set (ScreenSpace ι) := {p | L ≤ screenStat d γ r z p.1 p.2 T}
    let C : Set (ScreenSpace ι) := {p | let S := screenCandidates d γ r L Z T p.1 p.2
      z ∈ S ∧ L ≤ oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t))
          (screenSecond (γ-r) L S.card)}
    have hb : μ B ≤ ENNReal.ofReal (δ/2) := by
      simpa only [hE] using screening_null_tail d γ r L z T w h0 hW P hp hN.le
    have hc : μ C ≤ ENNReal.ofReal (δ/2) := by
      simpa only [hE] using second_selected_null d (L:=L) hη.le Z T w h0 hW P z hN.le
    have sub : acc ⊆ B ∪ C := by
      intro p h
      let S := screenCandidates d γ r L Z T p.1 p.2
      have hh : screenCap K S.card ∧ ∀ x ∈ S, L ≤ oneStreamStat (γ-r) r
          (fun t => p.2 x (screenCount T p.1 x+t)) (screenSecond (γ-r) L S.card) := by
        simpa only [acc,A,Set.mem_ofPred_eq,screenTester,decide_eq_true_eq] using h
      by_cases H : z ∈ S
      · exact Or.inr ⟨H,hh.2 z H⟩
      · exact Or.inl (le_of_not_gt (fun hl => H (by simpa [S,screenCandidates,hz] using hl)))
    change μ acc ≤ _
    exact (measure_mono sub).trans ((measure_union_le B C).trans ((add_le_add hb hc).trans_eq Hsum))
  · intro ht
    let B : Set (ScreenSpace ι) := {p | ¬screenCap K (screenCandidates d γ r L Z T p.1 p.2).card}
    let C : Set (ScreenSpace ι) := {p | let S := screenCandidates d γ r L Z T p.1 p.2
      ∃ z ∈ S, oneStreamStat (γ-r) r (fun t => p.2 z (screenCount T p.1 z+t))
        (screenSecond (γ-r) L S.card) < L}
    have hb : μ B ≤ ENNReal.ofReal (δ/2) := hcap P ht
    have hc : μ C ≤ ENNReal.ofReal (δ/2) := by
      simpa only [hE] using second_selected_positive d hη hL Z T w h0 hW P ht
    have sub : accᶜ ⊆ B ∪ C := by
      intro p h
      by_contra H
      have hB : p ∉ B := fun hB => H (Or.inl hB)
      have hC : p ∉ C := fun hC => H (Or.inr hC)
      let S := screenCandidates d γ r L Z T p.1 p.2
      have hc0 : screenCap K S.card := not_not.mp hB
      have Hforall (z : ι) (hz : z ∈ S) : L ≤ oneStreamStat (γ-r) r
          (fun t => p.2 z (screenCount T p.1 z+t)) (screenSecond (γ-r) L S.card) :=
        le_of_not_gt fun Hlt => hC ⟨z,hz,Hlt⟩
      apply h
      show A.accept p.1 p.2 = true
      simpa only [A,screenTester,decide_eq_true_eq] using And.intro hc0 Hforall
    have R : μ accᶜ ≤ ENNReal.ofReal δ :=
      (measure_mono sub).trans ((measure_union_le B C).trans ((add_le_add hb hc).trans_eq Hsum))
    have Rr := ENNReal.toReal_mono ENNReal.ofReal_ne_top R
    rw [ENNReal.toReal_ofReal hδ] at Rr
    change μ.real accᶜ ≤ δ at Rr
    rw [measureReal_compl accM] at Rr
    have rr : 1-δ ≤ μ.real acc := by
      have E : μ.real univ = 1 := by simp
      linarith
    change ENNReal.ofReal (1-δ) ≤ μ acc
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]
      using ENNReal.ofReal_le_ofReal rr

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem screening_card_measurable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ) :
    Measurable (fun p : ScreenSpace ι => ((screenCandidates d γ r L Z T p.1 p.2).card : ENNReal)) :=
  measurable_lookup (fun p : ScreenSpace ι => screenCandidates d γ r L Z T p.1 p.2)
    (fun S _ => (S.card:ENNReal))
    (measurableSet_screenCandidates_fiber d γ r L Z T) (fun _ => measurable_const)

theorem expected_candidates_bound {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {d : ι → ι → ℝ} (hd : IsPseudometric d) {γ r L x : ℝ}
    (hγ : γ ≤ 1/4) (hr : r ∈ Ico 0 γ) {Z : Finset ι} (hZ : Z.Nonempty) (T : ℕ)
    (w : ι → ℝ) (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j)
    (hw : ∑ j,w j = regionWorkload d γ Z r)
    (hf : ∀ z ∈ Z, 1 ≤ ∑ j,w j*(screenWeight d γ r z j)^2)
    (hT : L/2-(T:ℝ)/(16*regionWorkload d γ Z r) ≤
      -(Real.log (regionRatio d γ Z r)+Real.log (1+Real.log (Z.card:ℝ))+x))
    (P : Instance ι) (hp : IsPositive d γ P) :
    (∫⁻ p, ((screenCandidates d γ r L Z T p.1 p.2).card:ENNReal) ∂screeningLaw w P) ≤
      ENNReal.ofReal (regionWorkload d γ Z r*(γ-r)^2/(1+Real.log (Z.card:ℝ))*Real.exp (-x)) := by
  let H := regionWorkload d γ Z r
  let D := 1+Real.log (Z.card:ℝ)
  let R := regionRatio d γ Z r
  have H0 : 0 < H := by simpa only [H,←hw] using hW
  have ep : 0 < γ-r := sub_pos.mpr hr.2
  have zp : (0:ℝ) < Z.card := by exact_mod_cast Finset.card_pos.mpr hZ
  have dp : 0 < D := by
    unfold D
    have := Real.log_nonneg (show (1:ℝ) ≤ Z.card by exact_mod_cast Finset.card_pos.mpr hZ)
    linarith
  have rp : 0 < R := by unfold R regionRatio; positivity
  have EQ : (Z.card:ℝ)*Real.exp (-(Real.log R+Real.log D+x)) =
      H*(γ-r)^2/D*Real.exp (-x) := by
    rw [neg_add,neg_add,Real.exp_add,Real.exp_add,Real.exp_neg (Real.log R),Real.exp_neg (Real.log D),
      Real.exp_log rp,Real.exp_log dp]
    unfold R regionRatio H
    field_simp [H0.ne',ep.ne',zp.ne',dp.ne'] <;> ring
  rw [screening_card_lintegral]
  calc
    _ ≤ ∑ _z ∈ Z, ENNReal.ofReal (Real.exp (-(Real.log R+Real.log D+x))) :=
      Finset.sum_le_sum fun z hz => (screening_positive_tail hd hγ hr.1 L z T w h0 hW (hf z hz) P hp).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by simpa only [hw] using hT)))
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _),EQ]

theorem screenCap_markov {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (γ r L : ℝ) (Z : Finset ι) (T : ℕ)
    (μ : Measure (ScreenSpace ι)) {q e : ℝ} (hq : 0 < q) (he : 0≤ e)
    (h : (∫⁻ p, ((screenCandidates d γ r L Z T p.1 p.2).card:ENNReal) ∂μ) ≤ ENNReal.ofReal (q*e)) :
    μ {p | ¬screenCap (some ⌊q⌋₊) (screenCandidates d γ r L Z T p.1 p.2).card} ≤ ENNReal.ofReal e := by
  let f (p : ScreenSpace ι) := ((screenCandidates d γ r L Z T p.1 p.2).card:ENNReal)
  have incl : {p : ScreenSpace ι | ¬screenCap (some ⌊q⌋₊) (screenCandidates d γ r L Z T p.1 p.2).card}
        ⊆ {p | ENNReal.ofReal q ≤ f p} := by
    intro p hp
    have E : ⌊q⌋₊ < (screenCandidates d γ r L Z T p.1 p.2).card := Nat.lt_of_not_ge hp
    have R : q < ((screenCandidates d γ r L Z T p.1 p.2).card:ℝ) :=
      (Nat.floor_lt hq.le).mp E
    change ENNReal.ofReal q ≤ f p
    have A := ENNReal.ofReal_le_ofReal R.le
    simpa [f] using A
  have MF : Measurable f := screening_card_measurable d γ r L Z T
  have P := meas_ge_le_lintegral_div (μ := μ) MF.aemeasurable (ε := ENNReal.ofReal q)
    (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top
  refine (measure_mono incl).trans (P.trans ?_)
  calc
    _ ≤ ENNReal.ofReal (q*e) / ENNReal.ofReal q := by simpa only [div_eq_mul_inv] using mul_le_mul_left h (ENNReal.ofReal q)⁻¹
    _ = _ := by
      rw [←ENNReal.ofReal_div_of_pos hq]
      congr 1
      field_simp [hq.ne']

theorem screen_cost_le_linear {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    (d : ι → ι → ℝ) {γ r L : ℝ} (hη : r < γ) (hL : 0≤ L) (Z : Finset ι) (T : ℕ)
    (w : ι → ℝ) (K : Option ℕ) (I : ℕ → ι) (ω : ι → ℕ → ℝ) :
    let M := (screenCandidates d γ r L Z T I ω).card
    let B := 32*((γ-r)^2)⁻¹*(L+Real.log (Z.card:ℝ))+1
    ((screenTester d γ r L Z T w K).cost I ω:ℝ) ≤ (T:ℝ)+B*(M:ℝ) := by
  classical
  intro M B
  have HZ := screen_card_le d γ r L Z T I ω
  rw [screenTester_cost_eq]
  change ((T + if screenCap K M then M*screenSecond (γ-r) L M else 0 : ℕ):ℝ) ≤ _
  by_cases H : screenCap K M
  · rw [if_pos H,Nat.cast_add,Nat.cast_mul]
    by_cases h : M=0
    · simp [h]
    · have hM : 0 < M := Nat.pos_of_ne_zero h
      have HB : (screenSecond (γ-r) L M:ℝ) ≤ B := screenSecond_uniform (sub_pos.mpr hη) hL hM HZ
      rw [mul_comm B]
      gcongr
  · rw [if_neg H,add_zero]
    have B0 : 0 ≤ B := by
      by_cases h : Z.card=0
      · simp [B,h]; positivity
      · have hl : 0 ≤ Real.log (Z.card:ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)
        unfold B
        positivity
    linarith [mul_nonneg B0 (Nat.cast_nonneg M : (0:ℝ) ≤ M)]

theorem screen_expected_cost_le {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) {γ r L : ℝ} (hη : r < γ) (hL : 0≤ L)
    (Z : Finset ι) (hZ : Z.Nonempty) (T : ℕ) (w : ι → ℝ)
    (h0 : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j,w j) (K : Option ℕ) (P : Instance ι) {q : ℝ} (hq : 0≤ q)
    (h : (∫⁻ p, ((screenCandidates d γ r L Z T p.1 p.2).card:ENNReal) ∂screeningLaw w P) ≤ ENNReal.ofReal q) :
    let B := 32*((γ-r)^2)⁻¹*(L+Real.log (Z.card:ℝ))+1
    (∫⁻ p : ScreenSpace ι, ((screenTester d γ r L Z T w K).cost p.1 p.2:ENNReal)
      ∂screeningLaw w P) ≤ ENNReal.ofReal ((T:ℝ)+B*q) := by
  intro B
  let μ := screeningLaw w P
  letI : IsProbabilityMeasure μ := screeningLaw_probability w h0 hW P
  let f (p : ScreenSpace ι) := ((screenCandidates d γ r L Z T p.1 p.2).card:ENNReal)
  have fM : Measurable f := screening_card_measurable d γ r L Z T
  have B0 : 0 ≤ B := by
    have hl : 0 ≤ Real.log (Z.card:ℝ) := Real.log_nonneg (by exact_mod_cast Finset.card_pos.mpr hZ)
    dsimp [B]
    positivity
  calc
    _ ≤ ∫⁻ p : ScreenSpace ι, (T:ENNReal)+ENNReal.ofReal B*f p ∂μ := by
      apply lintegral_mono
      intro p
      have E := ENNReal.ofReal_le_ofReal (screen_cost_le_linear d hη hL Z T w K p.1 p.2)
      change ENNReal.ofReal ((screenTester d γ r L Z T w K).cost p.1 p.2:ℝ) ≤
        ENNReal.ofReal ((T:ℝ)+B*(screenCandidates d γ r L Z T p.1 p.2).card) at E
      simpa only [ENNReal.ofReal_add (Nat.cast_nonneg T) (mul_nonneg B0 (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul B0,ENNReal.ofReal_natCast,f] using E
    _ = (T:ENNReal)+ENNReal.ofReal B*(∫⁻ p, f p ∂μ) := by
      rw [lintegral_add_left measurable_const,lintegral_const_mul _ fM,lintegral_const,measure_univ,mul_one]
    _ ≤ (T:ENNReal)+ENNReal.ofReal B*ENNReal.ofReal q := by gcongr
    _ = _ := by
      rw [←ENNReal.ofReal_mul B0,←ENNReal.ofReal_natCast,
        ←ENNReal.ofReal_add (Nat.cast_nonneg T) (mul_nonneg B0 hq)]

end MetricMinTest
end

section
open MeasureTheory Set MetricMinTest
open scoped ENNReal BigOperators
set_option autoImplicit false
theorem propositionC7_exact {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ δ : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 4)) (r : ℝ)
    (hr : r ∈ Set.Ico 0 γ) (Z : Finset ι) (hZ : IsRCover d Z r) (w : ι → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hwZ : ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (γ - r - d z j) 0) ^ 2)
    (hwopt : ∑ j, w j = regionWorkload d γ Z r) :
    (twoRound d γ δ Z r w).IsValid d γ δ ∧
    (⨆ (P : Instance ι) (_ : IsPositive d γ P),
        ∫⁻ p, ((twoRound d γ δ Z r w).cost p.1 p.2 : ENNReal)
          ∂((twoRound d γ δ Z r w).μξ.prod (streamLaw P))) ≤
      ENNReal.ofReal (regionWorkload d γ Z r * (60 * Real.log (1 / δ) +
        16 * Real.log (regionRatio d γ Z r) + 16 * Real.log (1 + Real.log (Z.card : ℝ)) + 1)) ∧
    Bround 2 d γ δ ≤
      ENNReal.ofReal ((1216 * (Real.log (regionRatio d γ Z r) +
        Real.log (1 + Real.log (Z.card : ℝ))) + 8450) * regionWorkload d γ Z r *
          Real.log (1 / δ)) := by
  classical
  let η := γ-r
  let H := regionWorkload d γ Z r
  let s := Real.log (Z.card:ℝ)
  let ρ := Real.log (regionRatio d γ Z r)
  let lam := Real.log (1+s)
  let L := Real.log (2/δ)
  let L0 := Real.log (1/δ)
  let q := H*η^2/(1+s)
  let A := 32*(η^2)⁻¹*(L+s)+1
  let T := ⌈(8*L+16*ρ+16*lam+16*0)*H⌉₊
  let U := ⌈(8*L+16*ρ+16*lam+16*L)*H⌉₊
  have ⟨ηp,ηs,H16,ratio⟩ := screening_gap_scale hd hγ.2 hr hZ hw0 hwZ hwopt
  have Hpos : 0 < H := by dsimp [H]; linarith
  have Wpos : 0<∑ j,w j := by simpa only [H,hwopt] using Hpos
  have ηpos : 0 < η := ηp
  have sp : 0≤ s := Real.log_nonneg (by exact_mod_cast Finset.card_pos.mpr hZ.1)
  have ρp : 0≤ ρ := Real.log_nonneg ratio
  have lamp : 0≤ lam := Real.log_nonneg (by linarith only [sp])
  have ⟨L0p,Lp,LL,EL⟩ := screening_log_scales hδ
  have Lp' : 0≤ L := by dsimp [L]; linarith
  have qpos : 0 < q := by dsimp [q]; positivity
  have A0 : 0≤ A := by dsimp [A]; positivity
  have hF (z : ι) (hz : z∈Z) : 1 ≤ ∑ j,w j*(screenWeight d γ r z j)^2 := hwZ z hz
  have TT : L/2-(T:ℝ)/(16*H) ≤ -(ρ+lam+0) :=
    screening_launch_tail (L:=L) (ρ:=ρ) (lam:=lam) (x:=0) Hpos
  have UU : L/2-(U:ℝ)/(16*H) ≤ -(ρ+lam+L) :=
    screening_launch_tail (L:=L) (ρ:=ρ) (lam:=lam) (x:=L) Hpos
  have TN : (T:ℝ)+A*q ≤ (40*L+16*ρ+16*lam+16*0+1)*H :=
    screening_launch_cost ηpos ηs H16 Lp ρp lamp (by norm_num) sp
  have UN : (U:ℝ)+A*q ≤ (40*L+16*ρ+16*lam+16*L+1)*H :=
    screening_launch_cost ηpos ηs H16 Lp ρp lamp Lp' sp
  have EQ : twoRound d γ δ Z r w = screenTester d γ r L Z T w none := by
    simpa [T,L,ρ,lam,s,H] using twoRound_eq_uncapped d γ δ Z r w
  rw [EQ]
  refine ⟨?_,?_,?_⟩
  · apply screenTester_valid_of_cap d hr.2 Lp' hδ.1.le EL Z hZ T w hw0 Wpos none
    intro P hp
    simp [screenCap]
  · refine iSup_le fun P => iSup_le fun hp => ?_
    have EM0 := expected_candidates_bound hd hγ.2 hr hZ.1 T w hw0 Wpos hwopt hF TT P hp
    have EM : (∫⁻ p, ((screenCandidates d γ r L Z T p.1 p.2).card:ENNReal)
        ∂screeningLaw w P) ≤ ENNReal.ofReal q := by
      simpa only [neg_zero,Real.exp_zero,mul_one] using EM0
    have M := screen_expected_cost_le d hr.2 Lp' Z hZ.1 T w hw0 Wpos none P qpos.le EM
    change (∫⁻ p : ScreenSpace ι, ((screenTester d γ r L Z T w none).cost p.1 p.2:ENNReal)
        ∂screeningLaw w P) ≤ _
    refine M.trans (ENNReal.ofReal_le_ofReal (TN.trans ?_))
    change (40*L+16*ρ+16*lam+16*0+1)*H ≤ H*(60*L0+16*ρ+16*lam+1)
    rw [mul_comm H]
    apply mul_le_mul_of_nonneg_right _ Hpos.le
    linarith only [LL]
  · let K := some ⌊q⌋₊
    let B := screenTester d γ r L Z U w K
    have VB : B.IsValid d γ δ := by
      apply screenTester_valid_of_cap d hr.2 Lp' hδ.1.le EL Z hZ U w hw0 Wpos K
      intro P hp
      have EM := expected_candidates_bound hd hγ.2 hr hZ.1 U w hw0 Wpos hwopt hF UU P hp
      rw [EL] at EM
      exact screenCap_markov d γ r L Z U (screeningLaw w P) qpos (div_nonneg hδ.1.le (by norm_num)) EM
    let R := (1216*(ρ+lam)+8450)*H*L0
    have R0 : 0 ≤ R := by dsimp [R]; positivity
    have BR (I : B.Ξ) (ω : ι → ℕ → ℝ) : (B.cost I ω:ℝ) ≤ R := by
      change (ℕ → ι) at I
      have UL : (U:ℝ)+A*q ≤ R := UN.trans (by
        dsimp only [R]
        rw [mul_assoc,mul_comm H L0,←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ Hpos.le
        have J := mul_nonneg (show 0≤ ρ+lam by positivity) (show 0≤ L0-1 by linarith)
        nlinarith only [J,L0p,LL,ρp,lamp])
      let M := (screenCandidates d γ r L Z U I ω).card
      by_cases HC : screenCap K M
      · have MC : (M:ℝ) ≤ q :=
          (Nat.cast_le.mpr (show M≤ ⌊q⌋₊ from HC)).trans (Nat.floor_le qpos.le)
        calc
          _ ≤ (U:ℝ)+A*(M:ℝ) := screen_cost_le_linear d hr.2 Lp' Z U w K I ω
          _ ≤ _ := (add_le_add_right (mul_le_mul_of_nonneg_left MC A0) _).trans UL
      · have EC : B.cost I ω=U := by
          change (screenTester d γ r L Z U w K).cost I ω=U
          rw [screenTester_cost_eq]
          change U+(if screenCap K M then M*screenSecond η L M else 0)=U
          rw [if_neg HC,add_zero]
        rw [EC]
        exact (le_add_of_nonneg_right (mul_nonneg A0 qpos.le)).trans UL
    have HN : Bround 2 d γ δ ≤ (⌊R⌋₊:ENNReal) := by
      unfold Bround
      exact (iInf_le _ ⌊R⌋₊).trans (iInf_le _ ⟨B,VB,fun I ω => Nat.le_floor (BR I ω)⟩)
    exact HN.trans (by rw [←ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (Nat.floor_le R0))
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem regionInfo_univ_zero {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ) :
    regionWorkload d γ Finset.univ 0 = infoWorkload d γ := by
  simp [regionWorkload,infoWorkload]

theorem critical_screening_scales {m : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    regionRatio (dm m γ) γ Finset.univ 0 = 1+3*(m:ℝ)/4 ∧
    Real.log (1+Real.log (Fintype.card (Fin m → Fin 4):ℝ)) ≤ 2*Real.log (1+(m:ℝ)) ∧
    Real.log (regionRatio (dm m γ) γ Finset.univ 0) ≤ Real.log (1+(m:ℝ)) := by
  let V := Fin m → Fin 4
  let N := (4:ℝ)^m
  let g := 1+3*(m:ℝ)/4
  have hn : 0 < N := by dsimp [N]; positivity
  have hm : 0≤ (m:ℝ) := Nat.cast_nonneg _
  have gp : 0 < g := by dsimp [g]; positivity
  have E : (Fintype.card V:ℝ)=N := by simp [V,N,Fintype.card_pi]
  have r : regionRatio (dm m γ) γ Finset.univ 0 = g := by
    unfold regionRatio
    rw [regionInfo_univ_zero,info_critical_exact hγ]
    simp only [Finset.card_univ,sub_zero]
    rw [E]
    change N*(γ^2)⁻¹/(N/(γ^2*g))=g
    field_simp [hn.ne',hγ.ne',gp.ne']
  refine ⟨r,?_,?_⟩
  · rw [E]
    have A : Real.log N=(m:ℝ)*Real.log 4 := Real.log_pow _ _
    have B : Real.log (4:ℝ)≤ 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    rw [A,←show Real.log ((1+(m:ℝ))^2)=2*Real.log (1+(m:ℝ)) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log
    · positivity
    · nlinarith only [mul_le_mul_of_nonneg_left B hm,sq_nonneg (m:ℝ)]
  · rw [r]
    exact Real.log_le_log gp (by dsimp [g]; linarith)

theorem critical_two_round_upper {m : ℕ} {γ δ : ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) (1/4)) (hδ : δ ∈ Ioc (0:ℝ) (1/4)) :
    Cround 2 (dm m γ) γ δ ≤ ENNReal.ofReal (8450*infoWorkload (dm m γ) γ *
      (Real.log (1/δ)+Real.log (1+(m:ℝ)))) ∧
    Bround 2 (dm m γ) γ δ ≤ ENNReal.ofReal (8450*infoWorkload (dm m γ) γ*Real.log (1/δ)*
      (1+Real.log (1+(m:ℝ)))) := by
  classical
  let V := Fin m → Fin 4
  let d := dm m γ
  let Z : Finset V := Finset.univ
  let u := γ^2*(1+3*(m:ℝ)/4)
  have up : 0 < u := by
    have hp := hγ.1
    dsimp [u]
    positivity
  let w (_ : V) := u⁻¹
  have D : IsPseudometric d := (dm_ultrametric hγ.1).1
  have ZC : IsRCover d Z 0 := ⟨Finset.univ_nonempty,fun i => ⟨i,Finset.mem_univ _,(D.1 i).le⟩⟩
  have w0 (j : V) : 0≤ w j := by unfold w; positivity
  have wz (z : V) (_ : z∈Z) : 1 ≤ ∑ j,w j*(max (γ-0-d z j) 0)^2 := by
    unfold w
    simp only [sub_zero,←Finset.mul_sum]
    rw [critical_row_sum hγ.1]
    exact (inv_mul_cancel₀ up.ne').ge
  have wopt : ∑ j,w j = regionWorkload d γ Z 0 := by
    rw [regionInfo_univ_zero,info_critical_exact hγ.1]
    simp [w,u,nsmul_eq_mul,div_eq_mul_inv,V,Fintype.card_pi]
  have ⟨A,B,C⟩ := propositionC7_exact d D γ δ hγ hδ 0 ⟨le_rfl,hγ.1⟩ Z ZC w w0 wz wopt
  have HC : Cround 2 d γ δ ≤ _ :=
    (iInf_le _ (twoRound d γ δ Z 0 w)).trans ((iInf_le _ A).trans B)
  rw [regionInfo_univ_zero] at HC C
  have ⟨_,lam,rho⟩ := critical_screening_scales (m:=m) hγ.1
  have HS : 0 ≤ infoWorkload d γ := by rw [info_critical_exact hγ.1]; positivity
  have Hm : 0 ≤ Real.log (1+(m:ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  have ⟨HL,_,_,_⟩ := screening_log_scales hδ
  refine ⟨HC.trans (ENNReal.ofReal_le_ofReal ?_),C.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · dsimp [Z] at *
    try simp only [Finset.card_univ] at *
    change infoWorkload d γ * _ ≤ _
    rw [mul_comm 8450, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ HS
    linarith only [lam,rho,Hm,HL]
  · have L0 : 0 ≤ Real.log (1/δ) := by linarith
    have H0 : 1216*(Real.log (regionRatio d γ Z 0)+Real.log (1+Real.log (Z.card:ℝ)))+8450 ≤
        8450*(1+Real.log (1+(m:ℝ))) := by
      simp only [Z,Finset.card_univ]
      linarith only [lam,rho,Hm]
    have I := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H0 HS) L0
    refine I.trans_eq ?_
    ring

end MetricMinTest
end

section
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem log_four_gt_one : 1 < Real.log (4:ℝ) := by
  have H := Real.log_lt_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num) (by norm_num)
  rw [Real.log_inv] at H
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  norm_num at H ⊢
  linarith

theorem critical_advantage_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      0 ≤ Real.log ((4:ℝ)^m)/Real.log (Real.log ((4:ℝ)^m)) ∧
      (Real.log ((4:ℝ)^m)/Real.log (Real.log ((4:ℝ)^m))) *
          (1+Real.log (1+(m:ℝ))) ≤ C*(m:ℝ) := by
  let a := Real.log (4:ℝ)
  let c := Real.log a
  let D := 1+Real.log (2:ℝ)
  have ap : 1 < a := log_four_gt_one
  have cp : 0 < c := Real.log_pos ap
  have dp : 0≤ D := by dsimp [D]; positivity
  refine ⟨a*(1+D/c),by positivity,?_⟩
  intro m hm
  let n : ℝ := m
  have n1 : 1≤ n := by unfold n; exact_mod_cast hm
  have np : 0 < n := by linarith
  have LA : Real.log ((4:ℝ)^m)=n*a := Real.log_pow _ _
  have B : Real.log (n*a)=Real.log n+c := Real.log_mul np.ne' (by linarith)
  have C0 : 0≤ Real.log n := Real.log_nonneg n1
  have C1 : c ≤ Real.log (n*a) := by rw [B]; linarith
  have Lpos : 0 < Real.log (n*a) := cp.trans_le C1
  have X : Real.log (1+n) ≤ Real.log 2+Real.log n := by
    rw [←Real.log_mul (by norm_num : (2:ℝ)≠0) np.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have Y : 1+Real.log (1+n) ≤ Real.log (n*a) + D := by
    dsimp [D]
    rw [B]
    linarith
  have E : D ≤ (D/c)*Real.log (n*a) := calc
    D = (D/c)*c := by field_simp [cp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left C1 (div_nonneg dp cp.le)
  rw [LA]
  refine ⟨by positivity,?_⟩
  have H : (1+Real.log (1+n))/Real.log (n*a) ≤ 1+D/c := by
    apply (div_le_iff₀ Lpos).mpr
    linarith only [Y,E, mul_add (Real.log (n*a)) 1 (D/c),add_mul (1:ℝ) (D/c) (Real.log (n*a))]
  calc
    _ = (n*a)*((1+Real.log (1+n))/Real.log (n*a)) := by ring
    _ ≤ (n*a)*(1+D/c) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by ring

end MetricMinTest
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem critical_two_round_separation {δ c : ℝ} (hd : δ ∈ Ioc (0:ℝ) (1/10)) (hc : 0 < c)
    (cert : ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Ioc (0:ℝ) (1/4) →
      certWorkload (dm m γ) γ = (4:ℝ)^m/γ^2)
    (lower : ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Ioc (0:ℝ) (1/4) →
      ENNReal.ofReal (c*certWorkload (dm m γ) γ) ≤ Cna (dm m γ) γ δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Ioc (0:ℝ) (1/4) →
      ENNReal.ofReal (a*(Real.log ((4:ℝ)^m)/Real.log (Real.log ((4:ℝ)^m)))) *
          Bround 2 (dm m γ) γ δ ≤ ENNReal.ofReal (certWorkload (dm m γ) γ) ∧
      ENNReal.ofReal (a*(Real.log ((4:ℝ)^m)/Real.log (Real.log ((4:ℝ)^m)))) *
          Bround 2 (dm m γ) γ δ ≤ Cna (dm m γ) γ δ ∧
      ENNReal.ofReal (a*(Real.log ((4:ℝ)^m)/Real.log (Real.log ((4:ℝ)^m)))) *
          Cround 2 (dm m γ) γ δ ≤ ENNReal.ofReal (certWorkload (dm m γ) γ) ∧
      ENNReal.ofReal (a*(Real.log ((4:ℝ)^m)/Real.log (Real.log ((4:ℝ)^m)))) *
          Cround 2 (dm m γ) γ δ ≤ Cna (dm m γ) γ δ := by
  let L := Real.log (1/δ)
  have hd' : δ ∈ Ioc (0:ℝ) (1/4) := ⟨hd.1,by linarith [hd.2]⟩
  have L1 : 1≤ L := (screening_log_scales hd').1
  obtain ⟨K,Kp,scale⟩ := critical_advantage_scale
  let D := 2*8450*K*L
  let q := min (1:ℝ) c
  have L0 : 0 < L := by linarith
  have D0 : 0 < D := by unfold D; positivity
  have q0 : 0 < q := lt_min (by norm_num) hc
  let a := q/D
  have ap : 0 < a := div_pos q0 D0
  refine ⟨a,ap,?_⟩
  intro m hm γ hγ
  let F := certWorkload (dm m γ) γ
  let H := infoWorkload (dm m γ) γ
  let S := Real.log (1+(m:ℝ))
  let G := Real.log ((4:ℝ)^m)/Real.log (Real.log ((4:ℝ)^m))
  let U := 8450*H*L*(1+S)
  have F0 : 0 < F := by dsimp [F]; rw [cert m hm γ hγ]; have := hγ.1; positivity
  have H0 : 0 < H := by dsimp [H]; rw [info_critical_exact hγ.1]; have := hγ.1; positivity
  have S0 : 0≤ S := Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0:ℝ)≤ m)])
  have hH : H*(m:ℝ) ≤ 2*F := by
    have ep : 0 < γ^2 := sq_pos_of_pos hγ.1
    have mp : 0≤ (m:ℝ) := Nat.cast_nonneg _
    have gp : 0 < 1+3*(m:ℝ)/4 := by positivity
    dsimp [F,H]
    rw [cert m hm γ hγ,info_critical_exact hγ.1]
    have K4 : 0 < (4:ℝ)^m/γ^2 := by positivity
    calc
      _ = ((4:ℝ)^m/γ^2)*((m:ℝ)/(1+3*(m:ℝ)/4)) := by field_simp [ep.ne',gp.ne']
      _ ≤ ((4:ℝ)^m/γ^2)*2 := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ gp).2 (by linarith)) K4.le
      _ = _ := mul_comm _ _
  have ⟨G0,GS⟩ := scale m hm
  have R : G*U ≤ D*F := calc
    _ = (8450*L*H)*(G*(1+S)) := by dsimp [U]; ring
    _ ≤ (8450*L*H)*(K*(m:ℝ)) := mul_le_mul_of_nonneg_left GS (by positivity)
    _ = (8450*L*K)*(H*(m:ℝ)) := by ring
    _ ≤ (8450*L*K)*(2*F) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by dsimp [D]; ring
  have au : a*G*U ≤ q*F := calc
    _ = a*(G*U) := by ring
    _ ≤ a*(D*F) := mul_le_mul_of_nonneg_left R ap.le
    _ = _ := by dsimp [a]; field_simp [D0.ne']
  have ⟨B0,B1⟩ := critical_two_round_upper (m:=m) hγ hd'
  have Bu : Bround 2 (dm m γ) γ δ ≤ ENNReal.ofReal U := B1
  have Cu : Cround 2 (dm m γ) γ δ ≤ ENNReal.ofReal U := by
    refine B0.trans (ENNReal.ofReal_le_ofReal ?_)
    change 8450*H*(L+S) ≤ _
    unfold U
    rw [mul_assoc (8450*H)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [mul_nonneg S0 (show 0≤ L-1 by linarith)]
  have C0 : ENNReal.ofReal (q*F) ≤ ENNReal.ofReal F := ENNReal.ofReal_le_ofReal
    (by simpa using mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) c) F0.le)
  have C1 : ENNReal.ofReal (q*F) ≤ Cna (dm m γ) γ δ :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) c) F0.le)).trans
      (lower m hm γ hγ)
  have mult {z : ENNReal} (hz : z ≤ ENNReal.ofReal U) :
      ENNReal.ofReal (a*G)*z ≤ ENNReal.ofReal (q*F) := by
    refine (mul_le_mul_right hz _).trans ?_
    rw [←ENNReal.ofReal_mul (mul_nonneg ap.le G0)]
    exact ENNReal.ofReal_le_ofReal au
  exact ⟨(mult Bu).trans C0,(mult Bu).trans C1,(mult Cu).trans C0,(mult Cu).trans C1⟩

end MetricMinTest
end

section
open MeasureTheory Set MetricMinTest
open scoped ENNReal BigOperators
set_option autoImplicit false
theorem solution :
    (∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      IsUltrametric (dm m γ) ∧
      infoWorkload (dm m γ) γ = (4 : ℝ) ^ m / (γ ^ 2 * (1 + 3 * (m : ℝ) / 4)) ∧
      certWorkload (dm m γ) γ = (4 : ℝ) ^ m / γ ^ 2) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      (∀ (j j' : Fin m → Fin 4) (ρ ρ' : ℝ),
        Disjoint (ball (dm m γ) j ρ) (ball (dm m γ) j' ρ') ∨
        ball (dm m γ) j ρ ⊆ ball (dm m γ) j' ρ' ∨ ball (dm m γ) j' ρ' ⊆ ball (dm m γ) j ρ) ∧
      certWorkloadInt (dm m γ) γ = certWorkload (dm m γ) γ) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      δ ∈ Set.Ioc (0 : ℝ) (1 / 10) →
      ENNReal.ofReal (c * (certWorkload (dm m γ) γ +
          infoWorkload (dm m γ) γ * Real.log (1 / δ))) ≤ Cna (dm m γ) γ δ ∧
      Cna (dm m γ) γ δ ≤ Bna (dm m γ) γ δ ∧
      Bna (dm m γ) γ δ ≤ ENNReal.ofReal (C * (certWorkload (dm m γ) γ +
          infoWorkload (dm m γ) γ * Real.log (1 / δ)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ δ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      δ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      Cround 2 (dm m γ) γ δ ≤ ENNReal.ofReal (C * infoWorkload (dm m γ) γ *
          (Real.log (1 / δ) + Real.log (1 + m))) ∧
      Bround 2 (dm m γ) γ δ ≤ ENNReal.ofReal (C * infoWorkload (dm m γ) γ * Real.log (1 / δ) *
          (1 + Real.log (1 + m)))) ∧
    (∀ δ : ℝ, δ ∈ Set.Ioc (0 : ℝ) (1 / 10) → ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ,
      γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      ENNReal.ofReal (c * (Real.log ((4 : ℝ) ^ m) / Real.log (Real.log ((4 : ℝ) ^ m)))) *
          Bround 2 (dm m γ) γ δ ≤ ENNReal.ofReal (certWorkload (dm m γ) γ) ∧
      ENNReal.ofReal (c * (Real.log ((4 : ℝ) ^ m) / Real.log (Real.log ((4 : ℝ) ^ m)))) *
          Bround 2 (dm m γ) γ δ ≤ Cna (dm m γ) γ δ ∧
      ENNReal.ofReal (c * (Real.log ((4 : ℝ) ^ m) / Real.log (Real.log ((4 : ℝ) ^ m)))) *
          Cround 2 (dm m γ) γ δ ≤ ENNReal.ofReal (certWorkload (dm m γ) γ) ∧
      ENNReal.ofReal (c * (Real.log ((4 : ℝ) ^ m) / Real.log (Real.log ((4 : ℝ) ^ m)))) *
          Cround 2 (dm m γ) γ δ ≤ Cna (dm m γ) γ δ) := by
  obtain ⟨c,C,cp,Cp,theta⟩ := critical_base_theta (b:=4) (by omega)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro m hm γ hγ
    exact ⟨dm_ultrametric hγ.1,info_critical_exact hγ.1,(critical_cert_optima hγ.1).1⟩
  · intro m hm γ hγ
    have H := critical_cert_optima (m:=m) hγ.1
    exact ⟨balls_laminar_of_ultrametric (dm_ultrametric hγ.1),H.2.trans H.1.symm⟩
  · exact ⟨c,C,cp,Cp,fun m hm γ δ hγ hd => let R := theta m hm γ δ hγ hd; ⟨R.1,R.2.1,R.2.2.1⟩⟩
  · exact ⟨8450,by norm_num,fun m hm γ δ hγ hd => critical_two_round_upper hγ hd⟩
  · intro δ hd
    apply critical_two_round_separation hd cp (fun m _ γ hγ => (critical_cert_optima hγ.1).1)
    intro m hm γ hγ
    have I : 0 ≤ infoWorkload (dm m γ) γ := by rw [info_critical_exact hγ.1]; positivity
    have L : 0 ≤ Real.log (1/δ) :=
      Real.log_nonneg ((one_le_div hd.1).2 (by linarith [hd.2]))
    have R : c*certWorkload (dm m γ) γ ≤
        c*(certWorkload (dm m γ) γ+infoWorkload (dm m γ) γ*Real.log (1/δ)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg I L)) cp.le
    exact (ENNReal.ofReal_le_ofReal R).trans (theta m hm γ δ hγ hd).1
end
