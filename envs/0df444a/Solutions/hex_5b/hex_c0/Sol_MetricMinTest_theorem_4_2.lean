-- Prove2me | solution 1 for MetricMinTest.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T11:53:00.53519+00:00
-- url     : https://prove2.me/submissions/ce69f9aa-17bf-4209-a465-c53546a861a9

import Definitions.hex_04.hex_d1.Def_MetricMinTest_dm
import Definitions.hex_2f.hex_77.Def_MetricMinTest_IsUltrametric
import Definitions.hex_7f.hex_a5.Def_MetricMinTest_ball
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Definitions.hex_94.hex_cf.Def_MetricMinTest_certWorkload
import Definitions.hex_0f.hex_79.Def_MetricMinTest_certWorkloadInt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_cf.hex_84.Def_MetricMinTest_distProfile
import Mathlib.Data.Finset.Sort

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
  have B := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1<(4:ℝ)) H'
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

open Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

/-- The first two conjuncts of the exact theorem, without the testing-cost claims. -/
theorem critical_geometry_checked :
    (∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      IsUltrametric (dm m γ) ∧
      infoWorkload (dm m γ) γ = (4 : ℝ) ^ m / (γ ^ 2 * (1 + 3 * (m : ℝ) / 4)) ∧
      certWorkload (dm m γ) γ = (4 : ℝ) ^ m / γ ^ 2) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      (∀ (j j' : Fin m → Fin 4) (ρ ρ' : ℝ),
        Disjoint (ball (dm m γ) j ρ) (ball (dm m γ) j' ρ') ∨
        ball (dm m γ) j ρ ⊆ ball (dm m γ) j' ρ' ∨ ball (dm m γ) j' ρ' ⊆ ball (dm m γ) j ρ) ∧
      certWorkloadInt (dm m γ) γ = certWorkload (dm m γ) γ) := by
  constructor
  · intro m hm γ hγ
    exact ⟨dm_ultrametric hγ.1,info_critical_exact hγ.1,(critical_cert_optima hγ.1).1⟩
  · intro m hm γ hγ
    have H := critical_cert_optima (m := m) hγ.1
    exact ⟨balls_laminar_of_ultrametric (dm_ultrametric hγ.1),H.2.trans H.1.symm⟩

noncomputable def separationRatio (m : ℕ) : ℝ :=
  Real.log ((4:ℝ)^m) / Real.log (Real.log ((4:ℝ)^m))

theorem log_four_gt_one : (1:ℝ) < Real.log 4 :=
  (Real.lt_log_iff_exp_lt (by norm_num)).2 (Real.exp_one_lt_three.trans (by norm_num))

theorem separationRatio_pos {m : ℕ} (hm : 1 ≤ m) : 0 < separationRatio m := by
  have H : (1:ℝ) ≤ m := by exact_mod_cast hm
  have G : 1 < Real.log ((4:ℝ)^m) := by
    rw [Real.log_pow]
    nlinarith only [H,log_four_gt_one,mul_nonneg (sub_nonneg.mpr H) (sub_nonneg.mpr log_four_gt_one.le)]
  exact div_pos (zero_lt_one.trans G) (Real.log_pos G)

theorem separation_log_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, 1 ≤ m →
      separationRatio m * (1+Real.log (1+(m:ℝ))) ≤ A*(1+3*(m:ℝ)/4) := by
  let c := Real.log (Real.log 4)
  let a := 1 + (1+Real.log 2)/c
  have hc : 0 < c := Real.log_pos log_four_gt_one
  have hb : 0 < 1+Real.log (2:ℝ) := by positivity
  have ha : 1 ≤ a := by
    dsimp [a]
    linarith only [div_pos hb hc]
  have h4 : 0 < Real.log 4 := zero_lt_one.trans log_four_gt_one
  refine ⟨2*a*Real.log 4,by positivity,?_⟩
  intro m hm
  have H : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := zero_lt_one.trans_le H
  have hlnm : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg H
  have hden : 0 < Real.log (m:ℝ) + c := by linarith
  have U : Real.log (1+(m:ℝ)) ≤ Real.log 2 + Real.log (m:ℝ) := by
    rw [←Real.log_mul (by norm_num : (2:ℝ) ≠ 0) mp.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hcE : a*c=c+(1+Real.log 2) := by
    dsimp [a]
    field_simp [hc.ne']
    all_goals ring
  have W : 1+Real.log (1+(m:ℝ)) ≤ a*(Real.log (m:ℝ)+c) := by
    rw [mul_add,hcE]
    have T := mul_le_mul_of_nonneg_right ha hlnm
    linarith
  unfold separationRatio
  rw [Real.log_pow,Real.log_mul mp.ne' h4.ne']
  change ((m:ℝ)*Real.log 4)/(Real.log (m:ℝ)+c)*(1+Real.log (1+(m:ℝ))) ≤ _
  calc
    _ ≤ ((m:ℝ)*Real.log 4)/(Real.log (m:ℝ)+c)*(a*(Real.log (m:ℝ)+c)) :=
      mul_le_mul_of_nonneg_left W (by positivity)
    _ = (m:ℝ)*Real.log 4*a := by field_simp [hden.ne'] <;> ring
    _ ≤ _ := by
      have X : (m:ℝ) ≤ 2*(1+3*(m:ℝ)/4) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right X
        (mul_nonneg h4.le (zero_le_one.trans ha))]

end MetricMinTest
end

section
open Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest

/-- The gap conclusion needs only the already-computed workloads and the two quantitative bounds. -/
theorem critical_cost_separation_bridge {c₀ C L : ℝ} (hc : 0 < c₀) (hC : 0 < C) (hL : 1 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, 0 < γ →
      ∀ nonadapt twoExpect twoBudget : ENNReal,
      ENNReal.ofReal (c₀*(certWorkload (dm m γ) γ + infoWorkload (dm m γ) γ * L)) ≤ nonadapt →
      twoExpect ≤ ENNReal.ofReal (C * infoWorkload (dm m γ) γ * (L+Real.log (1+(m:ℝ)))) →
      twoBudget ≤ ENNReal.ofReal (C * infoWorkload (dm m γ) γ * L*(1+Real.log (1+(m:ℝ)))) →
      ENNReal.ofReal (c*separationRatio m) * twoBudget ≤ ENNReal.ofReal (certWorkload (dm m γ) γ) ∧
      ENNReal.ofReal (c*separationRatio m) * twoBudget ≤ nonadapt ∧
      ENNReal.ofReal (c*separationRatio m) * twoExpect ≤ ENNReal.ofReal (certWorkload (dm m γ) γ) ∧
      ENNReal.ofReal (c*separationRatio m) * twoExpect ≤ nonadapt := by
  obtain ⟨A,hA,hAB⟩ := separation_log_bound
  let k := min 1 c₀
  let c := k/(A*C*L)
  have Lpos : 0 < L := zero_lt_one.trans_le hL
  have Kpos : 0 < k := lt_min zero_lt_one hc
  have cpos : 0 < c := by unfold c; positivity
  refine ⟨c,cpos,?_⟩
  intro m hm γ hγ nonadapt twoExpect twoBudget hNon hExpect hBudget
  let F := (4:ℝ)^m/γ^2
  let T := 1+3*(m:ℝ)/4
  let H := F/T
  let z := Real.log (1+(m:ℝ))
  let Q := separationRatio m
  have hFp : 0 < F := by dsimp [F]; positivity
  have hTp : 0 < T := by dsimp [T]; positivity
  have hHp : 0 < H := div_pos hFp hTp
  have hz : 0 ≤ z := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg m))
  have hQ : 0 < Q := separationRatio_pos hm
  have hF : certWorkload (dm m γ) γ = F := (critical_cert_optima hγ).1
  have hH : infoWorkload (dm m γ) γ = H := by
    rw [info_critical_exact hγ]
    unfold H F T
    field_simp [hγ.ne',hTp.ne']
  rw [hF,hH] at hNon
  rw [hH] at hExpect hBudget
  rw [hF]
  let S := C*H*L*(1+z)
  have he : twoExpect ≤ ENNReal.ofReal S := by
    apply hExpect.trans
    apply ENNReal.ofReal_le_ofReal
    rw [show S = C*H*(L*(1+z)) by dsimp [S]; ring]
    change C*H*(L+z) ≤ C*H*(L*(1+z))
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hHp.le)
    have D := mul_le_mul_of_nonneg_right hL hz
    linarith
  have R : c*Q*S ≤ k*F := by
    have B : Q*(1+z) ≤ A*T := hAB m hm
    have hf : 0 ≤ k*F/(A*T) := by positivity
    calc
      _ = (k*F/(A*T))*(Q*(1+z)) := by
        dsimp only [c,S,H]
        field_simp [hA.ne',hC.ne',Lpos.ne',hTp.ne'] <;> ring
      _ ≤ (k*F/(A*T))*(A*T) := mul_le_mul_of_nonneg_left B hf
      _ = _ := div_mul_cancel₀ _ (mul_pos hA hTp).ne'
  have bound (X : ENNReal) (hX : X ≤ ENNReal.ofReal S) :
      ENNReal.ofReal (c*Q)*X ≤ ENNReal.ofReal (k*F) := by
    calc
      _ ≤ ENNReal.ofReal (c*Q)*ENNReal.ofReal S := mul_le_mul_right hX _
      _ = ENNReal.ofReal (c*Q*S) := (ENNReal.ofReal_mul (mul_nonneg cpos.le hQ.le)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal R
  have kF : ENNReal.ofReal (k*F) ≤ ENNReal.ofReal F := by
    apply ENNReal.ofReal_le_ofReal
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 c₀) hFp.le
  have kC : ENNReal.ofReal (k*F) ≤ nonadapt := by
    apply LE.le.trans _ hNon
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ c₀*F := mul_le_mul_of_nonneg_right (min_le_right 1 c₀) hFp.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hHp.le Lpos.le)) hc.le
  exact ⟨(bound _ hBudget).trans kF,(bound _ hBudget).trans kC,
    (bound _ he).trans kF,(bound _ he).trans kC⟩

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
  have E : dist (r/2) (0:ℝ)<r := by rw [Real.dist_0_eq_abs,abs_of_pos he]; linarith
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

theorem critical_gap_decay {m : ℕ} (γ : ℝ) (x y : Fin m → Fin 4) :
    γ-dm m γ x y = γ*decay (lev x y) := by
  rw [dm_criticalDistance]
  unfold criticalDistance geomProfile decay
  rw [sub_sub_cancel]
  change γ * (4:ℝ)^(-((1/2:ℝ)*(lev x y:ℝ))) = _
  rw [Real.rpow_neg (by norm_num : 0 ≤ (4:ℝ)),Real.rpow_mul (by norm_num : 0 ≤ (4:ℝ))]
  have E : (4:ℝ)^(1/2:ℝ) = 2 := by rw [←Real.sqrt_eq_rpow]; norm_num
  rw [E,Real.rpow_natCast]

/-- A strictly negative alternative at the center, with the exact geometric mean restrictions. -/
theorem critical_lowered_means {m : ℕ} {γ ε : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4))
    (hε : ε ∈ Ioc (0:ℝ) 1) (x : Fin m → Fin 4) :
    (∀ y, dm m γ y x - ε ∈ Icc (-1:ℝ) 1) ∧
    dm m γ x x - ε < 0 ∧
    ∀ y z, |(dm m γ y x - ε)-(dm m γ z x - ε)| ≤ dm m γ y z := by
  have U := dm_ultrametric hγ.1 (m := m)
  have nn (y : Fin m → Fin 4) : 0 ≤ dm m γ y x := by
    rw [dm_criticalDistance,←criticalDistance_zero γ]
    exact (criticalDistance_strictMono hγ.1).monotone (Nat.zero_le _)
  refine ⟨?_,?_,?_⟩
  · intro y
    have H := dm_below_margin hγ.1 y x
    exact ⟨by linarith [nn y,hε.2],by linarith [hε.1,hγ.2]⟩
  · rw [U.1.1 x]; linarith [hε.1]
  · intro y z
    have A := U.1.2.2 y z x
    have B := U.1.2.2 z y x
    rw [U.1.2.1 z y] at B
    exact abs_le.2 ⟨by linarith,by linarith⟩

noncomputable def nullBit (γ : ℝ) : ℝ := (1+γ)/2
noncomputable def boundaryBit {m : ℕ} (γ : ℝ) (center arm : Fin m → Fin 4) : ℝ :=
  (1+dm m γ arm center)/2

theorem binary_profile_term_le {m : ℕ} {γ : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4))
    (x y z : Fin m → Fin 4) :
    let p := nullBit γ
    let q := boundaryBit γ x z
    let r := boundaryBit γ y z
    0 ≤ (q-p)*(r-p) ∧
    (q-p)*(r-p)/(p*(1-p)) ≤ (2*γ^2)*(decay (lev z x)*decay (lev z y)) := by
  have Z (i : Fin m → Fin 4) : boundaryBit γ i z - nullBit γ = -(γ*decay (lev z i))/2 := by
    unfold boundaryBit nullBit
    have H := critical_gap_decay γ z i
    linarith
  dsimp only
  rw [Z x,Z y]
  have hx := decay_nonneg (lev z x)
  have hy := decay_nonneg (lev z y)
  have hxy := mul_nonneg hx hy
  have P : 0 < nullBit γ := by unfold nullBit; linarith [hγ.1]
  have P1 : nullBit γ < 1 := by unfold nullBit; linarith [hγ.2]
  have Dpos : 0 < nullBit γ * (1-nullBit γ) := mul_pos P (sub_pos.mpr P1)
  have D : 1/8 ≤ nullBit γ*(1-nullBit γ) := by
    unfold nullBit
    have E := mul_nonneg (sub_nonneg.mpr hγ.2) (show 0 ≤ γ+1/4 by linarith [hγ.1])
    nlinarith
  constructor
  · have X : 0 ≤ γ*decay (lev z x) := mul_nonneg hγ.1.le hx
    have Y : 0 ≤ γ*decay (lev z y) := mul_nonneg hγ.1.le hy
    exact mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr X) (by norm_num))
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Y) (by norm_num))
  · apply (div_le_iff₀ Dpos).2
    have H : 0 ≤ (2*γ^2)*(decay (lev z x)*decay (lev z y)) := by positivity
    have Z := mul_le_mul_of_nonneg_left D H
    nlinarith only [Z]

/-- Finite likelihood cross moment for a deterministic design with per-arm count capped by U.
The alternatives here are the limiting zero-mean alternatives; transfer to negative means is separate. -/
theorem capped_binary_cross_moment {m : ℕ} {γ U : ℝ} (hγ : γ ∈ Ioc (0:ℝ) (1/4))
    (n : (Fin m → Fin 4) → ℕ) (hU : ∀ z, (n z:ℝ) ≤ U) (x y : Fin m → Fin 4) :
    let I := (z : Fin m → Fin 4) × Fin (n z)
    let p : I → ℝ := fun _ => nullBit γ
    let q : I → ℝ := fun i => boundaryBit γ x i.1
    let r : I → ℝ := fun i => boundaryBit γ y i.1
    (∑ obs : I → Bool, productBinaryMass p obs * productBinaryRatio p q obs * productBinaryRatio p r obs)
      ≤ Real.exp ((2*γ^2)*U*(∑ z, decay (lev z x)*decay (lev z y))) := by
  classical
  intro I p q r
  let G (z : Fin m → Fin 4) :=
    (boundaryBit γ x z-nullBit γ)*(boundaryBit γ y z-nullBit γ)/(nullBit γ*(1-nullBit γ))
  let V (z : Fin m → Fin 4) := decay (lev z x)*decay (lev z y)
  have hp : ∀ i, 0 < p i := by intro i; change 0 < nullBit γ; unfold nullBit; linarith [hγ.1]
  have hp1 : ∀ i, p i < 1 := by intro i; change nullBit γ < 1; unfold nullBit; linarith [hγ.2]
  have E := finite_binary_likelihood_product_le p q r hp hp1
    (fun i => (binary_profile_term_le hγ x y i.1).1)
  refine E.trans (Real.exp_le_exp.mpr ?_)
  change (∑ i : I, G i.1) ≤ (2*γ^2)*U*(∑ z, V z)
  have A : (∑ i : I, G i.1) = ∑ z, (n z:ℝ)*G z := by
    change (∑ i : (z : Fin m → Fin 4) × Fin (n z), G i.1) = _
    rw [Fintype.sum_sigma]
    simp [nsmul_eq_mul]
  rw [A,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have B : G z ≤ (2*γ^2)*V z := (binary_profile_term_le hγ x y z).2
  have C : 0 ≤ (2*γ^2)*V z := by
    dsimp [V]
    exact mul_nonneg (by positivity) (mul_nonneg (decay_nonneg _) (decay_nonneg _))
  calc
    _ ≤ (n z:ℝ)*((2*γ^2)*V z) := mul_le_mul_of_nonneg_left B (by positivity)
    _ ≤ U*((2*γ^2)*V z) := mul_le_mul_of_nonneg_right (hU z) C
    _ = _ := by ring

end MetricMinTest
end
section
open Set
open scoped BigOperators
set_option autoImplicit false
namespace MetricMinTest

theorem level_attained {m : ℕ} (x : Fin m → Fin 4) {t : ℕ} (ht : t ≤ m) :
    ∃ y, lev x y=t := by
  cases t with
  | zero => exact ⟨x,lev_self_exact x⟩
  | succ k =>
    have H := consecutive_shell_card x ht
    have Hpos : 0 < (levelBall x (k+1) \ levelBall x k).card := by rw [H]; positivity
    obtain ⟨y,hy⟩ := Finset.card_pos.mp Hpos
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.1 hy
    rw [mem_levelBall] at ha hb
    refine ⟨y,?_⟩
    rw [lev_symm_exact x y]
    omega

theorem sorted_critical_distances {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (x : Fin m → Fin 4) :
    (((Finset.univ.image (fun i => dm m γ x i)).filter (· < γ)).sort (· ≤ ·)) =
      (List.range (m+1)).map (criticalDistance γ) := by
  classical
  let e : ℕ ↪ ℝ := ⟨criticalDistance γ,(criticalDistance_strictMono hγ).injective⟩
  have E : ((Finset.univ.image (fun i => dm m γ x i)).filter (· < γ)) =
      (Finset.range (m+1)).map e := by
    ext d
    constructor
    · intro hd
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hd).1
      apply Finset.mem_map.mpr
      exact ⟨lev x y,Finset.mem_range.mpr (Nat.lt_succ_of_le (lev_le_depth _ _)),(dm_criticalDistance m γ x y).symm⟩
    · intro hd
      obtain ⟨t,ht,htd⟩ := Finset.mem_map.mp hd
      obtain ⟨y,hy⟩ := level_attained x (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
      have K : dm m γ x y=d := by rw [dm_criticalDistance,hy]; exact htd
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y,Finset.mem_univ _,K⟩,
        K ▸ dm_below_margin hγ x y⟩
  rw [E,←Finset.map_sort e (Finset.range (m+1)) (· ≤ ·) (· ≤ ·)
    (fun a _ b _ => (criticalDistance_strictMono hγ).le_iff_le.symm),Finset.sort_range]
  rfl

theorem criticalDist_gap (γ : ℝ) (t : ℕ) :
    γ-criticalDistance γ t = γ*decay t := by
  unfold criticalDistance geomProfile decay
  rw [sub_sub_cancel]
  change γ * (4:ℝ)^(-((1/2:ℝ)*(t:ℝ))) = _
  rw [Real.rpow_neg (by norm_num : 0 ≤ (4:ℝ)),Real.rpow_mul (by norm_num : 0 ≤ (4:ℝ))]
  have E : (4:ℝ)^(1/2:ℝ) = 2 := by rw [←Real.sqrt_eq_rpow]; norm_num
  rw [E,Real.rpow_natCast]

noncomputable def gaps (γ : ℝ) : ℕ → List ℝ
  | 0 => [0]
  | n+1 => γ :: gaps (γ/2) n

theorem mapped_decay_gaps (γ : ℝ) (n : ℕ) :
    (List.range n).map (fun i => γ * decay i) ++ [0] = gaps γ n := by
  induction n generalizing γ with
  | zero => simp [gaps]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.cons_append,gaps,←ih]
    simp only [decay,pow_zero,inv_one,mul_one]
    apply congrArg (fun l : List ℝ => γ :: (l ++ [0]))
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,Nat.succ_eq_add_one,pow_succ]
    field_simp [show (2:ℝ)^i ≠ 0 by positivity] <;> ring

noncomputable def zippedGapSum (l : List ℝ) : ℝ :=
  (List.zipWith (fun a a' => 1-a'^2/a^2) l l.tail).sum

theorem zippedGapSum_positive (γ : ℝ) (hγ : 0 < γ) (m : ℕ) :
    zippedGapSum (gaps γ (m+1)) = 1+3*(m:ℝ)/4 := by
  induction m generalizing γ with
  | zero => simp [zippedGapSum,gaps]
  | succ m ih =>
    have A : zippedGapSum (gaps γ (m+1+1)) =
        (1-(γ/2)^2/γ^2) + zippedGapSum (gaps (γ/2) (m+1)) := by
      conv_lhs => unfold zippedGapSum gaps
      rfl
    rw [A,ih _ (by positivity)]
    push_cast
    field_simp [hγ.ne'] <;> ring

theorem critical_centerProfile {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (x : Fin m → Fin 4) :
    centerProfile (dm m γ) γ x = 1+3*(m:ℝ)/4 := by
  unfold centerProfile
  rw [sorted_critical_distances hγ x]
  change zippedGapSum (((List.range (m+1)).map (criticalDistance γ)).map (fun r => γ-r) ++ [0]) = _
  rw [List.map_map]
  simp_rw [Function.comp_def,criticalDist_gap]
  rw [mapped_decay_gaps]
  exact zippedGapSum_positive γ hγ m

theorem critical_distProfile {m : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    distProfile (dm m γ) γ = 1+3*(m:ℝ)/4 := by
  unfold distProfile
  simp_rw [critical_centerProfile hγ]
  simp

end MetricMinTest
end

section
open Set
open scoped BigOperators
set_option autoImplicit false
open MetricMinTest

theorem solution :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, 0 < γ →
      IsUltrametric (dm m γ) ∧
      certWorkload (dm m γ) γ = (4 : ℝ) ^ m / γ ^ 2 ∧
      infoWorkload (dm m γ) γ = (4 : ℝ) ^ m / (γ ^ 2 * (1 + 3 * (m : ℝ) / 4)) ∧
      distProfile (dm m γ) γ = certWorkload (dm m γ) γ / infoWorkload (dm m γ) γ ∧
      certWorkload (dm m γ) γ / infoWorkload (dm m γ) γ = 1 + 3 / 8 * Real.logb 2 ((4 : ℝ) ^ m) ∧
      c * (1 + Real.log (γ ^ 2 * infoWorkload (dm m γ) γ)) ≤ distProfile (dm m γ) γ ∧
      distProfile (dm m γ) γ ≤ C * (1 + Real.log (γ ^ 2 * infoWorkload (dm m γ) γ)) ∧
      certWorkloadInt (dm m γ) γ = certWorkload (dm m γ) γ ∧
      ((∃ q : ℚ, (q : ℝ) = γ) → ∀ x y, ∃ q : ℚ, (q : ℝ) = dm m γ x y) := by
  let c : ℝ := (3/4)/(1+Real.log 4)
  let C : ℝ := 1+1/Real.log 2
  have lp : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have l4p : 0 < Real.log (4:ℝ) := Real.log_pos (by norm_num)
  have cp : 0 < c := by unfold c; positivity
  have Cp : 0 < C := by unfold C; positivity
  refine ⟨c,C,cp,Cp,?_⟩
  intro m hm γ hγ
  let T : ℝ := 1+3*(m:ℝ)/4
  have Tp : 0 < T := by dsimp [T]; positivity
  have T1 : 1 ≤ T := by
    dsimp [T]
    have H : 0 ≤ (m:ℝ) := by positivity
    linarith
  have T2 : T ≤ (2:ℝ)^m := by
    clear hm Tp T1
    unfold T
    induction m with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      push_cast
      have K : 0 ≤ (k:ℝ) := by positivity
      linarith
  have H := info_critical_exact (m := m) hγ
  have F := (critical_cert_optima (m := m) hγ).1
  have D := critical_distProfile (m := m) hγ
  have Eq : certWorkload (dm m γ) γ / infoWorkload (dm m γ) γ = T := by
    rw [F,H]
    change ((4:ℝ)^m/γ^2)/((4:ℝ)^m/(γ^2*T))=T
    field_simp [hγ.ne',Tp.ne',show (4:ℝ)^m ≠ 0 by positivity]
  have Eq2 : γ^2*infoWorkload (dm m γ) γ = (4:ℝ)^m/T := by
    rw [H]
    change γ^2*((4:ℝ)^m/(γ^2*T))=(4:ℝ)^m/T
    field_simp [hγ.ne',Tp.ne']
  have lg4 : Real.log (4:ℝ) = 2*Real.log 2 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]
    norm_num
  have ratio : T = 1+3/8*Real.logb 2 ((4:ℝ)^m) := by
    unfold Real.logb T
    rw [Real.log_pow,lg4]
    field_simp [lp.ne'] <;> ring
  have Llo : (m:ℝ)*Real.log 2 ≤ Real.log (γ^2*infoWorkload (dm m γ) γ) := by
    rw [Eq2,←Real.log_pow]
    apply Real.log_le_log (by positivity)
    apply (le_div_iff₀ Tp).2
    have H := mul_le_mul_of_nonneg_left T2 (show 0 ≤ (2:ℝ)^m by positivity)
    simpa only [← mul_pow,show (2:ℝ)*2=4 by norm_num] using H
  have Lhi : Real.log (γ^2*infoWorkload (dm m γ) γ) ≤ (m:ℝ)*Real.log 4 := by
    rw [Eq2,←Real.log_pow]
    exact Real.log_le_log (by positivity) (div_le_self (by positivity) T1)
  have lo : c*(1+Real.log (γ^2*infoWorkload (dm m γ) γ)) ≤ T := by
    calc
      _ ≤ c*(1+(m:ℝ)*Real.log 4) :=
        mul_le_mul_of_nonneg_left (add_le_add_right Lhi _) cp.le
      _ ≤ c*((1+(m:ℝ))*(1+Real.log 4)) := by
        apply mul_le_mul_of_nonneg_left _ cp.le
        have K : 0 ≤ (m:ℝ) := by positivity
        nlinarith
      _ = (3/4)*(1+(m:ℝ)) := by
        unfold c
        field_simp [show 1+Real.log (4:ℝ) ≠ 0 by positivity] <;> ring
      _ ≤ _ := by dsimp [T]; linarith
  have hi : T ≤ C*(1+Real.log (γ^2*infoWorkload (dm m γ) γ)) := by
    have E : C*Real.log 2 = Real.log 2+1 := by unfold C; field_simp [lp.ne']
    have C1 : 1 ≤ C := by
      unfold C
      have X : 0 < (1:ℝ)/Real.log 2 := by positivity
      linarith
    have Mp : 0 ≤ (m:ℝ) := by positivity
    calc
      T ≤ C*(1+(m:ℝ)*Real.log 2) := by
        rw [mul_add,mul_one,←mul_left_comm (m:ℝ),E]
        dsimp [T]
        have X := mul_nonneg Mp lp.le
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right Llo _) Cp.le
  refine ⟨dm_ultrametric hγ,F,H,?_,Eq.trans ratio,?_,?_,(critical_cert_optima hγ).2.trans F.symm,?_⟩
  · rw [Eq]; exact D
  · rw [D]; exact lo
  · rw [D]; exact hi
  · rintro ⟨q,hq⟩ x y
    refine ⟨q-q/2^lev x y,?_⟩
    push_cast
    rw [hq]
    have K := critical_gap_decay γ x y
    dsimp [decay] at K
    rw [div_eq_mul_inv]
    linarith

end
