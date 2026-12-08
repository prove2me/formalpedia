-- Prove2me | solution 1 for CausalFailureRank.eq_22
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T14:49:33.032484+00:00
-- url     : https://prove2.me/submissions/75531413-80cc-4fd5-9d82-0d1b59a93b13

import Definitions.hex_80.hex_2c.Def_CausalFailureRank_coefficient
import Definitions.hex_3b.hex_53.Def_CausalFailureRank_refController
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Asymptotics.Lemmas

section
open Set
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

def errSet (e : ℕ → Bool) (i : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N => i ≤ j.val ∧ e j.val = true

theorem errSet_mem (e : ℕ → Bool) (i : ℕ) (j : Fin N) :
    j ∈ errSet (N:=N) e i ↔ i ≤ j.val ∧ e j.val = true := by simp [errSet]

theorem errSet_step (e : ℕ → Bool) (i : Fin N) :
    errSet e i.val = if e i.val then insert i (errSet e (i.val+1)) else errSet e (i.val+1) := by
  ext j
  by_cases h : e i.val = true
  · rw [if_pos h,Finset.mem_insert,errSet_mem,errSet_mem]
    by_cases hj : j.val = i.val
    · have E : j = i := Fin.ext hj
      subst j
      simp [h]
    · have E : j ≠ i := fun E => hj (congrArg Fin.val E)
      have HH : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
      simp only [E,false_or,HH]
  · rw [if_neg h,errSet_mem,errSet_mem]
    by_cases hj : j.val = i.val
    · simp [hj,h]
    · have HH : i.val ≤ j.val ↔ i.val+1 ≤ j.val := by omega
      rw [HH]

theorem errSet_card_step (e : ℕ → Bool) (i : Fin N) :
    (errSet (N:=N) e i.val).card = (errSet (N:=N) e (i.val+1)).card + if e i.val then 1 else 0 := by
  rw [errSet_step]
  split <;> rename_i H
  · rw [Finset.card_insert_of_notMem]
    simp [errSet_mem]
  · simp

theorem declPrefix_here (e : ℕ → Bool) (i : ℕ) : declPrefix e i i = [e i] := by
  simp [declPrefix,List.range_succ_eq_map]

theorem declPrefix_step (e : ℕ → Bool) (i j : ℕ) (h : i+1 ≤ j) :
    declPrefix e i j = e i :: declPrefix e (i+1) j := by
  have E : j-i+1 = (j-(i+1)+1)+1 := by omega
  rw [declPrefix,E,List.range_succ_eq_map,List.map_cons,List.map_map]
  unfold declPrefix
  simp only [Nat.add_zero]
  congr 1
  apply List.map_inj_left.mpr
  intro t _
  apply congrArg e
  omega

theorem change_bit_after {e : ℕ → Bool} (i : ℕ) (b : Bool) (j : ℕ) (h : i+1 ≤ j) :
    Function.update e i b j = e j := Function.update_of_ne (by omega) _ _

theorem current_bit (e : ℕ → Bool) (i : ℕ) (b : Bool) :
    Function.update e i b i = b := Function.update_self i b e

theorem updated_suffix_err (e : ℕ → Bool) (i : ℕ) (b : Bool) :
    errSet (N:=N) (Function.update e i b) (i+1) = errSet e (i+1) := by
  ext j
  simp only [errSet_mem]
  constructor <;> rintro ⟨H,E⟩ <;> exact ⟨H,by simpa only [change_bit_after i b _ H] using E⟩

theorem updated_suffix_prefix (e : ℕ → Bool) (i j : ℕ) (b : Bool) :
    declPrefix (Function.update e i b) (i+1) j = declPrefix e (i+1) j := by
  unfold declPrefix
  apply List.map_inj_left.mpr
  intro t _
  exact change_bit_after i b _ (by omega)

theorem handles_rec_mono (S : Fin N → Finset (Fin q)) (i : ℕ) {R R' : Finset (Fin q)}
    (hr : R ⊆ R') {k k' : ℕ} (hk : k' ≤ k) :
    Handles S i R k → Handles S i R' k' := by
  rintro ⟨σ,H⟩
  refine ⟨σ,fun e he j hj hj' => ?_⟩
  obtain ⟨r,h1,h2,h3,h4⟩ := H e (he.trans hk) j hj hj'
  exact ⟨r,h1,h2,hr h3,h4⟩

theorem handles_zero (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) :
    Handles S i R 0 := by
  refine ⟨fun _ => none,fun e he j hj hj' => ?_⟩
  have h0 : (errSet (N:=N) e i).card = 0 := Nat.eq_zero_of_le_zero he
  have H := (Finset.card_eq_zero.mp h0)
  have ht := (errSet_mem e i j).mpr ⟨hj,hj'⟩
  rw [H] at ht
  simpa using ht

theorem handles_past (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) (k : ℕ)
    (hi : N ≤ i) : Handles S i R k := by
  refine ⟨fun _ => none,fun e he j hj hj' => ?_⟩
  omega

end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem changed_prefix_prepends (e : ℕ → Bool) (i j : ℕ) (b : Bool) (h : i+1 ≤ j) :
    declPrefix (Function.update e i b) i j = b :: declPrefix e (i+1) j := by
  rw [declPrefix_step _ _ _ h,updated_suffix_prefix,current_bit]

theorem one_error_now (i : Fin N) :
    (errSet (N:=N) (fun j => decide (j = i.val)) i.val).card = 1 := by
  have E : errSet (N:=N) (fun j => decide (j = i.val)) i.val = {i} := by
    ext j
    simp only [errSet_mem,decide_eq_true_eq,Finset.mem_singleton]
    constructor
    · exact fun h => Fin.ext h.2
    · rintro rfl
      simp
  rw [E,Finset.card_singleton]

theorem handles_step_skip (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ) :
    Handles S i.val R k → Handles S (i.val+1) R k := by
  rintro ⟨σ,H⟩
  refine ⟨fun ys => σ (false::ys),fun e he j hj hj' => ?_⟩
  change (errSet (N:=N) e (i.val+1)).card ≤ k at he
  let f := Function.update e i.val false
  have Hf : (errSet (N:=N) f i.val).card ≤ k := by
    dsimp only [f]
    rw [errSet_card_step _ i,updated_suffix_err,current_bit]
    simpa using he
  have F : f j.val = true := (change_bit_after i.val false j.val hj).trans hj'
  obtain ⟨r,h1,h2,h3,h4⟩ := H f Hf j (by omega) F
  refine ⟨r,?_,h2,h3,fun j' hj1 hj2 hj3 => ?_⟩
  · change σ (false :: declPrefix e (i.val+1) j.val) = some r
    rw [← changed_prefix_prepends e i.val j.val false hj]
    exact h1
  · change σ (false :: declPrefix e (i.val+1) j'.val) ≠ some r
    rw [← changed_prefix_prepends e i.val j'.val false hj1]
    exact h4 j' (by omega) hj2 ((change_bit_after i.val false j'.val hj1).trans hj3)

theorem handles_step_use (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ) :
    Handles S i.val R (k+1) →
      ∃ r ∈ S i ∩ R, Handles S (i.val+1) (R.erase r) k := by
  rintro ⟨σ,H⟩
  let now (j : ℕ) := decide (j = i.val)
  have hc : (errSet (N:=N) now i.val).card ≤ k+1 := by rw [one_error_now i]; omega
  obtain ⟨r,hr,hSi,hRi,_⟩ := H now hc i le_rfl (by simp [now])
  have hr' : σ [true] = some r := by simpa [declPrefix_here,now] using hr
  refine ⟨r,Finset.mem_inter.mpr ⟨hSi,hRi⟩,fun ys => σ (true::ys),fun e he j hj hj' => ?_⟩
  change (errSet (N:=N) e (i.val+1)).card ≤ k at he
  let f := Function.update e i.val true
  have Hf : (errSet (N:=N) f i.val).card ≤ k+1 := by
    dsimp only [f]
    rw [errSet_card_step _ i,updated_suffix_err,current_bit]
    simpa using Nat.add_le_add_right he 1
  have F : f j.val = true := (change_bit_after i.val true j.val hj).trans hj'
  obtain ⟨s,h1,h2,h3,h4⟩ := H f Hf j (by omega) F
  have HC : σ (declPrefix f i.val i.val) = some r := by
    simpa only [f,declPrefix_here,current_bit] using hr'
  have hb : s ≠ r := by
    intro ht
    exact h4 i le_rfl (by omega) (current_bit _ _ _) (HC.trans (congrArg some ht).symm)
  refine ⟨s,?_,h2,Finset.mem_erase.mpr ⟨hb,h3⟩,fun j' hj1 hj2 hj3 => ?_⟩
  · change σ (true :: declPrefix e (i.val+1) j.val) = some s
    rw [← changed_prefix_prepends e i.val j.val true hj]
    exact h1
  · change σ (true :: declPrefix e (i.val+1) j'.val) ≠ some s
    rw [← changed_prefix_prepends e i.val j'.val true hj1]
    exact h4 j' (by omega) hj2 ((change_bit_after i.val true j'.val hj1).trans hj3)

end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem declPrefix_ne_nil (e : ℕ → Bool) (i j : ℕ) : declPrefix e i j ≠ [] := by
  intro h
  have H := congrArg List.length h
  simpa [declPrefix] using H

def combineAllocator {q : ℕ} (a b : List Bool → Option (Fin q)) (r : Fin q) : List Bool → Option (Fin q)
  | [] => none
  | false::ys => a ys
  | true::ys => if ys = [] then some r else b ys

theorem handles_step_join (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ)
    (h0 : Handles S (i.val+1) R (k+1)) (h1 : ∃ r ∈ S i ∩ R, Handles S (i.val+1) (R.erase r) k) :
    Handles S i.val R (k+1) := by
  obtain ⟨σ0,H0⟩ := h0
  obtain ⟨r,hr,σ1,H1⟩ := h1
  obtain ⟨hrS,hrR⟩ := Finset.mem_inter.mp hr
  let σ := combineAllocator σ0 σ1 r
  refine ⟨σ,fun e he j hj hj' => ?_⟩
  have hec := errSet_card_step e i
  have HE : (errSet (N:=N) e i.val).card ≤ k+1 := he
  rw [hec] at HE
  cases h : e i.val
  · have hb : (errSet (N:=N) e (i.val+1)).card ≤ k+1 := by simpa [h] using HE
    have HJ : i.val+1 ≤ j.val := by
      by_contra hb
      have hh : j.val = i.val := by omega
      rw [hh,h] at hj'
      contradiction
    obtain ⟨s,a,b,c,d⟩ := H0 e hb j HJ hj'
    refine ⟨s,?_,b,c,fun j' hk1 hk2 hk3 => ?_⟩
    · rw [declPrefix_step _ _ _ HJ,h]
      exact a
    · have hJ' : i.val+1 ≤ j'.val := by
        by_contra hb
        have hh : j'.val = i.val := by omega
        rw [hh,h] at hk3
        contradiction
      rw [declPrefix_step _ _ _ hJ',h]
      exact d j' hJ' hk2 hk3
  · by_cases s : j.val = i.val
    · have sa : j = i := Fin.ext s
      subst j
      refine ⟨r,?_,hrS,hrR,fun j' hk1 hk2 _ => ?_⟩
      · rw [declPrefix_here,h]
        rfl
      · omega
    · have HJ : i.val+1 ≤ j.val := by omega
      have hb : (errSet (N:=N) e (i.val+1)).card ≤ k := by
        simp only [h,if_true] at HE
        omega
      obtain ⟨s,a,b,c,d⟩ := H1 e hb j HJ hj'
      obtain ⟨hNe,hMem⟩ := Finset.mem_erase.mp c
      refine ⟨s,?_,b,hMem,fun j' hk1 hk2 hk3 => ?_⟩
      · rw [declPrefix_step _ _ _ HJ,h]
        simpa [σ,combineAllocator,declPrefix_ne_nil] using a
      · by_cases t : j'.val = i.val
        · rw [t,declPrefix_here,h]
          simp [σ,combineAllocator,hNe.symm]
        · have HJ' : i.val+1 ≤ j'.val := by omega
          rw [declPrefix_step _ _ _ HJ',h]
          simpa [σ,combineAllocator,declPrefix_ne_nil] using d j' HJ' hk2 hk3

theorem handles_step_iff (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) (k : ℕ) :
    Handles S i.val R (k+1) ↔
      Handles S (i.val+1) R (k+1) ∧ ∃ r ∈ S i ∩ R, Handles S (i.val+1) (R.erase r) k :=
  ⟨fun h => ⟨handles_step_skip S i R (k+1) h,handles_step_use S i R k h⟩,
    fun ⟨ha,hb⟩ => handles_step_join S i R k ha hb⟩

end CausalFailureRank
end

section
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem rank_above_iff (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) (k : ℕ) :
    (k : ℕ∞) < gameRank S i R ↔ Handles S i R k := by
  constructor
  · intro h
    by_contra hn
    have H : gameRank S i R ≤ (k:ℕ∞) :=
      (iInf_le _ k).trans (iInf_le _ hn)
    exact (not_le_of_gt h) H
  · intro H
    rw [← ENat.natCast_add_one_le_iff]
    apply le_iInf
    intro m
    apply le_iInf
    intro hn
    have lt : k < m := by
      by_contra hn'
      exact hn (handles_rec_mono S i (fun _ h => h) (le_of_not_gt hn') H)
    exact_mod_cast Nat.succ_le_iff.mpr lt

theorem gameRank_at_end (S : Fin N → Finset (Fin q)) (i : ℕ) (R : Finset (Fin q)) (h : N ≤ i) :
    gameRank S i R = ⊤ := by
  apply eq_top_iff.mpr
  rw [← ENat.iSup_natCast]
  exact iSup_le (fun k => ((rank_above_iff S i R k).mpr (handles_past S i R k h)).le)

theorem enat_le_by_threshold (a b : ℕ∞) (h : ∀ k : ℕ, (k : ℕ∞) < a → (k : ℕ∞) < b) : a ≤ b := by
  by_contra hn
  have H := lt_of_not_ge hn
  have hb : b ≠ ⊤ := ne_top_of_lt H
  have E := ENat.natCast_toNat hb
  have J := h b.toNat (by simpa only [E] using H)
  exact lt_irrefl b (by simpa only [E] using J)

theorem gameRank_mono_set (S : Fin N → Finset (Fin q)) (i : ℕ) {R R' : Finset (Fin q)} (h : R ⊆ R') :
    gameRank S i R ≤ gameRank S i R' := by
  apply enat_le_by_threshold
  intro k H
  exact (rank_above_iff S i R' k).mpr (handles_rec_mono S i h le_rfl ((rank_above_iff S i R k).mp H))

theorem gameBadRank_le (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) :
    gameBadRank S i R ≤ gameRank S (i.val+1) R := by
  exact Finset.sup_le (fun r _ => gameRank_mono_set S _ (Finset.erase_subset _ _))

theorem gameRank_rec (S : Fin N → Finset (Fin q)) (i : Fin N) (R : Finset (Fin q)) :
    gameRank S i.val R = min (gameRank S (i.val+1) R) (1+gameBadRank S i R) := by
  have H (k : ℕ) : (k : ℕ∞) < gameRank S i.val R ↔
      (k : ℕ∞) < min (gameRank S (i.val+1) R) (1+gameBadRank S i R) := by
    rw [rank_above_iff,lt_min_iff,rank_above_iff]
    cases k with
    | zero =>
      have A : Handles S i.val R 0 := handles_zero S i.val R
      have B : Handles S (i.val+1) R 0 := handles_zero S (i.val+1) R
      have C : ((0:ℕ) : ℕ∞) < 1+gameBadRank S i R := lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_right bot_le)
      simp [A,B,C]
    | succ k =>
      rw [handles_step_iff]
      have E : (↑(k+1) : ℕ∞) < 1+gameBadRank S i R ↔ (k : ℕ∞) < gameBadRank S i R := by
        rw [ENat.natCast_add]
        change (k:ℕ∞)+1 < 1+gameBadRank S i R ↔ _
        rw [add_comm (k:ℕ∞) 1]
        exact ENat.add_lt_add_iff_left (by simp)
      rw [E,gameBadRank,Finset.lt_sup_iff]
      simp_rw [rank_above_iff]
  exact le_antisymm (enat_le_by_threshold _ _ (fun k => (H k).mp))
    (enat_le_by_threshold _ _ (fun k => (H k).mpr))

end CausalFailureRank
end

section
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem rk_mass_pos (I : Instance N q) (i : Fin N) (x : Bool) (y : I.α i) :
    0 < (I.P i x y).toReal := by
  exact ENNReal.toReal_pos (I.P_support i x y) ((I.P i x).apply_ne_top y)

theorem rk_mass_sum (I : Instance N q) (i : Fin N) (x : Bool) :
    (∑ y, (I.P i x y).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun y _ => (I.P i x).apply_ne_top y)]
  have E : (∑ y : I.α i, I.P i x y) = 1 := by
    calc
      _ = ∑' y : I.α i, I.P i x y := (tsum_fintype (f := fun y : I.α i => I.P i x y)).symm
      _ = 1 := (I.P i x).tsum_coe
  rw [E, ENNReal.toReal_one]

theorem rk_KL_positive (I : Instance N q) (i : Fin N) (x : Bool) : 0 < D I i x := by
  let p (y : I.α i) := (I.P i x y).toReal
  let r (y : I.α i) := (I.P i (!x) y).toReal
  have hp (y) : 0 < p y := rk_mass_pos I i x y
  have hr (y) : 0 < r y := rk_mass_pos I i (!x) y
  have hdiv (y) : 0 < r y / p y := div_pos (hr y) (hp y)
  have pdiff : ∃ y, r y ≠ p y := by
    by_contra h
    push_neg at h
    have H : I.P i (!x) = I.P i x := by
      ext y
      exact (ENNReal.toReal_eq_toReal_iff' ((I.P i (!x)).apply_ne_top y) ((I.P i x).apply_ne_top y)).mp (h y)
    cases x
    · exact I.P_ne i H.symm
    · exact I.P_ne i H
  obtain ⟨y,hy⟩ := pdiff
  have hd : r y / p y ≠ 1 := by
    intro he
    exact hy (by linarith [(div_eq_iff (hp y).ne').1 he])
  have hs : (∑ y, p y * Real.log (r y/p y)) < ∑ y, (r y-p y) := by
    apply Finset.sum_lt_sum
    · intro z hz
      have E := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hdiv z)) (hp z).le
      simpa only [mul_sub,mul_one,mul_div_cancel₀ _ (hp z).ne'] using E
    · refine ⟨y,Finset.mem_univ _,?_⟩
      have E := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (hdiv y) hd) (hp y)
      simpa only [mul_sub,mul_one,mul_div_cancel₀ _ (hp y).ne'] using E
  have h0 : (∑ y, (r y - p y)) = 0 := by
    rw [Finset.sum_sub_distrib,rk_mass_sum I i (!x),rk_mass_sum I i x,sub_self]
  rw [h0] at hs
  unfold D
  change 0 < ∑ y, p y * Real.log (p y/r y)
  simp_rw [show ∀ z, p z/r z = (r z/p z)⁻¹ from fun z => by field_simp, Real.log_inv,mul_neg,Finset.sum_neg_distrib]
  linarith

theorem rk_A_pos (I : Instance N q) (i : Fin N) : 0 < A I i := by
  unfold A
  exact mul_pos (I.c_pos i) (add_pos (div_pos (I.prior_pos i) (rk_KL_positive I i true))
    (div_pos (sub_pos.mpr (I.prior_lt_one i)) (rk_KL_positive I i false)))
end CausalFailureRank
end

section
open scoped ENNReal Classical BigOperators
set_option autoImplicit false
namespace CausalFailureRank
variable {N q : ℕ}

theorem rank_stage_le_next (I : Instance N q) (R : Finset (Fin q)) (i : ℕ) :
    rank I i R ≤ rank I (i+1) R := by
  by_cases h : i < N
  · have H := gameRank_rec I.S ⟨i,h⟩ R
    change rank I i R = min (rank I (i+1) R) (1+db I ⟨i,h⟩ R) at H
    rw [H]
    exact min_le_left _ _
  · rw [show rank I (i+1) R = ⊤ from gameRank_at_end I.S (i+1) R (by omega)]
    exact le_top

theorem rank_stage_mono (I : Instance N q) (R : Finset (Fin q)) :
    Monotone fun i => rank I i R :=
  monotone_nat_of_le_succ (rank_stage_le_next I R)

theorem rank_le_bad_add (I : Instance N q) (R : Finset (Fin q)) (j : Fin N) :
    rank I j.val R ≤ db I j R+1 := by
  have H := gameRank_rec I.S j R
  change rank I j.val R = min _ _ at H
  rw [H]
  simpa [add_comm,db] using
    (min_le_right (gameRank I.S (j.val+1) R) (1+gameBadRank I.S j R))

theorem C_at_step (I : Instance N q) (R : Finset (Fin q)) (i : Fin N) (hn : rank I i.val R ≠ ⊤) :
    C I i.val R =
      (if rank I (i.val+1) R = rank I i.val R then C I (i.val+1) R else 0) +
      (if db I i R+1 = rank I i.val R then A I i else 0) := by
  rw [C.eq_def,dif_pos i.isLt,if_neg hn]

theorem finite_rank_is_stage (I : Instance N q) (R : Finset (Fin q)) (i : ℕ) {d : ℕ}
    (hn : rank I i R = d) : i < N := by
  by_contra hl
  have H : rank I i R = ⊤ := gameRank_at_end I.S i R (Nat.le_of_not_gt hl)
  exact ENat.natCast_ne_top d (hn.symm.trans H)

theorem C_positive_of_finite (I : Instance N q) (R : Finset (Fin q)) (i : ℕ) (d : ℕ)
    (hn : rank I i R = d) : 0 < C I i R := by
  have hi := finite_rank_is_stage I R i hn
  let j : Fin N := ⟨i,hi⟩
  have hnot : rank I i R ≠ ⊤ := hn ▸ ENat.natCast_ne_top d
  rw [C_at_step I R j hnot]
  by_cases H : rank I (i+1) R = rank I i R
  · rw [if_pos H]
    have K := C_positive_of_finite I R (i+1) d (H.trans hn)
    have h0 : 0 ≤ (if db I j R+1 = rank I i R then A I j else 0) := by
      split
      · exact (rk_A_pos I j).le
      · exact le_rfl
    linarith
  · have E : db I j R+1 = rank I i R := by
      have L := rank_stage_le_next I R i
      have H' : rank I i R < rank I (i+1) R := lt_of_le_of_ne L (Ne.symm H)
      have V : rank I i R = min (rank I (i+1) R) (db I j R+1) := by
        have RR := gameRank_rec I.S j R
        change rank I i R = min (rank I (i+1) R) (1+db I j R) at RR
        rw [add_comm (db I j R) 1]
        exact RR
      exact (min_eq_right_iff.mpr (by
        by_contra hf
        rw [min_eq_left (le_of_lt (lt_of_not_ge hf))] at V
        exact H V.symm)).symm.trans V.symm
    rw [if_neg H,if_pos E,zero_add]
    exact rk_A_pos I j
termination_by N-i
decreasing_by omega

end CausalFailureRank
end

section
open Filter Topology Asymptotics
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank

theorem iterLog_next (d : ℕ) (t : ℝ) : iterLog (d+1) t = Real.log (iterLog d t) := by
  simp [iterLog,Function.iterate_succ_apply']

theorem iterLog_atTop (d : ℕ) : Tendsto (iterLog d) atTop atTop := by
  induction d with
  | zero => exact tendsto_id
  | succ d ih =>
    change Tendsto (fun t => iterLog (d+1) t) atTop atTop
    simp_rw [iterLog_next]
    exact Real.tendsto_log_atTop.comp ih

theorem iterLog_eventually_pos (d : ℕ) : ∀ᶠ t : ℝ in atTop, 0 < iterLog d t :=
  (iterLog_atTop d).eventually_gt_atTop 0

theorem iterLog_step_ratio (d : ℕ) :
    Tendsto (fun t => iterLog (d+1) t/iterLog d t) atTop (𝓝 0) := by
  have H := (isLittleO_iff_tendsto' (f := Real.log) (g := fun t : ℝ => t)
    (Filter.Eventually.of_forall fun x hx => by simp [hx])).mp Real.isLittleO_log_id_atTop
  simpa only [Function.comp_def,iterLog_next] using H.comp (iterLog_atTop d)

theorem iterLog_ratio_zero {k d : ℕ} (H : k < d) :
    Tendsto (fun t => iterLog d t/iterLog k t) atTop (𝓝 0) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : k=d
    · subst k
      exact iterLog_step_ratio d
    · have hlt : k < d := by omega
      have W := (iterLog_step_ratio d).mul (ih hlt)
      rw [zero_mul] at W
      apply W.congr'
      filter_upwards [iterLog_eventually_pos d] with t hp
      field_simp [hp.ne']

def Scaled (f : ℝ → ℝ) (d : ℕ) (a : ℝ) : Prop :=
  Tendsto (fun t => f t/iterLog d t) atTop (𝓝 a)

theorem scaled_scale_zero {f : ℝ → ℝ} {a : ℝ} {k d : ℕ} (H : Scaled f d a) (h : k < d) :
    Scaled f k 0 := by
  have E := H.mul (iterLog_ratio_zero h)
  rw [mul_zero] at E
  apply E.congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  field_simp [hp.ne']

theorem scaled_add {f g : ℝ → ℝ} {a b : ℝ} {d : ℕ} (H : Scaled f d a) (K : Scaled g d b) :
    Scaled (fun t => f t+g t) d (a+b) := by
  simpa only [Scaled,add_div] using H.add K

theorem scaled_sub {f g : ℝ → ℝ} {a b : ℝ} {d : ℕ} (H : Scaled f d a) (K : Scaled g d b) :
    Scaled (fun t => f t-g t) d (a-b) := by
  simpa only [Scaled,sub_div] using H.sub K

theorem scaled_congr {f g : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (E : f =ᶠ[atTop] g) :
    Scaled g d a := by
  apply H.congr'
  filter_upwards [E] with t h
  simp [h]

theorem scaled_eventual_compare {f g : ℝ → ℝ} {a b : ℝ} {d : ℕ}
    (H : Scaled f d a) (K : Scaled g d b) (h : a < b) :
    ∀ᶠ t : ℝ in atTop, f t < g t := by
  filter_upwards [H.eventually_lt K h,iterLog_eventually_pos d] with t he hp
  exact (div_lt_div_iff_of_pos_right hp).mp he

theorem scaled_min {f g : ℝ → ℝ} {a b : ℝ} {d : ℕ} (H : Scaled f d a) (K : Scaled g d b) :
    Scaled (fun t => min (f t) (g t)) d (min a b) := by
  apply (H.min K).congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  exact ((strictMono_div_right_of_pos hp).monotone.map_min).symm

theorem scaled_zero_const (d : ℕ) : Scaled (fun _ => 0) d 0 := by
  unfold Scaled
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0))

theorem scaled_self (d : ℕ) : Scaled (iterLog d) d 1 := by
  apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  exact (div_self hp.ne').symm

theorem scaled_identity : Scaled (fun t => t) 0 1 := scaled_self 0

theorem scaled_tends_atTop {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (ha : 0 < a) :
    Tendsto f atTop atTop := by
  have E : Tendsto (fun t => (f t/iterLog d t)*iterLog d t) atTop atTop :=
    H.pos_mul_atTop ha (iterLog_atTop d)
  apply E.congr'
  filter_upwards [iterLog_eventually_pos d] with t hp
  exact div_mul_cancel₀ _ hp.ne'

theorem scaled_log {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (ha : 0 < a) :
    Scaled (fun t => Real.log (f t)) (d+1) 1 := by
  have P := (scaled_tends_atTop H ha).eventually_gt_atTop 0
  have M : Tendsto (fun t => Real.log (f t/iterLog d t)) atTop (𝓝 (Real.log a)) :=
    (Real.continuousAt_log ha.ne').tendsto.comp H
  have Z := M.div_atTop (iterLog_atTop (d+1))
  have C := (scaled_self (d+1)).add Z
  rw [add_zero] at C
  apply C.congr'
  filter_upwards [P,iterLog_eventually_pos d,iterLog_eventually_pos (d+1)] with t hf hd hs
  rw [Real.log_div hf.ne' hd.ne']
  change iterLog (d+1) t/iterLog (d+1) t +
      (Real.log (f t)-Real.log (iterLog d t))/iterLog (d+1) t =
      Real.log (f t)/iterLog (d+1) t
  rw [← add_div,iterLog_next]
  ring

end CausalFailureRank
end

section
open Filter Topology
open scoped ENNReal Classical
set_option autoImplicit false
namespace CausalFailureRank

theorem scaled_constant_zero (d : ℕ) (c : ℝ) :
    Scaled (fun _ => c) d 0 := tendsto_const_nhds.div_atTop (iterLog_atTop d)

theorem scaled_div_const {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a) (c : ℝ) :
    Scaled (fun t => f t/c) d (a/c) := by
  unfold Scaled
  simpa only [div_div,mul_comm c] using H.div_const c

theorem scaled_ceil {f : ℝ → ℝ} {a : ℝ} {d : ℕ} (H : Scaled f d a)
    (h : ∀ᶠ t : ℝ in atTop, 0 ≤ f t) :
    Scaled (fun t => (⌈f t⌉₊ : ℝ)) d a := by
  have B := scaled_add H (scaled_constant_zero d 1)
  rw [add_zero] at B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H B
  · filter_upwards [iterLog_eventually_pos d] with t ht
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) ht.le
  · filter_upwards [h,iterLog_eventually_pos d] with t hn ht
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hn).le ht.le

theorem B_scaled (j : ℕ) (h : 1 ≤ j) :
    Scaled (fun t => (B j (1/t):ℝ)) j (1/Real.log 2) := by
  obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
  induction k with
  | zero =>
    have H := scaled_div_const (scaled_self 1) (Real.log 2)
    have J := scaled_ceil H ((iterLog_eventually_pos 1).mono fun _ ht =>
      (div_pos ht (Real.log_pos (by norm_num))).le)
    apply scaled_congr J
    exact Eventually.of_forall fun t => by simp [B,iterLog,Real.logb]
  | succ k ih =>
    have K := scaled_add (scaled_constant_zero (k+1) 2) (ih (by omega))
    rw [zero_add] at K
    have H := scaled_log K (one_div_pos.mpr (Real.log_pos (by norm_num)))
    have V := scaled_div_const H (Real.log 2)
    have J := scaled_ceil V (Eventually.of_forall fun t =>
      div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (B (k+1) (1/t))])) (Real.log_pos (by norm_num)).le)
    apply scaled_congr J
    exact Eventually.of_forall fun t => by rfl

theorem pj_targets_atTop (j : ℕ) (h : 1 ≤ j) :
    (∃ K : ℝ, ∀ᶠ t : ℝ in atTop, |Real.log (1/pj j (1/t)) - iterLog (j+1) t| ≤ K) ∧
    ∃ K : ℝ, ∀ᶠ t : ℝ in atTop, |pj j (1/t)*iterLog j t| ≤ K := by
  let c := 4 * (1/Real.log 2)
  have hc : 0 < c := mul_pos (by norm_num) (one_div_pos.mpr (Real.log_pos (by norm_num)))
  have F := scaled_add (scaled_constant_zero j 1) (B_scaled j h)
  rw [zero_add] at F
  have H := F.const_mul 4
  have Y : Tendsto (fun t => (4*(1+(B j (1/t):ℝ)))/iterLog j t) atTop (𝓝 c) := by
    simpa only [mul_div_assoc] using H
  have P := (Real.continuousAt_log hc.ne').tendsto.comp Y
  have Q : Tendsto (fun t => pj j (1/t) * iterLog j t) atTop (𝓝 c⁻¹) := by
    apply (Y.inv₀ hc.ne').congr'
    exact Eventually.of_forall fun t => by simp [pj,div_eq_mul_inv,mul_comm]
  constructor
  · refine ⟨|Real.log c|+1,?_⟩
    have L := (tendsto_order.mp P.abs).2 _ (by linarith : |Real.log c| < |Real.log c|+1)
    filter_upwards [L,iterLog_eventually_pos j] with t ht hp
    have D : 0 < 4*(1+(B j (1/t):ℝ)) := by positivity
    change |Real.log (4*(1+(B j (1/t):ℝ))/iterLog j t)| < _ at ht
    rw [Real.log_div D.ne' hp.ne'] at ht
    rw [iterLog_next,show 1 / pj j (1/t) = 4*(1+(B j (1/t):ℝ)) by simp [pj]]
    exact ht.le
  · refine ⟨|c⁻¹|+1,?_⟩
    exact ((tendsto_order.mp Q.abs).2 _ (by linarith : |c⁻¹| < |c⁻¹|+1)).mono fun _ ht => ht.le

end CausalFailureRank
end

section
open Filter Topology MeasureTheory CausalFailureRank
open scoped ENNReal
set_option autoImplicit false
theorem solution (j : ℕ) (hj : 1 ≤ j) :
    (∃ K : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), |Real.log (1 / pj j r) - iterLog (j + 1) (1 / r)| ≤ K) ∧
    ∃ K : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), |pj j r * iterLog j (1 / r)| ≤ K := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := pj_targets_atTop j hj
  have H := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine ⟨⟨a,?_⟩,⟨b,?_⟩⟩
  · have K := H.eventually ha
    simpa [one_div] using K
  · have K := H.eventually hb
    simpa [one_div] using K
end
