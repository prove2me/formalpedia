-- Prove2me | solution 1 for CausalFailureRank.eq_1_rank_recursion
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T14:36:06.823489+00:00
-- url     : https://prove2.me/submissions/d5d6ddd2-b4d3-45fc-a803-f16a36a1920b

import Definitions.hex_80.hex_2c.Def_CausalFailureRank_coefficient
import Mathlib.Data.Finset.Card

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
open CausalFailureRank
open scoped ENNReal
set_option autoImplicit false
variable {N q : ℕ}
theorem solution (I : Instance N q) :
    (∀ (i : ℕ) (R : Finset (Fin q)) (k : ℕ), (k : ℕ∞) < rank I i R ↔ Handles I.S i R k) ∧
    (∀ (i : ℕ) (R : Finset (Fin q)), N ≤ i → rank I i R = ⊤) ∧
    ∀ (i : Fin N) (R : Finset (Fin q)),
      rank I i.val R = min (rank I (i.val + 1) R) (1 + db I i R) ∧
      db I i R ≤ rank I (i.val + 1) R := by
  exact ⟨rank_above_iff I.S,gameRank_at_end I.S,fun i R =>
    ⟨gameRank_rec I.S i R,gameBadRank_le I.S i R⟩⟩
end
