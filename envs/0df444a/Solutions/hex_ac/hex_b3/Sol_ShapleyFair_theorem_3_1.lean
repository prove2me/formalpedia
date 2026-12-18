-- Prove2me | solution 1 for ShapleyFair.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:52:26.043482+00:00
-- url     : https://prove2.me/submissions/1b8d7aa5-e974-4328-9865-00ee9a1d3417

import Theorems.hex_cf.hex_c7.Thm_ShapleyFair_lemma_3_3
import Theorems.hex_91.hex_27.Thm_ShapleyFair_lemma_3_4

open ShapleyFair Finset
noncomputable section

private lemma selectMax {n m : ℕ} (I : Instance n m) (hI : IsConcaveInstance I) :
    ∃ X, IsWelfareSelection I X := by
  classical
  have one (S : Finset (Fin n)) : ∃ z, S.Nonempty → IsWelfareMaximizer I S z := by
    by_cases hs : S.Nonempty
    case neg => exact ⟨0,fun h => (hs h).elim⟩
    let K := Set.Icc (0 : Allocation n m) 1 ∩ {z | ∀ e, ∑ i ∈ S, z i e = 1}
    have compact : IsCompact K := by
      apply isCompact_Icc.inter_right
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun e => isClosed_eq (by fun_prop) continuous_const
    obtain ⟨a,ha⟩ := hs
    have ne : K.Nonempty := by
      refine ⟨fun i e => if i = a then 1 else 0,⟨?_,?_⟩,?_⟩
      · intro i e; simp;split <;> norm_num
      · intro i e; simp;split <;> norm_num
      · intro e; simp [ha]
    let W := fun z : Allocation n m => ∑ i ∈ S, I.value i (z i)
    have cont : ContinuousOn W K := by
      apply continuousOn_finsetSum
      intro i _
      exact (hI.2 i).2.2.comp (continuous_apply i).continuousOn fun z hz => ⟨hz.1.1 i,hz.1.2 i⟩
    obtain ⟨z,hz,hbest⟩ := compact.exists_isMaxOn ne cont
    let y := fun i => if i ∈ S then z i else 0
    have he (i) (hi : i ∈ S) : y i = z i := if_pos hi
    have hgood : IsCoalitionAllocation S (fullBundle m) y := by
      refine ⟨fun i hi e => ?_,fun i hi => if_neg hi,fun e => ?_⟩
      · rw [he i hi]; exact ⟨hz.1.1 i e,hz.1.2 i e⟩
      · exact (sum_congr rfl (fun i hi => congrFun (he i hi) e)).trans (hz.2 e)
    refine ⟨y, fun _ => ⟨hgood,?_⟩⟩
    unfold coalitionValue groupWelfare
    rw [if_neg (Finset.nonempty_iff_ne_empty.mp ⟨a,ha⟩)]
    symm
    refine IsGreatest.csSup_eq ⟨⟨y,hgood.1,hgood.2.1,hgood.2.2,rfl⟩,?_⟩
    rintro _ ⟨v,hv,hout,hfull,rfl⟩
    have cube (i) : InCube (v i) := by
      by_cases hi : i ∈ S
      · exact hv _ hi
      rw [hout i hi]; exact fun e => ⟨le_rfl,zero_le_one⟩
    have hvK : v ∈ K := ⟨⟨fun i e => (cube i e).1, fun i e => (cube i e).2⟩,hfull⟩
    exact (hbest hvK).trans_eq (sum_congr rfl fun i hi => congrArg _ (he i hi).symm)
  choose X hX using one
  exact ⟨X,hX⟩

private lemma scaleAlloc {n m : ℕ} (hn : 0 < n) (I : Instance n m) (hI : IsConcaveInstance I)
    (α : ℝ) (hα : 1 ≤ α) (y : Allocation n m) (hy : IsAllocation y)
    (hs : ∀ e, ∑ i, y i e ≤ α) (hv : ∀ i, shapleyValue I i ≤ I.value i (y i)) :
    ∃ x, Feasible x ∧ IsSVF I α x := by
  have hp : 0 < α := by linarith
  let a : Fin n := ⟨0,hn⟩
  let t := 1/α
  have ht : 0 < t := by unfold t;positivity
  have hu : t ≤ 1 := (div_le_one hp).mpr hα
  let x (i : Fin n) (e : Fin m) := t*y i e + if i=a then 1-t*∑ j, y j e else 0
  have hl (i e) : t*y i e ≤ x i e := by
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hs e) ht.le).trans_eq (one_div_mul_cancel hp.ne'))
    · exact le_rfl
  have hx (e) : ∑ i, x i e = 1 := by
    simp [x, sum_add_distrib, ← mul_sum]
  have nn (i e) := (mul_nonneg ht.le (hy i e).1).trans (hl i e)
  have ax : IsAllocation x := fun i e => ⟨nn i e,
    (single_le_sum (f := fun j => x j e) (fun j _ => nn j e) (mem_univ i)).trans_eq (hx e)⟩
  refine ⟨x,⟨ax,hx⟩,hα,fun i => ?_⟩
  have mem : y i ∈ bundleCube m := ⟨fun e => (hy i e).1,fun e => (hy i e).2⟩
  have memx : x i ∈ bundleCube m := ⟨fun e => (ax i e).1,fun e => (ax i e).2⟩
  have zero : (0 : Bundle m) ∈ bundleCube m := ⟨le_rfl,zero_le_one⟩
  have val := (hI.2 i).1.2 mem zero ht.le (sub_nonneg.mpr hu) (by ring)
  have memt := (hI.2 i).1.1 mem zero ht.le (sub_nonneg.mpr hu) (by ring)
  simp only [hI.1.2 i,smul_zero,add_zero,smul_eq_mul,mul_zero] at val memt
  rw [div_eq_inv_mul,← one_div]
  exact (mul_le_mul_of_nonneg_left (hv i) ht.le).trans
    (val.trans ((hI.2 i).2.1 memt memx (hl i)))

private lemma meanCube {n m : ℕ} (Y : Equiv.Perm (Fin n) → Fin n → Bundle m)
    (hy : ∀ p i, InCube (Y p i)) : IsAllocation (fun i e =>
      (∑ p, Y p i e) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  intro i e
  have hp : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by positivity
  refine ⟨div_nonneg (sum_nonneg fun p _ => (hy p i e).1) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  simpa using sum_le_sum (s := univ) (fun p _ => (hy p i e).2)

theorem solution {n m : ℕ} (hn : 0 < n) (I : Instance n m) (hI : IsConcaveInstance I) :
    ∃ x : Allocation n m, Feasible x ∧ IsSVF I (Real.log n + 1) x := by
  obtain ⟨X,hX⟩ := selectMax I hI
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact scaleAlloc hn I hI _ (by linarith [Real.log_nonneg hn1]) (expectedTemporary X)
    (meanCube (temporaryBundle X) (fun p i => (hX _ (insert_nonempty i (predecessors p i))).1.1 i (mem_insert_self ..)))
    (lemma_3_4 hn I X hX) (lemma_3_3 hn I hI X hX)
