-- Prove2me | solution 1 for SupConGeometry.supcon_inner_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:14:22.124383+00:00
-- url     : https://prove2.me/submissions/57090e9c-85b1-48e5-a20e-eb05a33d1eb2

import Mathlib
import Definitions.hex_65.hex_07.Def_SupConGeometry_Basic

open Finset

namespace SupConGeometry

theorem _root_.solution {N K h b : ℕ} (hK : 2 ≤ K) (hKh : K ≤ h + 1) (hb : 3 ≤ b)
    (hN : 0 < N) (ρ : ℝ) (hρ : 0 < ρ) (Z : Fin N → Rep h) (hZ : ∀ n, ‖Z n‖ = ρ)
    (Y : Fin N → Fin K) (hY : IsBalanced Y) (l : ℕ) (hl : 2 ≤ l) (hlb : l < b) :
    -((K : ℝ) / ((K : ℝ) - 1)) * ρ ^ 2 ≤
      (1 / (batchCountTotal Y b l : ℝ)) * ∑ y, ∑ B ∈ batchesWithCount Y b y l, sAux Z Y B y ∧
    ((1 / (batchCountTotal Y b l : ℝ)) * ∑ y, ∑ B ∈ batchesWithCount Y b y l, sAux Z Y B y =
        -((K : ℝ) / ((K : ℝ) - 1)) * ρ ^ 2 ↔
      (∀ n m : Fin N, Y n = Y m → Z n = Z m) ∧ ∑ n, Z n = 0) := by
  classical
  let y₀ : Fin K := ⟨0, by omega⟩
  let F := fun y => batchesWithCount Y b y l
  have same (y z : Fin K) : labelCount Y y = labelCount Y z :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < K) ((hY y).trans (hY z).symm)
  have cards (y z : Fin K) : (F y).card = (F z).card := by
    let e : {i // Y i = y} ≃ {i // Y i = z} := Fintype.equivOfCardEq (by
      simpa [Fintype.card_subtype, labelCount] using same y z)
    let σ := e.extendSubtype
    have hs (i) : Y (σ i) = z ↔ Y i = y := by
      by_cases hi : Y i = y
      · exact iff_of_true (e.extendSubtype_mem i hi) hi
      · exact iff_of_false (e.extendSubtype_not_mem i hi) hi
    have transport (u v : Fin K) (p : Equiv.Perm (Fin N))
        (hp : ∀ i, Y (p i) = v ↔ Y i = u) (B : Sym (Fin N) b) (hB : B ∈ F u) :
        Sym.map p B ∈ F v := by
      have h := (mem_filter.mp hB).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      unfold batchClass at h ⊢
      simp only [Sym.coe_map, Multiset.filter_map, Function.comp_def]
      simpa only [hp, Multiset.card_map] using h
    apply Finset.card_nbij' (Sym.map σ) (Sym.map σ.symm)
    · intro B hB
      exact transport y z σ hs B hB
    · intro B hB
      exact transport z y σ.symm (fun i => by simpa using (hs (σ.symm i)).symm) B hB
    · intro B _
      simp [Sym.map_map]
    · intro B _
      simp [Sym.map_map]
  have cf_cls {N K b : ℕ} (Y : Fin N → Fin K) (y : Fin K) (σ : Equiv.Perm (Fin N))
      (hσ : ∀ x, (Y (σ x) = y ↔ Y x = y)) (B : Sym (Fin N) b) :
      batchClass Y ((Sym.map σ B : Sym (Fin N) b) : Multiset (Fin N)) y
        = (batchClass Y (B : Multiset (Fin N)) y).map σ := by
    simp only [batchClass, Sym.coe_map, Multiset.filter_map]
    congr 1
    apply Multiset.filter_congr
    intro x _; simp [hσ]

  have cf_clsc {N K b : ℕ} (Y : Fin N → Fin K) (y : Fin K) (σ : Equiv.Perm (Fin N))
      (hσ : ∀ x, (Y (σ x) = y ↔ Y x = y)) (B : Sym (Fin N) b) :
      batchClassCompl Y ((Sym.map σ B : Sym (Fin N) b) : Multiset (Fin N)) y
        = (batchClassCompl Y (B : Multiset (Fin N)) y).map σ := by
    simp only [batchClassCompl, Sym.coe_map, Multiset.filter_map]
    congr 1
    apply Multiset.filter_congr
    intro x _; simp [hσ]

  have cf_inv {N K b : ℕ} (Y : Fin N → Fin K) (y : Fin K) (l : ℕ) (σ : Equiv.Perm (Fin N))
      (hσ : ∀ x, (Y (σ x) = y ↔ Y x = y)) (n m : Fin N) :
      ∑ B ∈ batchesWithCount Y b y l,
        ((Multiset.count (σ n) (batchClass Y (B : Multiset (Fin N)) y) : ℝ) *
          (Multiset.count (σ m) (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ)) =
      ∑ B ∈ batchesWithCount Y b y l,
        ((Multiset.count n (batchClass Y (B : Multiset (Fin N)) y) : ℝ) *
          (Multiset.count m (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ)) := by
    have hσ' : ∀ x, (Y (σ.symm x) = y ↔ Y x = y) := fun x => by
      conv_rhs => rw [← σ.apply_symm_apply x]
      rw [hσ]
    symm
    apply Finset.sum_nbij' (fun B => Sym.map σ B) (fun B => Sym.map σ.symm B)
    · intro B hB
      simp only [batchesWithCount, mem_filter, mem_univ, true_and] at hB ⊢
      rw [cf_cls Y y σ hσ, Multiset.card_map, hB]
    · intro B hB
      simp only [batchesWithCount, mem_filter, mem_univ, true_and] at hB ⊢
      rw [cf_cls Y y σ.symm hσ', Multiset.card_map, hB]
    · intro B _
      simp [Sym.map_map]
    · intro B _
      simp [Sym.map_map]
    · intro B _
      rw [cf_cls Y y σ hσ, cf_clsc Y y σ hσ, Multiset.count_map_eq_count' _ _ σ.injective,
        Multiset.count_map_eq_count' _ _ σ.injective]


  have cf_sum {N K : ℕ} (Y : Fin N → Fin K) (y : Fin K) (M : Multiset (Fin N))
      (p : Fin N → Prop) [DecidablePred p] (hM : ∀ x ∈ M, p x) :
      ∑ x ∈ univ.filter p, (Multiset.count x M : ℝ) = (Multiset.card M : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    rw [Multiset.sum_count_eq_card]
    intro a ha; simp [hM a ha]




  have factor {N K b : ℕ} (hb : 3 ≤ b) (Y : Fin N → Fin K) (y : Fin K) (l : ℕ)
      (hl : 1 ≤ l) (hlb : l < b) (n m : Fin N) (hn : Y n = y) (hm : Y m ≠ y) :
      combFactor Y b y l n m =
        ((batchesWithCount Y b y l).card : ℝ) /
          ((labelCount Y y : ℝ) * ((N : ℝ) - (labelCount Y y : ℝ))) := by
    set S : Fin N → Fin N → ℝ := fun n m => ∑ B ∈ batchesWithCount Y b y l,
        ((Multiset.count n (batchClass Y (B : Multiset (Fin N)) y) : ℝ) *
          (Multiset.count m (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ)) with hS
    set P := univ.filter (fun x : Fin N => Y x = y) with hP
    set Q := univ.filter (fun x : Fin N => ¬ Y x = y) with hQ
    have hconst : ∀ n' ∈ P, ∀ m' ∈ Q, S n' m' = S n m := by
      intro n' hn' m' hm'
      simp only [hP, hQ, mem_filter, mem_univ, true_and] at hn' hm'
      have h2 : n' ≠ m' := by rintro rfl; exact hm' hn'
      have h3 : n ≠ m' := by rintro rfl; exact hm' hn
      let σ : Equiv.Perm (Fin N) := (Equiv.swap m m').trans (Equiv.swap n n')
      have hσ : ∀ x, (Y (σ x) = y ↔ Y x = y) := by
        intro x
        have e1 : ∀ z, (Y (Equiv.swap n n' z) = y ↔ Y z = y) := by
          intro z; rcases eq_or_ne z n with rfl | hz
          · simp [hn, hn']
          rcases eq_or_ne z n' with rfl | hz'
          · simp [hn, hn']
          · rw [Equiv.swap_apply_of_ne_of_ne hz hz']
        have e2 : ∀ z, (Y (Equiv.swap m m' z) = y ↔ Y z = y) := by
          intro z; rcases eq_or_ne z m with rfl | hz
          · simp [hm, hm']
          rcases eq_or_ne z m' with rfl | hz'
          · simp [hm, hm']
          · rw [Equiv.swap_apply_of_ne_of_ne hz hz']
        simp only [σ, Equiv.trans_apply, e1, e2]
      have hσn : σ n = n' := by
        simp only [σ, Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hm hn) h3, Equiv.swap_apply_left]
      have hσm : σ m = m' := by
        simp only [σ, Equiv.trans_apply]
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm h3) (Ne.symm h2)]
      rw [← hσn, ← hσm]
      exact cf_inv Y y l σ hσ n m
    have hn0 : n ∈ P := by simp [hP, hn]
    have hm0 : m ∈ Q := by simp [hQ, hm]
    have htot : ∑ n' ∈ P, ∑ m' ∈ Q, S n' m' = ((batchesWithCount Y b y l).card : ℝ) * (l * (b - l)) := by
      have hB : ∀ B ∈ batchesWithCount Y b y l,
          (∑ n' ∈ P, (Multiset.count n' (batchClass Y (B : Multiset (Fin N)) y) : ℝ)) *
          (∑ m' ∈ Q, (Multiset.count m' (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ)) =
            (l : ℝ) * (b - l) := by
        intro B hBm
        simp only [batchesWithCount, mem_filter, mem_univ, true_and] at hBm
        rw [hP, hQ, cf_sum Y y (batchClass Y (B : Multiset (Fin N)) y) (fun x => Y x = y)
            (by intro x hx; simp only [batchClass, Multiset.mem_filter] at hx; exact hx.2),
          cf_sum Y y (batchClassCompl Y (B : Multiset (Fin N)) y) (fun x => ¬ Y x = y)
            (by intro x hx; simp only [batchClassCompl, Multiset.mem_filter] at hx; exact hx.2), hBm]
        have := Multiset.filter_add_not (fun j => Y j = y) (B : Multiset (Fin N))
        have hc := congrArg Multiset.card this
        rw [Multiset.card_add, Sym.card_coe] at hc
        have : Multiset.card (batchClassCompl Y (B : Multiset (Fin N)) y) = b - l := by
          rw [batchClassCompl]; simp only [ne_eq]; rw [batchClass] at hBm; omega
        rw [this, Nat.cast_sub hlb.le]
      simp only [hS]
      rw [sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
      rw [sum_congr rfl (fun B hBm => (Finset.sum_mul_sum _ _ _ _).symm.trans (hB B hBm))]
      simp [sum_const, nsmul_eq_mul]
    have htot2 : ∑ n' ∈ P, ∑ m' ∈ Q, S n' m' = (P.card : ℝ) * Q.card * S n m := by
      rw [Finset.sum_congr rfl (fun n' hn' => Finset.sum_congr rfl (fun m' hm' => hconst n' hn' m' hm'))]
      simp [sum_const, nsmul_eq_mul]; ring
    have hPc : (P.card : ℝ) = labelCount Y y := rfl
    have hQc : (Q.card : ℝ) = N - labelCount Y y := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun x : Fin N => Y x = y)
      simp only [card_univ, Fintype.card_fin] at this
      have h' : ((labelCount Y y + Q.card : ℕ) : ℝ) = N := by exact_mod_cast this
      push_cast at h'; linarith
    have hPpos : (0 : ℝ) < P.card := by exact_mod_cast card_pos.mpr ⟨n, hn0⟩
    have hQpos : (0 : ℝ) < Q.card := by exact_mod_cast card_pos.mpr ⟨m, hm0⟩
    have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
    have hbl : (0 : ℝ) < (b : ℝ) - l := by
      have : (l : ℝ) < b := by exact_mod_cast hlb
      linarith
    rw [combFactor, ← hQc, ← hPc]
    change 1 / ((l : ℝ) * ((b : ℝ) - l)) * S n m = _
    have := htot.symm.trans htot2
    field_simp
    nlinarith [this]
  have index_bound {N K h : ℕ} (hKh : K ≤ h + 1)
      (ρ : ℝ) (hρ : 0 < ρ) (Z : Fin N → Rep h) (hZ : ∀ n, ‖Z n‖ = ρ) (Y : Fin N → Fin K) :
      -(ρ ^ 2) * ∑ y, (labelCount Y y : ℝ) ^ 2 ≤
        ∑ y, ∑ n ∈ univ.filter (fun n => Y n = y), ∑ m ∈ univ.filter (fun m => Y m ≠ y),
          inner ℝ (Z n) (Z m) ∧
      (∑ y, ∑ n ∈ univ.filter (fun n => Y n = y), ∑ m ∈ univ.filter (fun m => Y m ≠ y),
          inner ℝ (Z n) (Z m) = -(ρ ^ 2) * ∑ y, (labelCount Y y : ℝ) ^ 2 ↔
        (∑ n, Z n = 0) ∧ ∀ n m : Fin N, Y n = Y m → Z n = Z m) := by
    set S := ∑ n, Z n with hS
    let D : Fin K → ℝ := fun y => ∑ n ∈ univ.filter (fun n => Y n = y),
      ∑ m ∈ univ.filter (fun m => Y m = y), (ρ ^ 2 - inner ℝ (Z n) (Z m))
    have hin : ∀ n m, inner ℝ (Z n) (Z m) ≤ ρ ^ 2 := fun n m => by
      have := real_inner_le_norm (Z n) (Z m)
      rw [hZ, hZ] at this; nlinarith
    have hD0 : ∀ y, 0 ≤ D y := fun y =>
      sum_nonneg fun n _ => sum_nonneg fun m _ => sub_nonneg.2 (hin n m)
    have h1 : ∀ y, ∑ n ∈ univ.filter (fun n => Y n = y), ∑ m ∈ univ.filter (fun m => Y m ≠ y),
        inner ℝ (Z n) (Z m) = ∑ n ∈ univ.filter (fun n => Y n = y), inner ℝ (Z n) S
          - ∑ n ∈ univ.filter (fun n => Y n = y), ∑ m ∈ univ.filter (fun m => Y m = y),
            inner ℝ (Z n) (Z m) := by
      intro y; rw [← sum_sub_distrib]; refine sum_congr rfl fun n _ => ?_
      rw [hS, inner_sum]
      have := sum_filter_add_sum_filter_not univ (fun m => Y m = y) (fun m => inner ℝ (Z n) (Z m))
      simp only [ne_eq]; linarith
    have h2 : ∑ y, ∑ n ∈ univ.filter (fun n => Y n = y), inner ℝ (Z n) S = ‖S‖ ^ 2 := by
      rw [sum_fiberwise univ Y (fun n => inner ℝ (Z n) S), ← sum_inner, ← hS,
        real_inner_self_eq_norm_sq]
    have h3 : ∀ y, ∑ n ∈ univ.filter (fun n => Y n = y), ∑ m ∈ univ.filter (fun m => Y m = y),
        inner ℝ (Z n) (Z m) = (labelCount Y y : ℝ) ^ 2 * ρ ^ 2 - D y := by
      intro y
      simp only [D, sum_sub_distrib, sum_const, labelCount, nsmul_eq_mul]
      ring
    have hT : ∑ y, ∑ n ∈ univ.filter (fun n => Y n = y), ∑ m ∈ univ.filter (fun m => Y m ≠ y),
        inner ℝ (Z n) (Z m) = ‖S‖ ^ 2 - ρ ^ 2 * ∑ y, (labelCount Y y : ℝ) ^ 2 + ∑ y, D y := by
      simp only [h1, h3, sum_sub_distrib, h2, mul_sum]
      rw [show ∑ x, (labelCount Y x : ℝ) ^ 2 * ρ ^ 2 = ∑ x, ρ ^ 2 * (labelCount Y x : ℝ) ^ 2 from
        sum_congr rfl fun _ _ => mul_comm _ _]
      ring
    rw [hT]
    have hDs := sum_nonneg fun y (_ : y ∈ univ) => hD0 y
    refine ⟨by nlinarith [sq_nonneg ‖S‖], ⟨fun heq => ?_, fun ⟨hS0, hc⟩ => ?_⟩⟩
    · have hsum : ‖S‖ ^ 2 + ∑ y, D y = 0 := by linarith
      have hS2 : ‖S‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖S‖]
      have hDz : ∑ y, D y = 0 := by linarith
      refine ⟨by simpa using hS2, fun n m hnm => ?_⟩
      have hy := (sum_eq_zero_iff_of_nonneg fun y _ => hD0 y).1 hDz (Y n) (mem_univ _)
      have hn : n ∈ univ.filter (fun k => Y k = Y n) := by simp
      have hm : m ∈ univ.filter (fun k => Y k = Y n) := by simp [hnm]
      have hy2 := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun j _ =>
        sub_nonneg.2 (hin k j)).1 hy n hn
      have hy3 := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hin n j)).1 hy2 m hm
      have hsq : ‖Z n - Z m‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hZ, hZ]; linarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    · have hDz : ∀ y, D y = 0 := fun y => by
        refine sum_eq_zero fun n hn => sum_eq_zero fun m hm => ?_
        simp only [mem_filter, mem_univ, true_and] at hn hm
        rw [← hc n m (hn.trans hm.symm), real_inner_self_eq_norm_sq, hZ]; ring
      simp only [hDz, sum_const_zero, hS0, norm_zero]
      ring
  let m := labelCount Y y₀
  let c := (F y₀).card
  have mpos : 0 < m := by
    have := hY y₀
    change K * m = N at this
    by_contra! hm
    simp [Nat.eq_zero_of_le_zero hm] at this
    omega
  have surj (y : Fin K) : ∃ i, Y i = y := by
    have hy : 0 < labelCount Y y := (same y y₀).symm ▸ mpos
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hy
    exact ⟨i,(mem_filter.mp hi).2⟩
  have cpos : 0 < c := by
    let z : Fin K := ⟨1, by omega⟩
    have hz : z ≠ y₀ := by intro e; have := congrArg Fin.val e; contradiction
    obtain ⟨i,hi⟩ := surj y₀
    obtain ⟨j,hj⟩ := surj z
    let A := Multiset.replicate l i
    let D := Multiset.replicate (b-l) j
    let B : Sym (Fin N) b := ⟨A+D,by simp [A,D]; omega⟩
    apply Finset.card_pos.mpr
    refine ⟨B,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change ((A+D).filter (fun i => Y i = y₀)).card = l
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun x hx => (Multiset.eq_of_mem_replicate hx) ▸ hi),
      Multiset.filter_eq_nil.mpr (fun x hx => (Multiset.eq_of_mem_replicate hx) ▸ (hj ▸ hz))]
    simp [A]
  have total : batchCountTotal Y b l = K*c := by
    unfold batchCountTotal
    change ∑ y, (F y).card = _
    simp only [fun y => cards y y₀, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,c]
  let P (y : Fin K) := univ.filter (fun i => Y i = y)
  let Q (y : Fin K) := univ.filter (fun i => Y i ≠ y)
  let I (y : Fin K) := ∑ i ∈ P y, ∑ j ∈ Q y, inner ℝ (Z i) (Z j)
  let w : ℝ := c / ((m:ℝ)*(N-m))
  have expand (T : Multiset (Fin N)) (U : Finset (Fin N)) (f : Fin N → ℝ)
      (hs : ∀ x ∈ T, x ∈ U) :
      (T.map f).sum = ∑ x ∈ U, (T.count x : ℝ) * f x := by
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    apply Finset.sum_subset_zero_on_sdiff
    · intro x hx
      exact hs x (Multiset.mem_toFinset.mp hx)
    · intro x hx
      have hn : x ∉ T := fun h => (mem_sdiff.mp hx).2 (Multiset.mem_toFinset.mpr h)
      simp [Multiset.count_eq_zero.mpr hn]
    · intros
      rfl
  have rep (y : Fin K) : ∑ B ∈ F y, sRep Z Y B y = w * I y := by
    let A (B : Sym (Fin N) b) := batchClass Y (B : Multiset (Fin N)) y
    let D (B : Sym (Fin N) b) := batchClassCompl Y (B : Multiset (Fin N)) y
    let k : ℝ := 1 / ((l:ℝ)*(b-l))
    let g (B : Sym (Fin N) b) (i j : Fin N) := ((A B).count i : ℝ) * ((D B).count j : ℝ)
    have point B (hB : B ∈ F y) : sRep Z Y B y =
        ∑ i ∈ P y, ∑ j ∈ Q y, k * g B i j * inner ℝ (Z i) (Z j) := by
      have ha : (A B).card = l := (mem_filter.mp hB).2
      have hd := congrArg Multiset.card (Multiset.filter_add_not (fun i => Y i = y) (B : Multiset (Fin N)))
      rw [Multiset.card_add, Sym.card_coe] at hd
      change (A B).card + (D B).card = b at hd
      have hdc : (D B).card = b-l := by omega
      unfold sRep
      change (if (A B).card = b then _ else _) = _
      rw [if_neg (ha ▸ hlb.ne)]
      change 1 / ((A B).card * ((D B).card : ℝ)) * _ = _
      rw [ha,hdc,Nat.cast_sub hlb.le]
      rw [expand (A B) (P y) _ (fun i hi => mem_filter.mpr ⟨mem_univ _,(Multiset.mem_filter.mp hi).2⟩), Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [expand (D B) (Q y) _ (fun j hj => mem_filter.mpr ⟨mem_univ _,(Multiset.mem_filter.mp hj).2⟩)]
      simp only [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      dsimp [k,g]
      ring
    rw [sum_congr rfl point, Finset.sum_comm]
    unfold I
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [Finset.sum_comm, Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    change combFactor Y b y l i j = _
    rw [factor hb Y y l (by omega) hlb i j (mem_filter.mp hi).2 (mem_filter.mp hj).2,
      same y y₀]
    change ((F y).card : ℝ) / _ = _
    rw [cards y y₀]
  let Collapse := ∀ n m : Fin N, Y n = Y m → Z n = Z m
  have boundSum (T : Multiset (Fin N)) (f : Fin N → ℝ) (a : ℝ) (hf : ∀ i ∈ T, f i ≤ a) :
      (T.map f).sum ≤ T.card * a := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons x t ih =>
      have hx := hf x (by simp)
      have ht := ih (fun j hj => hf j (by simp [hj]))
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      linarith
  have constSum (T : Multiset (Fin N)) (f : Fin N → ℝ) (a : ℝ) (hf : ∀ i ∈ T, f i = a) :
      (T.map f).sum = T.card * a := by
    rw [Multiset.map_congr rfl (g := fun _ => a) hf]
    simp
  have att (y : Fin K) (B : Sym (Fin N) b) (hB : B ∈ F y) :
      -(ρ^2) ≤ sAtt Z Y B y ∧ (Collapse → sAtt Z Y B y = -(ρ^2)) := by
    let T := batchClass Y (B : Multiset (Fin N)) y
    have ht : T.card = l := (mem_filter.mp hB).2
    have htr : (2:ℝ) ≤ T.card := by exact_mod_cast (ht ▸ hl : 2 ≤ T.card)
    let a := fun i => ((T.erase i).map (fun j => inner ℝ (Z i) (Z j))).sum
    have cardE i (hi : i ∈ T) : ((T.erase i).card : ℝ) = T.card - 1 := by
      rw [Multiset.card_erase_of_mem hi, Nat.pred_eq_sub_one, Nat.cast_sub (by omega : 1 ≤ T.card)]
      norm_num
    have pos : 0 < (T.card : ℝ) * (T.card-1) := mul_pos (by linarith) (by linarith)
    change -(ρ^2) ≤ -(1 / ((T.card : ℝ)*(T.card-1))) * (T.map a).sum ∧ (Collapse → -(1 / ((T.card : ℝ)*(T.card-1))) * (T.map a).sum = _)
    constructor
    · have hbnd := boundSum T a ((T.card-1 : ℝ)*ρ^2) (fun i hi => by
        dsimp [a]
        rw [← cardE i hi]
        apply boundSum
        intro j _
        simpa [hZ,pow_two] using real_inner_le_norm (Z i) (Z j))
      rw [neg_mul, neg_le_neg_iff,one_div,← div_eq_inv_mul, div_le_iff₀ pos]
      linarith only [hbnd]
    · intro hc
      have hv := constSum T a ((T.card-1 : ℝ)*ρ^2) (fun i hi => by
        dsimp [a]
        rw [← cardE i hi]
        apply constSum
        intro j hj
        have he := hc i j ((Multiset.mem_filter.mp hi).2.trans
          (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hj)).2.symm)
        rw [he, real_inner_self_eq_norm_sq,hZ])
      rw [neg_mul, neg_inj,one_div,← div_eq_inv_mul, div_eq_iff pos.ne',hv]
      ring
  let A := ∑ y, ∑ B ∈ F y, sAtt Z Y B y
  let T : ℝ := batchCountTotal Y b l
  have tval : T = (K:ℝ)*c := by dsimp [T]; exact_mod_cast total
  have kval : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have mval : (N:ℝ) = K*(m:ℝ) := by exact_mod_cast (hY y₀).symm
  have mp : (0:ℝ) < m := by exact_mod_cast mpos
  have cp : (0:ℝ) < c := by exact_mod_cast cpos
  have tp : 0 < T := tval ▸ mul_pos (by linarith) cp
  have diff : (0:ℝ) < N-m := by rw [mval]; nlinarith [mul_pos (sub_pos.mpr kval) mp]
  have wp : 0 < w := div_pos cp (mul_pos mp diff)
  have sumconst (a : ℝ) : ∑ y, ∑ _B ∈ F y, a = T*a := by
    simp [fun y => cards y y₀,tval,c,nsmul_eq_mul,mul_assoc]
  have ab : T * -(ρ^2) ≤ A := by
    rw [← sumconst]
    exact sum_le_sum fun y _ => sum_le_sum fun B hB => (att y B hB).1
  have ae (hc : Collapse) : A = T * -(ρ^2) := by
    rw [← sumconst]
    exact sum_congr rfl fun y _ => sum_congr rfl fun B hB => (att y B hB).2 hc
  have idx := index_bound hKh ρ hρ Z hZ Y
  change _ ≤ ∑ y, I y ∧ ((∑ y, I y) = _ ↔ _) at idx
  let L : ℝ := -(ρ^2) * (K*m^2 : ℝ)
  have lbs : -(ρ^2) * ∑ y, (labelCount Y y : ℝ)^2 = L := by
    simp [fun y => same y y₀,L,m,nsmul_eq_mul]
  rw [lbs] at idx
  have split : (∑ y, ∑ B ∈ F y, sAux Z Y B y) = A + w * ∑ y, I y := by
    simp only [sAux, sum_add_distrib,rep,Finset.mul_sum,A]
  let target : ℝ := -(K/(K-1 : ℝ))*ρ^2
  have base : T * -(ρ^2) + w * L = T * target := by
    have kd : (K:ℝ)-1 ≠ 0 := (sub_pos.mpr kval).ne'
    dsimp [w,L,target]
    rw [tval,mval]
    have dn : (K:ℝ)*m-m ≠ 0 := mval ▸ diff.ne'
    field_simp [kd,dn,mp.ne']
    <;> ring
  change target ≤ 1 / T * (∑ y, ∑ B ∈ F y, sAux Z Y B y) ∧
    (1 / T * (∑ y, ∑ B ∈ F y, sAux Z Y B y) = target ↔ Collapse ∧ _)
  rw [split,one_div,← div_eq_inv_mul]
  constructor
  · apply (le_div_iff₀ tp).mpr
    rw [mul_comm,← base]
    exact add_le_add ab (mul_le_mul_of_nonneg_left idx.1 wp.le)
  · rw [div_eq_iff tp.ne',mul_comm target,← base]
    constructor
    · intro he
      have eq : (∑ y, I y) = L := by
        by_contra hn
        have := mul_lt_mul_of_pos_left (lt_of_le_of_ne idx.1 (Ne.symm hn)) wp
        linarith
      exact (idx.2.mp eq).symm
    · rintro ⟨hc,hzero⟩
      rw [ae hc,idx.2.mpr ⟨hzero,hc⟩]

end SupConGeometry
