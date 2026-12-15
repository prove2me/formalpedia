-- Prove2me | solution 1 for SimpleOmega94.local_conc_step12a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T04:01:32.550989+00:00
-- url     : https://prove2.me/submissions/ae06c99a-9ba5-4ce8-999f-1583ccf4bcc3

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
import Theorems.hex_e2.hex_8e.Thm_SimpleOmega94_local_conc_step11
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

open BigOperators SimpleOmega94
open scoped Classical

noncomputable section

/-! ## Section 1: Nonvanishing `ξ`-Pfaffian finite field `k₁` (12a) -/

private lemma cauchyKernel_skew_12 {K : Type} [Field K] (z w : K) (m n : ℕ) :
    cauchyKernel w z n m = - cauchyKernel z w m n := by
  unfold cauchyKernel
  by_cases h : z = w
  · simp [h]
  · have h' : w ≠ z := Ne.symm h
    rw [if_neg h', if_neg h]
    have hsub : w - z = -(z - w) := by ring
    rw [hsub, inv_neg, neg_pow (z - w)⁻¹ (n + m + 1), Nat.choose_symm_add, add_comm n m]
    have hsign : (-1 : K) ^ n * (-1 : K) ^ (m + n + 1) = - ((-1 : K) ^ m) := by
      rw [← pow_add]
      have hexp : n + (m + n + 1) = 2 * n + m + 1 := by ring
      rw [hexp, pow_succ, pow_add, pow_mul]
      simp
    calc
      (-1 : K) ^ n * (Nat.choose (m + n) m : K) * ((-1 : K) ^ (m + n + 1) * (z - w)⁻¹ ^ (m + n + 1))
        = ((-1 : K) ^ n * (-1 : K) ^ (m + n + 1)) * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1) := by ring
      _ = - ((-1 : K) ^ m) * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1) := by rw [hsign]
      _ = - ((-1 : K) ^ m * (Nat.choose (m + n) m : K) * (z - w)⁻¹ ^ (m + n + 1)) := by ring

private lemma cauchyPairEntry_skew_12 {K : Type} [Field K] {k : ℕ} (z : Fin k → K)
    (a b : Fin k × ℕ) :
    cauchyPairEntry z b a = - cauchyPairEntry z a b := by
  unfold cauchyPairEntry
  by_cases h : a.1 = b.1
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h, cauchyKernel_skew_12]

private lemma list_map_eraseIdx_12 {α β : Type} (f : α → β) :
    ∀ (l : List α) (i : ℕ), (l.map f).eraseIdx i = (l.eraseIdx i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by simp [List.eraseIdx_cons_succ, list_map_eraseIdx_12 f l i]

private lemma pfaffianList_map_pullback_12 {α β R : Type} [CommRing R]
    (f : α → β) (M : β → β → R) :
    ∀ l : List α, pfaffianList (fun x y => M (f x) (f y)) l = pfaffianList M (l.map f) := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    match l with
    | [] => simp [pfaffianList]
    | [a] => simp [pfaffianList]
    | a :: b :: rest =>
      let tl := b :: rest
      have hmap : List.map f (a :: b :: rest) = f a :: f b :: rest.map f := rfl
      rw [hmap, pfaffianList, pfaffianList]
      have hlen : (tl.map f).length = tl.length := List.length_map _
      change ∑ j : Fin tl.length, (-1 : R) ^ j.1 * M (f a) (f (tl.get j)) *
          pfaffianList (fun x y => M (f x) (f y)) (tl.eraseIdx j.1) =
        ∑ j : Fin (tl.map f).length, (-1 : R) ^ j.1 * M (f a) ((tl.map f).get j) *
          pfaffianList M ((tl.map f).eraseIdx j.1)
      refine Finset.sum_equiv (finCongr hlen.symm) (by simp) fun j _ => ?_
      have hget : (tl.map f).get (finCongr hlen.symm j) = f (tl.get j) := by
        simp [List.get_eq_getElem]
      have herase : (tl.map f).eraseIdx (finCongr hlen.symm j).1 = (tl.eraseIdx j.1).map f := by
        simpa using list_map_eraseIdx_12 f tl j.1
      rw [hget, herase]
      have hlt : (tl.eraseIdx j.1).length < n := by
        rw [← hn]
        have hj := j.2
        simp only [tl, List.length_eraseIdx, List.length_cons] at hj ⊢
        split_ifs
        omega
      rw [ih _ hlt _ rfl]
      rfl

private lemma cauchyPairEntry_map_ringHom_12 {K : Type} [Field K] {k : ℕ}
    (φ : K →+* K) (z : Fin k → K) (a b : Fin k × ℕ) :
    cauchyPairEntry (fun i => φ (z i)) a b = φ (cauchyPairEntry z a b) := by
  unfold cauchyPairEntry cauchyKernel
  by_cases h1 : a.1 = b.1
  · simp [h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : z a.1 = z b.1
    · simp [h2]
    · have h2' : φ (z a.1) ≠ φ (z b.1) := fun heq => h2 (φ.injective heq)
      rw [if_neg h2', if_neg h2]
      simp [map_mul, map_pow, map_inv₀, map_sub, map_neg, map_one, map_natCast]

private lemma add_pow_prime_pow_12 {K : Type} [CommRing K] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP K p] : ∀ (e : ℕ) (x y : K), (x + y) ^ (p ^ e) = x ^ (p ^ e) + y ^ (p ^ e) := by
  intro e
  induction e with
  | zero => intro x y; simp
  | succ e ih =>
    intro x y
    rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]

private def frobPowHom (K : Type) [Field K] (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (e : ℕ) :
    K →+* K where
  toFun := fun x => x ^ (p ^ e)
  map_one' := one_pow _
  map_mul' := fun x y => mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero e (Fact.out : Nat.Prime p).ne_zero)
  map_add' := fun x y => add_pow_prime_pow_12 p e x y

private lemma frobPowHom_apply (K : Type) [Field K] (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (e : ℕ) (x : K) : frobPowHom K p e x = x ^ (p ^ e) := rfl

private lemma pfaffianList_frobPow_12 {K : Type} [Field K] (p : ℕ) [Fact (Nat.Prime p)]
    [Algebra (ZMod p) K] {k : ℕ} (z : Fin k → K) (e : ℕ) (l : List (Fin k × ℕ)) :
    pfaffianList (cauchyPairEntry (fun i => (z i) ^ (p ^ e))) l =
      (pfaffianList (cauchyPairEntry z) l) ^ (p ^ e) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let φ := frobPowHom K p e
  have hφ : ∀ x : K, φ x = x ^ (p ^ e) := frobPowHom_apply K p e
  have hM : cauchyPairEntry (fun i => (z i) ^ (p ^ e)) =
      fun a b => φ (cauchyPairEntry z a b) := by
    funext a b
    have := cauchyPairEntry_map_ringHom_12 φ z a b
    simpa [hφ] using this
  rw [hM, ← local_conc_step1.2.2.1 φ (cauchyPairEntry z) l, hφ]

private lemma finset_sort_eq_of_sorted {α : Type} [LinearOrder α] (s : Finset α) (l : List α)
    (hsort : l.Pairwise (· ≤ ·)) (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x ∈ s) :
    s.sort (· ≤ ·) = l := by
  have hperm : (s.sort (· ≤ ·)).Perm l :=
    (List.perm_ext_iff_of_nodup (s.sort_nodup _) hnd).mpr fun x => by
      rw [Finset.mem_sort, hmem]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (s.pairwise_sort _) hsort

private lemma finset_sort_insert_last {m : ℕ} (U : Finset (Fin m)) :
    let T : Finset (Fin (m + 1)) :=
      insert (Fin.last m) (U.map Fin.castSuccEmb)
    T.sort (· ≤ ·) = (U.sort (· ≤ ·)).map Fin.castSucc ++ [Fin.last m] := by
  intro T
  have hsort : List.Pairwise (· ≤ ·) ((U.sort (· ≤ ·)).map Fin.castSucc ++ [Fin.last m]) := by
    rw [List.pairwise_append]
    refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · rw [List.pairwise_map]
      exact (U.pairwise_sort (· ≤ ·)).imp fun {a b} hab => Fin.castSucc_le_castSucc_iff.mpr hab
    · intro x _ y hy
      rw [List.mem_singleton.mp hy]
      exact Fin.le_last x
  have hnd : ((U.sort (· ≤ ·)).map Fin.castSucc ++ [Fin.last m]).Nodup := by
    rw [List.nodup_append]
    refine ⟨(U.sort_nodup (· ≤ ·)).map (Fin.castSucc_injective m), List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact Fin.castSucc_ne_last u
  have hmem : ∀ x : Fin (m + 1),
      x ∈ (U.sort (· ≤ ·)).map Fin.castSucc ++ [Fin.last m] ↔ x ∈ T := by
    intro x
    simp only [T, List.mem_append, List.mem_map, List.mem_singleton, Finset.mem_sort,
      Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
    exact or_comm
  exact finset_sort_eq_of_sorted T _ hsort hnd hmem

private lemma finset_sort_erase_get {m : ℕ} (U : Finset (Fin m)) (j : Fin (U.sort (· ≤ ·)).length) :
    (U.erase ((U.sort (· ≤ ·)).get j)).sort (· ≤ ·) = (U.sort (· ≤ ·)).eraseIdx j.1 := by
  have hnd := U.sort_nodup (· ≤ ·)
  have hsort := U.pairwise_sort (· ≤ ·)
  have hsub := List.eraseIdx_sublist (U.sort (· ≤ ·)) j.1
  refine finset_sort_eq_of_sorted _ _ (hsort.sublist hsub) (hnd.sublist hsub) ?_
  intro x
  rw [Finset.mem_erase, ← Finset.mem_sort (· ≤ ·)]
  have hj := j.2
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hmem_orig : ((U.sort (· ≤ ·)).eraseIdx j.1)[k] ∈ U.sort (· ≤ ·) :=
      List.mem_of_mem_eraseIdx (List.getElem_mem hk)
    refine ⟨?_, hmem_orig⟩
    intro heq
    rw [List.get_eq_getElem] at heq
    by_cases hkj : k < j.1
    · rw [List.getElem_eraseIdx_of_lt hk hkj] at heq
      have hidx := congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd)
        (a₁ := ⟨k, by have := List.length_eraseIdx_of_lt hj; omega⟩) (a₂ := j)
        (by simpa [List.get_eq_getElem] using heq))
      dsimp at hidx; omega
    · rw [List.getElem_eraseIdx_of_ge hk (Nat.le_of_not_lt hkj)] at heq
      have hidx := congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd)
        (a₁ := ⟨k + 1, by have := List.length_eraseIdx_of_lt hj; omega⟩) (a₂ := j)
        (by simpa [List.get_eq_getElem] using heq))
      dsimp at hidx; omega
  · rintro ⟨hne, hx⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hkj_ne : k ≠ j.1 := by
      intro h; subst h; exact hne (by simp [List.get_eq_getElem])
    have hlen_er : ((U.sort (· ≤ ·)).eraseIdx j.1).length = (U.sort (· ≤ ·)).length - 1 :=
      List.length_eraseIdx_of_lt hj
    by_cases hkj : k < j.1
    · refine ⟨k, by omega, ?_⟩
      rw [List.getElem_eraseIdx_of_lt (by omega) hkj]
    · refine ⟨k - 1, by omega, ?_⟩
      rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]
      congr 1; omega

private lemma pfaffianList_snoc_last_poly {K : Type} [Field K] {m : ℕ}
    (ξ : Fin m → K) (hξ : Function.Injective ξ) (U : Finset (Fin m)) (hU_odd : U.card % 2 = 1)
    (hIH : ∀ S : Finset (Fin m), S.card % 2 = 0 →
      pfaffianList (cauchyPairEntry ξ) ((S.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) :
    let uL := U.sort (· ≤ ·)
    let cOf : Fin uL.length → K := fun j =>
      pfaffianList (cauchyPairEntry ξ)
        (((U.erase (uL.get j)).sort (· ≤ ·)).map fun κ => (κ, 0))
    let P_U : Polynomial K :=
      ∑ j : Fin uL.length,
        Polynomial.C ((-1 : K) ^ j.1 * cOf j) *
          ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ξ (uL.get i)))
    P_U ≠ 0 ∧ P_U.natDegree < m ∧
    ∀ x : K, (∀ κ : Fin m, x ≠ ξ κ) → P_U.eval x ≠ 0 →
      let T : Finset (Fin (m + 1)) := insert (Fin.last m) (U.map Fin.castSuccEmb)
      pfaffianList (cauchyPairEntry (Fin.snoc ξ x)) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0 := by
  intro uL cOf P_U
  have hlen : uL.length = U.card := U.length_sort (· ≤ ·)
  have hpos : 0 < uL.length := by omega
  have hU_le : U.card ≤ m := by
    simpa using Finset.card_le_univ U
  have hcOf_ne : ∀ j : Fin uL.length, cOf j ≠ 0 := by
    intro j
    have hmem : uL.get j ∈ U := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
    have hcard : (U.erase (uL.get j)).card = U.card - 1 := Finset.card_erase_of_mem hmem
    exact hIH _ (by omega)
  have huL_inj : Function.Injective uL.get := List.nodup_iff_injective_get.mp (U.sort_nodup (· ≤ ·))
  -- Nonzero at `ξ (uL.get ⟨0, hpos⟩)`
  have hP_ne : P_U ≠ 0 := by
    intro hP0
    let j0 : Fin uL.length := ⟨0, hpos⟩
    have hev : P_U.eval (ξ (uL.get j0)) = 0 := by rw [hP0, Polynomial.eval_zero]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single j0] at hev
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X] at hev
      have hj0_val : j0.1 = 0 := rfl
      rw [hj0_val, pow_zero, one_mul] at hev
      have hprod_ne : (∏ i ∈ Finset.univ.erase j0, (ξ (uL.get j0) - ξ (uL.get i))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        have hne : j0 ≠ i := (Finset.ne_of_mem_erase hi).symm
        exact sub_ne_zero.mpr fun heq => hne (huL_inj (hξ heq))
      exact mul_ne_zero (hcOf_ne j0) hprod_ne hev
    · intro j _ hne
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hj0_mem : j0 ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [Finset.prod_eq_zero hj0_mem (sub_self _), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ j0)).elim
  -- Degree `< m`
  have hP_deg : P_U.natDegree < m := by
    have hle : P_U.natDegree ≤ uL.length - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      simp only [Polynomial.natDegree_C, zero_add]
      calc
        (∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ξ (uL.get i)))).natDegree
          ≤ ∑ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ξ (uL.get i))).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ = ∑ _i ∈ Finset.univ.erase j, 1 := by
            refine Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_sub_C _
        _ = (Finset.univ.erase j).card := by simp
        _ = uL.length - 1 := by simp [Finset.card_erase_of_mem]
    omega
  refine ⟨hP_ne, hP_deg, ?_⟩
  intro x hx hPx T
  have hTsort : (T.sort (· ≤ ·)).map (fun κ => (κ, 0)) =
      (uL.map fun κ => (Fin.castSucc κ, 0)) ++ [(Fin.last m, 0)] := by
    rw [finset_sort_insert_last U, List.map_append, List.map_map, List.map_singleton]
    rfl
  rw [hTsort]
  rw [local_conc_step1.2.2.2.2.1 (cauchyPairEntry (Fin.snoc ξ x))
    (cauchyPairEntry_skew_12 (Fin.snoc ξ x))]
  have hsign_ne : ((-1 : K) ^ ((uL.map fun κ => (Fin.castSucc κ, 0)).length *
      [(Fin.last m, 0)].length)) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine mul_ne_zero hsign_ne ?_
  -- Expand `pfaffianList` on `(Fin.last m, 0) :: (uL.map ...)`
  let tail := uL.map fun κ : Fin m => (Fin.castSucc κ, 0)
  have htail_len : tail.length = uL.length := List.length_map _
  have hpf_expand :
      pfaffianList (cauchyPairEntry (Fin.snoc ξ x)) ((Fin.last m, 0) :: tail) =
        ∑ j : Fin uL.length, (-1 : K) ^ j.1 * (x - ξ (uL.get j))⁻¹ * cOf j := by
    cases htl : tail with
    | nil =>
      have : tail.length = 0 := by simp [htl]
      omega
    | cons a rest =>
      rw [pfaffianList]
      have htl_len' : (a :: rest).length = uL.length := by rw [← htl]; exact htail_len
      refine Finset.sum_equiv (finCongr htl_len') (by simp) fun j _ => ?_
      have hval : (finCongr htl_len' j).1 = j.1 := rfl
      have hget : (a :: rest).get j = (Fin.castSucc (uL.get (finCongr htl_len' j)), 0) := by
        have h1 : (a :: rest).get j = tail.get (finCongr (by rw [htl]) j) := by
          simp [htl]
        rw [h1]
        simp [tail, List.get_eq_getElem]
      have hker : cauchyPairEntry (Fin.snoc ξ x) (Fin.last m, 0) ((a :: rest).get j) =
          (x - ξ (uL.get (finCongr htl_len' j)))⁻¹ := by
        rw [hget]
        unfold cauchyPairEntry cauchyKernel
        rw [if_neg (Fin.castSucc_ne_last _).symm]
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [if_neg (hx _)]
        simp
      have herase :
          pfaffianList (cauchyPairEntry (Fin.snoc ξ x)) ((a :: rest).eraseIdx j.1) =
            cOf (finCongr htl_len' j) := by
        have h1 : (a :: rest).eraseIdx j.1 =
            ((uL.eraseIdx (finCongr htl_len' j).1).map fun κ => (κ, 0)).map
              (fun p => (Fin.castSucc p.1, p.2)) := by
          have h2 : (a :: rest).eraseIdx j.1 = tail.eraseIdx j.1 :=
            congrArg (fun l => l.eraseIdx j.1) htl.symm
          rw [h2, hval]
          dsimp only [tail]
          rw [list_map_eraseIdx_12, List.map_map]
          rfl
        rw [h1, ← pfaffianList_map_pullback_12 (fun p : Fin m × ℕ => (Fin.castSucc p.1, p.2))]
        have hM : (fun a b : Fin m × ℕ =>
            cauchyPairEntry (Fin.snoc ξ x) (Fin.castSucc a.1, a.2) (Fin.castSucc b.1, b.2)) =
            cauchyPairEntry ξ := by
          funext a b
          unfold cauchyPairEntry
          by_cases hab : a.1 = b.1
          · simp [hab]
          · have hab' : Fin.castSucc a.1 ≠ Fin.castSucc b.1 :=
              fun heq => hab (Fin.castSucc_injective _ heq)
            simp [hab, hab']
        rw [hM, ← finset_sort_erase_get U (finCongr htl_len' j)]
      rw [hker, herase, hval]
  change pfaffianList (cauchyPairEntry (Fin.snoc ξ x)) ((Fin.last m, 0) :: tail) ≠ 0
  rw [hpf_expand]
  -- Multiply by `∏ i, (x - ξ (uL.get i))` to recover `P_U.eval x ≠ 0`
  intro hzero
  apply hPx
  have hrel :
      P_U.eval x =
        (∏ i : Fin uL.length, (x - ξ (uL.get i))) *
          ∑ j : Fin uL.length, (-1 : K) ^ j.1 * (x - ξ (uL.get j))⁻¹ * cOf j := by
    rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hsplit : (∏ i : Fin uL.length, (x - ξ (uL.get i))) =
        (x - ξ (uL.get j)) * ∏ i ∈ Finset.univ.erase j, (x - ξ (uL.get i)) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
    have hne : x - ξ (uL.get j) ≠ 0 := sub_ne_zero.mpr (hx _)
    rw [hsplit]
    calc
      (-1 : K) ^ j.1 * cOf j * ∏ i ∈ Finset.univ.erase j, (x - ξ (uL.get i))
        = ((x - ξ (uL.get j)) * (x - ξ (uL.get j))⁻¹) *
            ((-1 : K) ^ j.1 * cOf j * ∏ i ∈ Finset.univ.erase j, (x - ξ (uL.get i))) := by
          rw [mul_inv_cancel₀ hne, one_mul]
      _ = (x - ξ (uL.get j)) * (∏ i ∈ Finset.univ.erase j, (x - ξ (uL.get i))) *
            ((-1 : K) ^ j.1 * (x - ξ (uL.get j))⁻¹ * cOf j) := by ring
  rw [hrel, hzero, mul_zero]

private lemma choose_nonvanishing_xi {K : Type} [Field K] [Fintype K]
    (s_other ν : ℕ) (z : Fin s_other → K)
    (hcard : s_other + ν + ν * 2 ^ ν < Fintype.card K) :
    ∀ m : ℕ, m ≤ ν →
      ∃ ξ : Fin m → K,
        Function.Injective ξ ∧
        (∀ i : Fin s_other, ∀ κ : Fin m, z i ≠ ξ κ) ∧
        (∀ T : Finset (Fin m), T.card % 2 = 0 →
          pfaffianList (cauchyPairEntry ξ) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ κ => Fin.elim0 κ, ?_⟩
    intro T _
    have hT : T = ∅ := Finset.eq_empty_of_isEmpty T
    subst hT
    simp [pfaffianList]
  | succ m ih =>
    intro hm
    obtain ⟨ξ, hξ_inj, hξ_disj, hξ_pf⟩ := ih (by omega)
    let oddSets : Finset (Finset (Fin m)) :=
      Finset.univ.filter fun U : Finset (Fin m) => U.card % 2 = 1
    let polyOf : Finset (Fin m) → Polynomial K := fun U =>
      let uL := U.sort (· ≤ ·)
      ∑ j : Fin uL.length,
        Polynomial.C ((-1 : K) ^ j.1 *
          pfaffianList (cauchyPairEntry ξ)
            (((U.erase (uL.get j)).sort (· ≤ ·)).map fun κ => (κ, 0))) *
          ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (ξ (uL.get i)))
    let bad : Finset K :=
      Finset.univ.image z ∪ Finset.univ.image ξ ∪
        oddSets.biUnion (fun U => (polyOf U).roots.toFinset)
    have hbad_card : bad.card < Fintype.card K := by
      have h1 : (Finset.univ.image z).card ≤ s_other := by
        simpa using Finset.card_image_le (f := z) (s := Finset.univ)
      have h2 : (Finset.univ.image ξ).card ≤ m := by
        simpa using Finset.card_image_le (f := ξ) (s := Finset.univ)
      have h3 : (oddSets.biUnion (fun U => (polyOf U).roots.toFinset)).card ≤ ν * 2 ^ ν := by
        calc
          (oddSets.biUnion (fun U => (polyOf U).roots.toFinset)).card
            ≤ ∑ U ∈ oddSets, (polyOf U).roots.toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _U ∈ oddSets, ν := by
              refine Finset.sum_le_sum fun U hU => ?_
              have hU_odd : U.card % 2 = 1 := (Finset.mem_filter.mp hU).2
              have hdeg : (polyOf U).natDegree < m :=
                (pfaffianList_snoc_last_poly ξ hξ_inj U hU_odd hξ_pf).2.1
              calc
                (polyOf U).roots.toFinset.card ≤ (polyOf U).roots.card := Multiset.toFinset_card_le _
                _ ≤ (polyOf U).natDegree := Polynomial.card_roots' _
                _ ≤ ν := by omega
          _ = oddSets.card * ν := by simp
          _ ≤ 2 ^ m * ν := by
              refine Nat.mul_le_mul_right ν ?_
              calc
                oddSets.card ≤ (Finset.univ : Finset (Finset (Fin m))).card :=
                  Finset.card_le_card (Finset.subset_univ _)
                _ = 2 ^ m := by simp [Fintype.card_finset]
          _ ≤ 2 ^ ν * ν := Nat.mul_le_mul_right ν (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ = ν * 2 ^ ν := by ring
      have h4 : bad.card ≤ (Finset.univ.image z).card + (Finset.univ.image ξ).card +
          (oddSets.biUnion (fun U => (polyOf U).roots.toFinset)).card := by
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      omega
    have hex : ∃ x : K, x ∉ bad := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset K) ⊆ bad := fun x _ => hall x
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      omega
    obtain ⟨x, hx_not⟩ := hex
    have hx_z : ∀ i : Fin s_other, z i ≠ x := fun i heq =>
      hx_not (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩)))
    have hx_ξ : ∀ κ : Fin m, x ≠ ξ κ := fun κ heq =>
      hx_not (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨κ, Finset.mem_univ _, heq.symm⟩)))
    let ξ' : Fin (m + 1) → K := Fin.snoc ξ x
    refine ⟨ξ', ?_, ?_, ?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · refine Fin.lastCases (fun _ => rfl) (fun b' hab => ?_) b
        simp only [ξ', Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact (hx_ξ b' hab).elim
      · refine Fin.lastCases (fun hab => ?_) (fun b' hab => ?_) b
        · simp only [ξ', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact (hx_ξ a' hab.symm).elim
        · simp only [ξ', Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hξ_inj hab)
    · intro i κ
      refine Fin.lastCases ?_ (fun κ' => ?_) κ
      · simpa [ξ'] using hx_z i
      · simpa [ξ'] using hξ_disj i κ'
    · intro T hT_even
      by_cases hlast : Fin.last m ∈ T
      · let U : Finset (Fin m) := Finset.univ.filter fun a' : Fin m => a'.castSucc ∈ T
        have hTU : T = insert (Fin.last m) (U.map Fin.castSuccEmb) := by
          ext a
          refine Fin.lastCases ?_ (fun a' => ?_) a
          · simp [hlast]
          · simp [U, Fin.castSucc_ne_last, (Fin.castSucc_injective m).eq_iff]
        have hU_card : U.card = T.card - 1 := by
          have h1 : (U.map Fin.castSuccEmb).card = U.card := Finset.card_map _
          have hnot : Fin.last m ∉ U.map Fin.castSuccEmb := by
            simp [Fin.castSucc_ne_last]
          have h2 : T.card = (U.map Fin.castSuccEmb).card + 1 := by
            rw [hTU, Finset.card_insert_of_notMem hnot]
          omega
        have hU_odd : U.card % 2 = 1 := by
          have hposT : 1 ≤ T.card := Finset.one_le_card.mpr ⟨Fin.last m, hlast⟩
          omega
        have hpoly := pfaffianList_snoc_last_poly ξ hξ_inj U hU_odd hξ_pf
        have hPx : (polyOf U).eval x ≠ 0 := by
          intro h0
          apply hx_not
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨U, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_odd⟩
          · rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly.1]
            exact h0
        rw [hTU]
        exact hpoly.2.2 x hx_ξ hPx
      · let U : Finset (Fin m) := Finset.univ.filter fun a' : Fin m => a'.castSucc ∈ T
        have hTU : T = U.map Fin.castSuccEmb := by
          ext a
          refine Fin.lastCases ?_ (fun a' => ?_) a
          · simp [hlast, Fin.castSucc_ne_last]
          · simp [U, (Fin.castSucc_injective m).eq_iff]
        have hU_even : U.card % 2 = 0 := by
          have : T.card = U.card := by rw [hTU, Finset.card_map]
          omega
        have hsort : T.sort (· ≤ ·) = (U.sort (· ≤ ·)).map Fin.castSucc := by
          rw [hTU]
          refine finset_sort_eq_of_sorted _ _ ?_ ?_ ?_
          · rw [List.pairwise_map]
            exact (U.pairwise_sort (· ≤ ·)).imp fun {a b} hab => Fin.castSucc_le_castSucc_iff.mpr hab
          · exact (U.sort_nodup (· ≤ ·)).map (Fin.castSucc_injective m)
          · intro x; simp [Finset.mem_sort]
        rw [hsort, List.map_map]
        have hpull :
            ((U.sort (· ≤ ·)).map ((fun κ => (κ, 0)) ∘ Fin.castSucc)) =
              ((U.sort (· ≤ ·)).map fun κ => (κ, 0)).map (fun p => (Fin.castSucc p.1, p.2)) := by
          rw [List.map_map]; rfl
        rw [hpull, ← pfaffianList_map_pullback_12 (fun p : Fin m × ℕ => (Fin.castSucc p.1, p.2))]
        have hM : (fun a b : Fin m × ℕ =>
            cauchyPairEntry ξ' (Fin.castSucc a.1, a.2) (Fin.castSucc b.1, b.2)) =
            cauchyPairEntry ξ := by
          funext a b
          unfold cauchyPairEntry
          by_cases hab : a.1 = b.1
          · simp [hab]
          · have hab' : Fin.castSucc a.1 ≠ Fin.castSucc b.1 :=
              fun heq => hab (Fin.castSucc_injective _ heq)
            simp [hab, hab', ξ']
        rw [hM]
        exact hξ_pf U hU_even

private lemma part12a_nonvanishing_field
    (p : ℕ) [Fact (Nat.Prime p)] (s_other ν e_P e_b : ℕ) :
    ∃ (k₁ : Type) (_instF : Field k₁) (_instFin : Fintype k₁) (_instAlg : Algebra (ZMod p) k₁)
      (pts : Fin (s_other + ν) → k₁),
      Function.Injective pts ∧
      Module.finrank (ZMod p) k₁ ≤ Nat.log p (s_other + ν + ν * 2 ^ ν + 3) + 2 ∧
      let ξ : Fin ν → k₁ := fun κ => pts (Fin.natAdd s_other κ)
      (∀ T : Finset (Fin ν), T.card % 2 = 0 →
        pfaffianList (cauchyPairEntry ξ) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) ∧
      (∀ T : Finset (Fin ν), T.card % 2 = 0 →
        pfaffianList (cauchyPairEntry (fun κ => (ξ κ) ^ (p ^ e_b)))
          ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) ∧
      (∀ T : Finset (Fin ν), T.card % 2 = 0 →
        pfaffianList (cauchyPairEntry (fun κ => (ξ κ) ^ (p ^ e_P)))
          ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) := by
  have hp : Nat.Prime p := Fact.out
  let M : ℕ := s_other + ν + ν * 2 ^ ν + 3
  let n : ℕ := Nat.log p M + 2
  have hn_pos : n ≠ 0 := by omega
  let k₁ : Type := GaloisField p n
  let instFin : Fintype k₁ := Fintype.ofFinite k₁
  have hcard : Fintype.card k₁ = p ^ n := by
    simpa [k₁] using GaloisField.card p n hn_pos
  have hlt1 : M < p ^ (Nat.log p M + 1) := Nat.lt_pow_succ_log_self hp.one_lt M
  have hle2 : p ^ (Nat.log p M + 1) ≤ p ^ n := Nat.pow_le_pow_right hp.pos (by omega)
  have hcard_gt : s_other + ν + ν * 2 ^ ν < Fintype.card k₁ := by omega
  have hs_le : s_other ≤ Fintype.card k₁ := by omega
  let z : Fin s_other → k₁ := fun i => (Fintype.equivFin k₁).symm (Fin.castLE hs_le i)
  have hz_inj : Function.Injective z :=
    (Fintype.equivFin k₁).symm.injective.comp (Fin.castLE_injective hs_le)
  obtain ⟨ξ, hξ_inj, hdisj, hξ_pf⟩ := choose_nonvanishing_xi s_other ν z hcard_gt ν (le_refl ν)
  let pts : Fin (s_other + ν) → k₁ := Fin.append z ξ
  have hpts_inj : Function.Injective pts := by
    intro a b
    refine Fin.addCases (fun a' => ?_) (fun a' => ?_) a
    · refine Fin.addCases (fun b' hab => ?_) (fun b' hab => ?_) b
      · simp only [pts, Fin.append_left] at hab; exact congrArg (Fin.castAdd ν) (hz_inj hab)
      · simp only [pts, Fin.append_left, Fin.append_right] at hab
        exact (hdisj a' b' hab).elim
    · refine Fin.addCases (fun b' hab => ?_) (fun b' hab => ?_) b
      · simp only [pts, Fin.append_left, Fin.append_right] at hab
        exact (hdisj b' a' hab.symm).elim
      · simp only [pts, Fin.append_right] at hab; exact congrArg (Fin.natAdd s_other) (hξ_inj hab)
  have hfinrank : Module.finrank (ZMod p) k₁ = n := by
    have h1 : Fintype.card k₁ = (Fintype.card (ZMod p)) ^ Module.finrank (ZMod p) k₁ :=
      Module.card_eq_pow_finrank
    rw [hcard, ZMod.card p] at h1
    exact (Nat.pow_right_injective hp.two_le h1).symm
  refine ⟨k₁, inferInstance, instFin, inferInstance, pts, hpts_inj,
    by dsimp only [n, M] at hfinrank; omega, ?_, ?_, ?_⟩
  · intro T hT
    have hξeq : (fun κ => pts (Fin.natAdd s_other κ)) = ξ := by
      funext κ; simp [pts]
    rw [hξeq]
    exact hξ_pf T hT
  · intro T hT
    have hξeq : (fun κ => (pts (Fin.natAdd s_other κ)) ^ (p ^ e_b)) =
        fun κ => (ξ κ) ^ (p ^ e_b) := by
      funext κ; simp [pts]
    rw [hξeq, pfaffianList_frobPow_12 p ξ e_b]
    exact pow_ne_zero _ (hξ_pf T hT)
  · intro T hT
    have hξeq : (fun κ => (pts (Fin.natAdd s_other κ)) ^ (p ^ e_P)) =
        fun κ => (ξ κ) ^ (p ^ e_P) := by
      funext κ; simp [pts]
    rw [hξeq, pfaffianList_frobPow_12 p ξ e_P]
    exact pow_ne_zero _ (hξ_pf T hT)

/-! ## Section 2: Cascade arithmetic package (12b) -/

private lemma nat_sq_sum_le_card_mul_sum_sq {α : Type} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hcross : 2 * f a * ∑ x ∈ s, f x ≤ s.card * (f a) ^ 2 + ∑ x ∈ s, (f x) ^ 2 := by
      rw [Finset.mul_sum]
      calc
        ∑ x ∈ s, 2 * f a * f x
          ≤ ∑ x ∈ s, ((f a) ^ 2 + (f x) ^ 2) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rcases le_total (f a) (f x) with hle | hle
            · have : (f x - f a) ^ 2 ≥ 0 := Nat.zero_le _
              have h1 : (f a) ^ 2 + (f x) ^ 2 = 2 * f a * f x + (f x - f a) ^ 2 := by
                zify [hle]; ring
              omega
            · have h1 : (f a) ^ 2 + (f x) ^ 2 = 2 * f a * f x + (f a - f x) ^ 2 := by
                zify [hle]; ring
              omega
        _ = s.card * (f a) ^ 2 + ∑ x ∈ s, (f x) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    nlinarith

private lemma part12b_chunk_sqrt (M_ch r_ch : ℕ) (E : Fin M_ch → ℕ) :
    (∑ j : Fin M_ch, (3 * Nat.sqrt (r_ch * E j) + 3)) ≤
      3 * Nat.sqrt (M_ch * r_ch * ∑ j : Fin M_ch, E j) + 3 * M_ch := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    mul_comm M_ch 3]
  refine Nat.add_le_add_right (Nat.mul_le_mul_left 3 ?_) _
  rw [Nat.le_sqrt]
  have hcs : (∑ j : Fin M_ch, Nat.sqrt (r_ch * E j)) ^ 2 ≤
      M_ch * ∑ j : Fin M_ch, (Nat.sqrt (r_ch * E j)) ^ 2 := by
    have := nat_sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin M_ch))
      (fun j => Nat.sqrt (r_ch * E j))
    simpa [Finset.card_fin] using this
  have hsq : ∑ j : Fin M_ch, (Nat.sqrt (r_ch * E j)) ^ 2 ≤ r_ch * ∑ j : Fin M_ch, E j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simpa [sq] using Nat.sqrt_le (r_ch * E j)
  calc
    (∑ j : Fin M_ch, Nat.sqrt (r_ch * E j)) * (∑ j : Fin M_ch, Nat.sqrt (r_ch * E j))
      = (∑ j : Fin M_ch, Nat.sqrt (r_ch * E j)) ^ 2 := by ring
    _ ≤ M_ch * ∑ j : Fin M_ch, (Nat.sqrt (r_ch * E j)) ^ 2 := hcs
    _ ≤ M_ch * (r_ch * ∑ j : Fin M_ch, E j) := Nat.mul_le_mul_left M_ch hsq
    _ = M_ch * r_ch * ∑ j : Fin M_ch, E j := by ring

private lemma part12b_kmark_widths (g ℓ_ar D F b P M_ch T R_blk : ℕ)
    (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ_ar) (hD : max (1000 * (g + 1) ^ 2 + 10000) (4 * 10 ^ 10) ≤ D)
    (hMch : M_ch = D ^ (2 * (ℓ_ar + 1) + 10))
    (hF : max (D ^ (1000 * (ℓ_ar + 2))) (10000 * (g + 1) * D) ≤ F)
    (_hRblk : 1 ≤ R_blk) (hb : 1 ≤ b) (hbFP : b = F * P)
    (hRaT : R_blk * M_ch * b * F ^ 3 ≤ T)
    (hT0 : 2 * F ^ 3 * b * M_ch * D ^ (2 * (ℓ_ar + 1) + 25) ≤ T) :
    let c : ℕ := 2 * (ℓ_ar + 1) + 25
    let a_sc : ℕ := F ^ 3
    let R' : ℕ := R_blk * M_ch
    let R : ℕ := R' * b
    let H_en : ℕ := R * a_sc ^ 2
    let w_min : ℕ := (T + D ^ c - 1) / D ^ c
    let E_cell_cap : ℕ := (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en
    let K_mark : ℕ := 650000 * g * D ^ 2
    1000 ≤ w_min ∧
    3 * M_ch ≤ w_min ∧
    (∀ E_odd : ℕ, F * E_odd ≤ E_cell_cap →
      1000 * (K_mark + 1) * (3 * Nat.sqrt (2 * (R_blk * b) * E_odd) + 3) ≤ w_min) ∧
    (∀ E_B : ℕ, E_B ≤ P * E_cell_cap →
      1000 * (K_mark + 1) * (3 * Nat.sqrt (2 * R_blk * E_B) + 3) ≤ w_min) := by
  intro c a_sc R' R H_en w_min E_cell_cap K_mark
  have hD1 : 1000 * (g + 1) ^ 2 + 10000 ≤ D := le_trans (le_max_left _ _) hD
  have hD2 : 4 * 10 ^ 10 ≤ D := le_trans (le_max_right _ _) hD
  have hD_pos : 0 < D := by omega
  have hDc_pos : 0 < D ^ c := pow_pos hD_pos c
  have hF_pow : D ^ (1000 * (ℓ_ar + 2)) ≤ F := le_trans (le_max_left _ _) hF
  have hF_lin : 10000 * (g + 1) * D ≤ F := le_trans (le_max_right _ _) hF
  have hF_ge_D : D ≤ F := by nlinarith
  have hMch_pos : 1 ≤ M_ch := by rw [hMch]; exact Nat.one_le_pow _ _ hD_pos
  have hw_ge_div : T / D ^ c ≤ w_min := Nat.div_le_div_right (by omega)
  have hT_div : 2 * a_sc * b * M_ch ≤ T / D ^ c := by
    rw [Nat.le_div_iff_mul_le hDc_pos]; exact hT0
  have ha_ge : 1000 ≤ a_sc := by
    have hF10 : 10 ≤ F := by omega
    calc 1000 = 10 ^ 3 := by norm_num
      _ ≤ F ^ 3 := Nat.pow_le_pow_left hF10 3
  have h1000 : 1000 ≤ w_min := by
    have h1 : 2000 ≤ 2 * a_sc * b * M_ch := by
      calc 2000 = 2 * 1000 * 1 * 1 := by norm_num
        _ ≤ 2 * a_sc * b * M_ch :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha_ge) hb) hMch_pos
    omega
  have h3M : 3 * M_ch ≤ w_min := by
    have h1 : 3 * M_ch ≤ 2 * a_sc * b * M_ch := by
      refine Nat.mul_le_mul_right M_ch ?_
      calc 3 ≤ 2 * 1000 * 1 := by norm_num
        _ ≤ 2 * a_sc * b := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha_ge) hb
    omega
  -- Shared bound: `F * X ≤ 2 * (R_blk * b) * E_cell_cap → 1000 * (K_mark + 1) * (3 * sqrt X + 3) ≤ w_min`
  have hK_le : K_mark + 1 ≤ D ^ 4 := by
    have hgD : g ≤ D := by
      have : g ≤ 1000 * (g + 1) ^ 2 := by nlinarith
      omega
    have h65 : 650000 * g + 1 ≤ D ^ 2 := by
      have h1 : 650000 * g + 1 ≤ 650001 * D := by omega
      have h2 : 650001 * D ≤ D * D := Nat.mul_le_mul_right D (by omega)
      simpa [sq] using le_trans h1 h2
    dsimp only [K_mark]
    calc
      650000 * g * D ^ 2 + 1 ≤ 650000 * g * D ^ 2 + D ^ 2 :=
        Nat.add_le_add_left (by exact Nat.one_le_pow 2 D hD_pos) _
      _ = (650000 * g + 1) * D ^ 2 := by ring
      _ ≤ D ^ 2 * D ^ 2 := Nat.mul_le_mul_right _ h65
      _ = D ^ 4 := by ring
  have h6K_le : 6000 * (K_mark + 1) ≤ D ^ 5 := by
    calc
      6000 * (K_mark + 1) ≤ 6000 * D ^ 4 := Nat.mul_le_mul_left _ hK_le
      _ ≤ D * D ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = D ^ 5 := by ring
  have h3K_le_half : 3000 * (K_mark + 1) ≤ w_min / 2 := by
    have hD5_le_F : D ^ 5 ≤ F := by
      calc
        D ^ 5 ≤ D ^ (1000 * (ℓ_ar + 2)) := Nat.pow_le_pow_right hD_pos (by omega)
        _ ≤ F := hF_pow
    have hF_le_a : F ≤ a_sc := by
      calc F = F ^ 1 := (pow_one F).symm
        _ ≤ F ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h1 : 6000 * (K_mark + 1) ≤ 2 * a_sc * b * M_ch := by
      have h2 : a_sc ≤ 2 * a_sc * b * M_ch := by
        calc a_sc = 1 * a_sc * 1 * 1 := by ring
          _ ≤ 2 * a_sc * b * M_ch :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right a_sc (by norm_num)) hb) hMch_pos
      exact le_trans (le_trans h6K_le (le_trans hD5_le_F hF_le_a)) h2
    omega
  have hshared : ∀ X : ℕ, F * X ≤ 2 * (R_blk * b) * E_cell_cap →
      1000 * (K_mark + 1) * (3 * Nat.sqrt X + 3) ≤ w_min := by
    intro X hX
    have hstep1 : 1000 * (K_mark + 1) * (3 * Nat.sqrt X) ≤ w_min / 2 := by
      have hw_half : T / (2 * D ^ c) ≤ w_min / 2 := by
        calc
          T / (2 * D ^ c) = T / D ^ c / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm]
          _ ≤ w_min / 2 := Nat.div_le_div_right hw_ge_div
      -- Show `3000 * (K_mark + 1) * sqrt X ≤ T / (2 * D^c)`, i.e. `6000 * (K_mark + 1) * D^c * sqrt X ≤ T`
      refine le_trans ?_ hw_half
      rw [Nat.le_div_iff_mul_le (by positivity : 0 < 2 * D ^ c)]
      -- Prove `(3000 * (K_mark + 1) * sqrt X * (2 * D^c))^2 * F ≤ T^2 * F`
      have hsq : (6000 * (K_mark + 1) * D ^ c) ^ 2 * (F * X) ≤ F * T ^ 2 := by
        have hcoef : 2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 ≤ D ^ 4 := by
          have hg2 : 1000 * (g + 1) ^ 2 ≤ D := by omega
          have h1 : 2 * (1 + 5 * g) * (g + 1) * 700000 ≤ 8400 * (1000 * (g + 1) ^ 2) := by
            have h1a : 1 + 5 * g ≤ 6 * (g + 1) := by omega
            have h1b : (1 + 5 * g) * (g + 1) ≤ 6 * (g + 1) ^ 2 := by
              calc (1 + 5 * g) * (g + 1) ≤ 6 * (g + 1) * (g + 1) := Nat.mul_le_mul_right _ h1a
                _ = 6 * (g + 1) ^ 2 := by ring
            calc 2 * (1 + 5 * g) * (g + 1) * 700000
                = 1400000 * ((1 + 5 * g) * (g + 1)) := by ring
              _ ≤ 1400000 * (6 * (g + 1) ^ 2) := Nat.mul_le_mul_left _ h1b
              _ = 8400 * (1000 * (g + 1) ^ 2) := by ring
          have h2 : 8400 * D ≤ D ^ 2 := by
            calc 8400 * D ≤ D * D := Nat.mul_le_mul_right D (by omega)
              _ = D ^ 2 := (sq D).symm
          calc
            2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2
              ≤ 8400 * (1000 * (g + 1) ^ 2) * D ^ 2 := Nat.mul_le_mul_right _ h1
            _ ≤ 8400 * D * D ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg2)
            _ ≤ D ^ 2 * D ^ 2 := Nat.mul_le_mul_right _ h2
            _ = D ^ 4 := by ring
        have hbig : (6000 * (K_mark + 1) * D ^ c) ^ 2 *
            (2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2) ≤ F := by
          have hexp : 10 + 2 * c + 4 ≤ 1000 * (ℓ_ar + 2) := by
            dsimp only [c]; omega
          calc
            (6000 * (K_mark + 1) * D ^ c) ^ 2 * (2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2)
              ≤ (D ^ 5 * D ^ c) ^ 2 * D ^ 4 :=
                Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h6K_le) 2) hcoef
            _ = D ^ (10 + 2 * c + 4) := by ring
            _ ≤ D ^ (1000 * (ℓ_ar + 2)) := Nat.pow_le_pow_right hD_pos hexp
            _ ≤ F := hF_pow
        have hRa_sq : (R_blk * b) ^ 2 * M_ch ^ 2 * F ^ 6 ≤ T ^ 2 := by
          have : (R_blk * b) ^ 2 * M_ch ^ 2 * F ^ 6 = (R_blk * M_ch * b * F ^ 3) ^ 2 := by ring
          rw [this]
          exact Nat.pow_le_pow_left hRaT 2
        have hFX_eq : 2 * (R_blk * b) * E_cell_cap =
            (2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2) * ((R_blk * b) ^ 2 * M_ch * F ^ 6) := by
          dsimp only [E_cell_cap, H_en, R, R', a_sc]; ring
        have hM_le_sq : M_ch ≤ M_ch ^ 2 := by
          calc M_ch = M_ch * 1 := (mul_one M_ch).symm
            _ ≤ M_ch * M_ch := Nat.mul_le_mul_left M_ch hMch_pos
            _ = M_ch ^ 2 := (sq M_ch).symm
        calc
          (6000 * (K_mark + 1) * D ^ c) ^ 2 * (F * X)
            ≤ (6000 * (K_mark + 1) * D ^ c) ^ 2 * (2 * (R_blk * b) * E_cell_cap) :=
              Nat.mul_le_mul_left _ hX
          _ = ((6000 * (K_mark + 1) * D ^ c) ^ 2 *
                (2 * (1 + 5 * g) * (g + 1) * 700000 * D ^ 2)) *
                ((R_blk * b) ^ 2 * M_ch * F ^ 6) := by rw [hFX_eq]; ring
          _ ≤ F * ((R_blk * b) ^ 2 * M_ch * F ^ 6) := Nat.mul_le_mul_right _ hbig
          _ ≤ F * ((R_blk * b) ^ 2 * M_ch ^ 2 * F ^ 6) := by
              refine Nat.mul_le_mul_left F ?_
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM_le_sq)
          _ ≤ F * T ^ 2 := Nat.mul_le_mul_left F hRa_sq
      have hF_pos : 0 < F := by omega
      have hsq2 : (1000 * (K_mark + 1) * (3 * Nat.sqrt X) * (2 * D ^ c)) ^ 2 ≤ T ^ 2 := by
        refine Nat.le_of_mul_le_mul_left ?_ hF_pos
        calc
          F * (1000 * (K_mark + 1) * (3 * Nat.sqrt X) * (2 * D ^ c)) ^ 2
            = (6000 * (K_mark + 1) * D ^ c) ^ 2 * (F * (Nat.sqrt X * Nat.sqrt X)) := by ring
          _ ≤ (6000 * (K_mark + 1) * D ^ c) ^ 2 * (F * X) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sqrt_le X))
          _ ≤ F * T ^ 2 := hsq
      exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq2
    have hmul : 1000 * (K_mark + 1) * (3 * Nat.sqrt X + 3) =
        1000 * (K_mark + 1) * (3 * Nat.sqrt X) + 3000 * (K_mark + 1) := by ring
    rw [hmul]
    calc
      1000 * (K_mark + 1) * (3 * Nat.sqrt X) + 3000 * (K_mark + 1)
        ≤ w_min / 2 + w_min / 2 := Nat.add_le_add hstep1 h3K_le_half
      _ ≤ w_min := by omega
  refine ⟨h1000, h3M, ?_, ?_⟩
  · intro E_odd hE
    refine hshared (2 * (R_blk * b) * E_odd) ?_
    calc
      F * (2 * (R_blk * b) * E_odd) = 2 * (R_blk * b) * (F * E_odd) := by ring
      _ ≤ 2 * (R_blk * b) * E_cell_cap := Nat.mul_le_mul_left _ hE
  · intro E_B hE
    refine hshared (2 * R_blk * E_B) ?_
    calc
      F * (2 * R_blk * E_B) ≤ F * (2 * R_blk * (P * E_cell_cap)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE)
      _ = 2 * (R_blk * (F * P)) * E_cell_cap := by ring
      _ = 2 * (R_blk * b) * E_cell_cap := by rw [← hbFP]

private lemma part12b_global_counts
    (g D W T H_en N_cross N_exp_hop N_exp_heavy nOcc : ℕ)
    (hg : 1 ≤ g) (hT : 1 ≤ T) (hD : max (1000 * (g + 1) ^ 2 + 10000) (4 * 10 ^ 10) ≤ D)
    (hNc : T * N_cross ≤ 17688 * D * W)
    (hNhop : D ^ 4 * N_exp_hop ≤ N_cross)
    (hNheavy : T * (N_exp_heavy * (5 * g * 500000 * D ^ 2)) ≤ (1 + 5 * g) * 168 * W)
    (hnOcc : nOcc ≤ W / (D * T))
    (hSmall : W < D * T → N_cross = 0) :
    let E_cell_cap : ℕ := (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en
    nOcc + N_exp_hop + N_exp_heavy ≤ 2 * (W / (D * T)) ∧
    T * (N_exp_hop * ((2 * g + 1) * 1650000 * D ^ 2 * H_en)) ≤ (1 + 5 * g) * W * H_en ∧
    N_cross + g * (W / (D * T)) ≤ 650000 * g * D * (W / T) ∧
    ((2 * g + 1) * 1150000 * D ^ 2 + g * 650000 * D ^ 2 + 323208 * D ^ 2 + 100 * D + 2) * H_en ≤ E_cell_cap ∧
    (1 + 5 * g) * (323208 * D ^ 2 + 100 * D + 2 + g * 650000 * D ^ 2) * H_en ≤ E_cell_cap := by
  intro E_cell_cap
  have hD2 : 4 * 10 ^ 10 ≤ D := le_trans (le_max_right _ _) hD
  have hDT_pos : 0 < D * T := Nat.mul_pos (by omega) hT
  have hhop_half : 2 * N_exp_hop * (D * T) ≤ W := by
    have h1 : D ^ 4 * (T * N_exp_hop) ≤ 17688 * D * W := by
      calc
        D ^ 4 * (T * N_exp_hop) = T * (D ^ 4 * N_exp_hop) := by ring
        _ ≤ T * N_cross := Nat.mul_le_mul_left T hNhop
        _ ≤ 17688 * D * W := hNc
    have h2 : 17688 * D * (2 * N_exp_hop * (D * T)) ≤ 17688 * D * W := by
      have h3 : 2 * 17688 * D ^ 2 ≤ D ^ 4 := by
        have h3a : 2 * 17688 ≤ D ^ 2 := by
          calc 2 * 17688 ≤ D := by omega
            _ = D ^ 1 := (pow_one D).symm
            _ ≤ D ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)
        calc 2 * 17688 * D ^ 2 ≤ D ^ 2 * D ^ 2 := Nat.mul_le_mul_right _ h3a
          _ = D ^ 4 := by ring
      calc
        17688 * D * (2 * N_exp_hop * (D * T)) = (2 * 17688 * D ^ 2) * (T * N_exp_hop) := by ring
        _ ≤ D ^ 4 * (T * N_exp_hop) := Nat.mul_le_mul_right _ h3
        _ ≤ 17688 * D * W := h1
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  have hheavy_half : 2 * N_exp_heavy * (D * T) ≤ W := by
    have h1 : 2 * (1 + 5 * g) * 168 ≤ 5 * g * 500000 * D := by nlinarith
    have h2 : ((1 + 5 * g) * 168) * (2 * N_exp_heavy * (D * T)) ≤ ((1 + 5 * g) * 168) * W := by
      calc
        ((1 + 5 * g) * 168) * (2 * N_exp_heavy * (D * T))
          = (2 * (1 + 5 * g) * 168) * (N_exp_heavy * D * T) := by ring
        _ ≤ (5 * g * 500000 * D) * (N_exp_heavy * D * T) := Nat.mul_le_mul_right _ h1
        _ = T * (N_exp_heavy * (5 * g * 500000 * D ^ 2)) := by ring
        _ ≤ (1 + 5 * g) * 168 * W := hNheavy
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  have hfrz : nOcc + N_exp_hop + N_exp_heavy ≤ 2 * (W / (D * T)) := by
    have hsum : (N_exp_hop + N_exp_heavy) * (D * T) ≤ W := by
      have : 2 * ((N_exp_hop + N_exp_heavy) * (D * T)) ≤ 2 * W := by
        calc
          2 * ((N_exp_hop + N_exp_heavy) * (D * T))
            = 2 * N_exp_hop * (D * T) + 2 * N_exp_heavy * (D * T) := by ring
          _ ≤ W + W := Nat.add_le_add hhop_half hheavy_half
          _ = 2 * W := by ring
      omega
    have hdiv : N_exp_hop + N_exp_heavy ≤ W / (D * T) := (Nat.le_div_iff_mul_le hDT_pos).mpr hsum
    omega
  have hhop_en : T * (N_exp_hop * ((2 * g + 1) * 1650000 * D ^ 2 * H_en)) ≤
      (1 + 5 * g) * W * H_en :=
    (local_conc_step11.2.2.2.2.2.2.2 D g W T H_en N_cross N_exp_hop hg hT hD2 hNc hNhop).2.1
  have hrel : N_cross + g * (W / (D * T)) ≤ 650000 * g * D * (W / T) := by
    by_cases hlt : W < D * T
    · rw [hSmall hlt, Nat.div_eq_of_lt hlt]; simp
    · have hge : D * T ≤ W := Nat.le_of_not_lt hlt
      have hTW : T ≤ W := le_trans (Nat.le_mul_of_pos_left T (by omega)) hge
      have hWT_pos : 1 ≤ W / T := (Nat.le_div_iff_mul_le hT).mpr (by simpa using hTW)
      have hW_le : W ≤ 2 * T * (W / T) := by
        have hmod : W = T * (W / T) + W % T := (Nat.div_add_mod W T).symm
        have hrem : W % T < T := Nat.mod_lt W hT
        nlinarith
      have hNc_le : N_cross ≤ 35376 * D * (W / T) := by
        refine Nat.le_of_mul_le_mul_left ?_ hT
        calc
          T * N_cross ≤ 17688 * D * W := hNc
          _ ≤ 17688 * D * (2 * T * (W / T)) := Nat.mul_le_mul_left _ hW_le
          _ = T * (35376 * D * (W / T)) := by ring
      have hdiv_le : W / (D * T) ≤ W / T := by
        rw [mul_comm, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_self _ _
      calc
        N_cross + g * (W / (D * T))
          ≤ 35376 * D * (W / T) + g * (W / T) := Nat.add_le_add hNc_le (Nat.mul_le_mul_left g hdiv_le)
        _ = (35376 * D + g) * (W / T) := by ring
        _ ≤ (650000 * g * D) * (W / T) := Nat.mul_le_mul_right _ (by nlinarith)
  have hcap1 : ((2 * g + 1) * 1150000 * D ^ 2 + g * 650000 * D ^ 2 +
      323208 * D ^ 2 + 100 * D + 2) * H_en ≤ E_cell_cap := by
    dsimp only [E_cell_cap]
    refine Nat.mul_le_mul_right H_en ?_
    have hD100 : 100 * D + 2 ≤ D ^ 2 := by
      have : 101 * D ≤ D * D := Nat.mul_le_mul_right D (by omega)
      have : 2 ≤ D := by omega
      nlinarith
    have hcoef : (2 * g + 1) * 1150000 + g * 650000 + 323208 + 1 ≤
        (1 + 5 * g) * (g + 1) * 700000 := by nlinarith
    calc
      (2 * g + 1) * 1150000 * D ^ 2 + g * 650000 * D ^ 2 + 323208 * D ^ 2 + 100 * D + 2
        ≤ (2 * g + 1) * 1150000 * D ^ 2 + g * 650000 * D ^ 2 + 323208 * D ^ 2 + D ^ 2 := by omega
      _ = ((2 * g + 1) * 1150000 + g * 650000 + 323208 + 1) * D ^ 2 := by ring
      _ ≤ ((1 + 5 * g) * (g + 1) * 700000) * D ^ 2 := Nat.mul_le_mul_right _ hcoef
      _ = (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 := by ring
  have hcap2 : (1 + 5 * g) * (323208 * D ^ 2 + 100 * D + 2 + g * 650000 * D ^ 2) * H_en ≤
      E_cell_cap := by
    dsimp only [E_cell_cap]
    refine Nat.mul_le_mul_right H_en ?_
    have hD100 : 100 * D + 2 ≤ D ^ 2 := by
      have : 101 * D ≤ D * D := Nat.mul_le_mul_right D (by omega)
      have : 2 ≤ D := by omega
      nlinarith
    have hcoef : 323208 + 1 + g * 650000 ≤ (g + 1) * 700000 := by omega
    have hinner : 323208 * D ^ 2 + 100 * D + 2 + g * 650000 * D ^ 2 ≤
        (g + 1) * 700000 * D ^ 2 := by
      calc
        323208 * D ^ 2 + 100 * D + 2 + g * 650000 * D ^ 2
          ≤ 323208 * D ^ 2 + D ^ 2 + g * 650000 * D ^ 2 := by omega
        _ = (323208 + 1 + g * 650000) * D ^ 2 := by ring
        _ ≤ ((g + 1) * 700000) * D ^ 2 := Nat.mul_le_mul_right _ hcoef
        _ = (g + 1) * 700000 * D ^ 2 := by ring
    calc
      (1 + 5 * g) * (323208 * D ^ 2 + 100 * D + 2 + g * 650000 * D ^ 2)
        ≤ (1 + 5 * g) * ((g + 1) * 700000 * D ^ 2) := Nat.mul_le_mul_left _ hinner
      _ = (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 := by ring
  exact ⟨hfrz, hhop_en, hrel, hcap1, hcap2⟩

private lemma part12b_cell_init_energy
    (g D R T a_sc m : ℕ) (degV qV : Fin m → ℕ)
    (_hg : 1 ≤ g) (_hD : 1 ≤ D) (hR : 1 ≤ R) (_hT : 1 ≤ T) (_ha : 1 ≤ a_sc)
    (hT_le : T ≤ 2 * R * a_sc) (ha_ge : 10000 * (g + 1) * D ≤ a_sc)
    (hm : m ≤ 100 * D)
    (hdeg_sum : (∑ i : Fin m, degV i) ≤ 100 * D * T)
    (hqV : ∀ i : Fin m, qV i ≤ degV i / R + 100 * (g + 1) * D) :
    (∑ i : Fin m, 8 * R * (qV i) ^ 2) ≤ 323208 * D ^ 2 * (R * a_sc ^ 2) := by
  have hsum_div : (∑ i : Fin m, degV i / R) ≤ (∑ i : Fin m, degV i) / R := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < R), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [mul_comm] using Nat.mul_div_le (degV i) R
  have hsum_q : (∑ i : Fin m, qV i) ≤ 201 * D * a_sc := by
    have h1 : (∑ i : Fin m, degV i) / R ≤ 200 * D * a_sc := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < R)]
      calc
        ∑ i : Fin m, degV i ≤ 100 * D * T := hdeg_sum
        _ ≤ 100 * D * (2 * R * a_sc) := Nat.mul_le_mul_left _ hT_le
        _ = R * (200 * D * a_sc) := by ring
        _ ≤ R * (200 * D * a_sc) + (R - 1) := Nat.le_add_right _ _
    have h2 : m * (100 * (g + 1) * D) ≤ D * a_sc := by
      calc
        m * (100 * (g + 1) * D) ≤ (100 * D) * (100 * (g + 1) * D) := Nat.mul_le_mul_right _ hm
        _ = D * (10000 * (g + 1) * D) := by ring
        _ ≤ D * a_sc := Nat.mul_le_mul_left D ha_ge
    calc
      ∑ i : Fin m, qV i
        ≤ ∑ i : Fin m, (degV i / R + 100 * (g + 1) * D) := Finset.sum_le_sum fun i _ => hqV i
      _ = (∑ i : Fin m, degV i / R) + m * (100 * (g + 1) * D) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      _ ≤ 200 * D * a_sc + D * a_sc := Nat.add_le_add (le_trans hsum_div h1) h2
      _ = 201 * D * a_sc := by ring
  have hsq_le : (∑ i : Fin m, (qV i) ^ 2) ≤ (∑ i : Fin m, qV i) ^ 2 := by
    have hle : ∀ i : Fin m, qV i ≤ ∑ j : Fin m, qV j := fun i =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    calc
      ∑ i : Fin m, (qV i) ^ 2 = ∑ i : Fin m, qV i * qV i := by
        refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : Fin m, qV i * (∑ j : Fin m, qV j) :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hle i)
      _ = (∑ i : Fin m, qV i) ^ 2 := by rw [← Finset.sum_mul, sq]
  calc
    ∑ i : Fin m, 8 * R * (qV i) ^ 2
      = 8 * R * ∑ i : Fin m, (qV i) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 8 * R * (∑ i : Fin m, qV i) ^ 2 := Nat.mul_le_mul_left _ hsq_le
    _ ≤ 8 * R * (201 * D * a_sc) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_q 2)
    _ = 323208 * D ^ 2 * (R * a_sc ^ 2) := by ring

/-! ## Section 3: Universal `𝔽₂` parity-defect bilinear sign ledger (12c) -/

private lemma nat_sum_mod_two_eq {α : Type} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, f x % 2 = g x % 2) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 := by
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  exact Finset.sum_congr rfl h

private lemma bool_xor_toNat_mod2 (a b : Bool) :
    (xor a b).toNat % 2 = (a.toNat + b.toNat) % 2 := by
  cases a <;> cases b <;> rfl

private lemma bool_and_toNat (a b : Bool) : (a && b).toNat = a.toNat * b.toNat := by
  cases a <;> cases b <;> rfl

private lemma decide_mod2_toNat (n : ℕ) : (decide (n % 2 = 1)).toNat = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma mod2_mul_left_12 (a b : ℕ) : (a % 2 * b) % 2 = (a * b) % 2 := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma mod2_mul3_left_12 (a b c : ℕ) : (a % 2 * b * c) % 2 = (a * b * c) % 2 := by
  rw [mul_assoc, mul_assoc, mod2_mul_left_12]

private lemma mod2_mul_congr_12 {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ % 2 = a₂ % 2) (hb : b₁ % 2 = b₂ % 2) :
    (a₁ * b₁) % 2 = (a₂ * b₂) % 2 := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

private lemma part12c_sign_ledger (S B ν : ℕ) :
    let evalB {r : ℕ} (m : Fin B → Bool) (vec_P : Fin B → Fin r → Bool) (sp : Fin r) : ℕ :=
      ∑ β : Fin B, (m β).toNat * (vec_P β sp).toNat
    let evalK {r : ℕ} (m : Fin ν → Bool) (par_A : Fin ν → Fin r → Bool) (sp : Fin r) : ℕ :=
      ∑ κ : Fin ν, (m κ).toNat * (par_A κ sp).toNat
    let evalQ {r : ℕ} (Q : Fin B → Fin B → Bool) (vec_P : Fin B → Fin r → Bool) : ℕ :=
      ∑ sp : Fin r, ∑ β₁ : Fin B, ∑ β₂ : Fin B,
        (Q β₁ β₂).toNat * (vec_P β₁ sp).toNat * (vec_P β₂ sp).toNat
    let evalL {r : ℕ} (L : Fin ν → Fin B → Bool)
        (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool) : ℕ :=
      ∑ sp : Fin r, ∑ κ : Fin ν, ∑ β : Fin B,
        (L κ β).toNat * (vec_P β sp).toNat * (par_A κ sp).toNat
    (∃ (QH : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
            Fin S → Fin S → Fin B → Fin B → Bool)
       (LH : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
            Fin S → Fin S → Fin ν → Fin B → Bool),
      ∀ (dM oMB : Fin S → Fin B → Bool) (oMK : Fin S → Fin ν → Bool) (v u : Fin S)
        (r : ℕ) (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool)
        (par_ev par_od : Fin S → Fin r → ℕ),
        (∀ w sp, par_od w sp % 2 = (evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp) % 2) →
        (∀ w sp, (par_ev w sp + par_od w sp) % 2 = evalB (dM w) vec_P sp % 2) →
        let between : Finset (Fin S) :=
          if u < v then Finset.univ.filter fun w : Fin S => u < w ∧ w < v
          else Finset.univ.filter fun w : Fin S => v < w ∧ w ≤ u
        (∑ sp : Fin r, ∑ w ∈ between,
          ((par_ev v sp % 2) * (par_ev w sp % 2) + (par_od v sp % 2) * (par_od w sp % 2))) % 2 =
        (evalQ (QH dM oMB oMK v u) vec_P + evalL (LH dM oMB oMK v u) vec_P par_A) % 2) ∧
    (∃ (QK : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
            Fin B → Fin S → Fin S → Fin B → Fin B → Bool)
       (LK : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
            Fin B → Fin S → Fin S → Fin ν → Fin B → Bool),
      ∀ (dM oMB : Fin S → Fin B → Bool) (oMK : Fin S → Fin ν → Bool)
        (β_in : Fin B) (e_arr u : Fin S)
        (r : ℕ) (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool)
        (par_ev par_od : Fin S → Fin r → ℕ),
        (∀ w sp, par_od w sp % 2 = (evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp) % 2) →
        (∀ w sp, (par_ev w sp + par_od w sp) % 2 = evalB (dM w) vec_P sp % 2) →
        let symDiff : Finset (Fin S) :=
          Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e_arr) ∨ (e_arr < w ∧ w ≤ u)
        (∑ sp : Fin r, ∑ w ∈ symDiff,
          ((vec_P β_in sp).toNat) * (par_ev w sp % 2)) % 2 =
        (evalQ (QK dM oMB oMK β_in e_arr u) vec_P + evalL (LK dM oMB oMK β_in e_arr u) vec_P par_A) % 2) ∧
    (∃ (QO : (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
            Fin B → Fin S → Fin S → Fin B → Fin B → Bool)
       (LO : (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
            Fin B → Fin S → Fin S → Fin ν → Fin B → Bool),
      ∀ (oMB : Fin S → Fin B → Bool) (oMK : Fin S → Fin ν → Bool)
        (β_od : Fin B) (e_seam u_O : Fin S)
        (r : ℕ) (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool)
        (par_od : Fin S → Fin r → ℕ),
        (∀ w sp, par_od w sp % 2 = (evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp) % 2) →
        let symDiff : Finset (Fin S) :=
          Finset.univ.filter fun w : Fin S => (u_O < w ∧ w ≤ e_seam) ∨ (e_seam < w ∧ w ≤ u_O)
        (∑ sp : Fin r, ∑ w ∈ symDiff,
          ((vec_P β_od sp).toNat) * (par_od w sp % 2)) % 2 =
        (evalQ (QO oMB oMK β_od e_seam u_O) vec_P + evalL (LO oMB oMK β_od e_seam u_O) vec_P par_A) % 2) ∧
    (∀ (m₁ m₂ : Fin B → Bool) (r : ℕ) (vec_P : Fin B → Fin r → Bool) (sp : Fin r),
      evalB (fun β => xor (m₁ β) (m₂ β)) vec_P sp % 2 =
        (evalB m₁ vec_P sp + evalB m₂ vec_P sp) % 2) ∧
    (∀ (m₁ m₂ : Fin ν → Bool) (r : ℕ) (par_A : Fin ν → Fin r → Bool) (sp : Fin r),
      evalK (fun κ => xor (m₁ κ) (m₂ κ)) par_A sp % 2 =
        (evalK m₁ par_A sp + evalK m₂ par_A sp) % 2) ∧
    (∀ (Q₁ Q₂ : Fin B → Fin B → Bool) (r : ℕ) (vec_P : Fin B → Fin r → Bool),
      evalQ (fun β₁ β₂ => xor (Q₁ β₁ β₂) (Q₂ β₁ β₂)) vec_P % 2 =
        (evalQ Q₁ vec_P + evalQ Q₂ vec_P) % 2) ∧
    (∀ (L₁ L₂ : Fin ν → Fin B → Bool) (r : ℕ)
        (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool),
      evalL (fun κ β => xor (L₁ κ β) (L₂ κ β)) vec_P par_A % 2 =
        (evalL L₁ vec_P par_A + evalL L₂ vec_P par_A) % 2) ∧
    (∀ (p₀ p_fin p_sum : ℕ),
      p_fin % 2 = (p₀ + p_sum) % 2 → p₀ % 2 = (p_fin + p_sum) % 2) := by
  intro evalB evalK evalQ evalL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (QH, LH)
    let betw (v u : Fin S) : Finset (Fin S) :=
      if u < v then Finset.univ.filter fun w : Fin S => u < w ∧ w < v
      else Finset.univ.filter fun w : Fin S => v < w ∧ w ≤ u
    let QH : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
        Fin S → Fin S → Fin B → Fin B → Bool := fun dM oMB _ v u β₁ β₂ =>
      decide ((∑ w ∈ betw v u,
        ((dM v β₁ && oMB w β₂).toNat + (oMB v β₁ && dM w β₂).toNat +
          (dM v β₁ && dM w β₂).toNat)) % 2 = 1)
    let LH : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
        Fin S → Fin S → Fin ν → Fin B → Bool := fun dM _ oMK v u κ β =>
      decide ((∑ w ∈ betw v u,
        ((dM v β && oMK w κ).toNat + (oMK v κ && dM w β).toNat)) % 2 = 1)
    refine ⟨QH, LH, ?_⟩
    intro dM oMB oMK v u r vec_P par_A par_ev par_od hod hdef between
    have hpar_eq : ∀ (sp : Fin r) (w : Fin S),
        ((par_ev v sp % 2) * (par_ev w sp % 2) + (par_od v sp % 2) * (par_od w sp % 2)) % 2 =
        (evalB (dM v) vec_P sp * (evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp) +
          (evalB (oMB v) vec_P sp + evalK (oMK v) par_A sp) * evalB (dM w) vec_P sp +
          evalB (dM v) vec_P sp * evalB (dM w) vec_P sp) % 2 := by
      intro sp w
      have h1 : ((par_ev v sp % 2) * (par_ev w sp % 2) + (par_od v sp % 2) * (par_od w sp % 2)) % 2 =
          (par_ev v sp * par_ev w sp + par_od v sp * par_od w sp) % 2 := by
        rw [Nat.add_mod, mod2_mul_congr_12 (Nat.mod_mod _ _) (Nat.mod_mod _ _),
          mod2_mul_congr_12 (Nat.mod_mod _ _) (Nat.mod_mod _ _), ← Nat.add_mod]
      rw [h1, local_conc_step11.2.2.2.2.1 (par_ev v sp) (par_od v sp) (par_ev w sp) (par_od w sp),
        hdef v sp, hdef w sp]
      have hmod_step : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ,
          a₁ % 2 = a₂ % 2 → b₁ % 2 = b₂ % 2 → c₁ % 2 = c₂ % 2 → d₁ % 2 = d₂ % 2 →
          (a₁ * b₁ + c₁ * d₁ + a₁ * d₁) % 2 = (a₂ * b₂ + c₂ * d₂ + a₂ * d₂) % 2 := by
        intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ha hb hc hd
        have h12 := mod2_mul_congr_12 ha hb
        have h34 := mod2_mul_congr_12 hc hd
        have h14 := mod2_mul_congr_12 ha hd
        omega
      exact hmod_step _ _ _ _ _ _ _ _ (Nat.mod_mod _ _) (hod w sp) (hod v sp) (Nat.mod_mod _ _)
    rw [nat_sum_mod_two_eq Finset.univ _ _ fun sp _ =>
      nat_sum_mod_two_eq between _ _ fun w _ => hpar_eq sp w]
    -- Expand algebraically inside `evalQ` and `evalL`
    have hRHS :
        (evalQ (QH dM oMB oMK v u) vec_P + evalL (LH dM oMB oMK v u) vec_P par_A) % 2 =
        (∑ sp : Fin r, ∑ w ∈ between,
          (evalB (dM v) vec_P sp * (evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp) +
            (evalB (oMB v) vec_P sp + evalK (oMK v) par_A sp) * evalB (dM w) vec_P sp +
            evalB (dM v) vec_P sp * evalB (dM w) vec_P sp)) % 2 := by
      have hQ_mod : evalQ (QH dM oMB oMK v u) vec_P % 2 =
          (∑ sp : Fin r, ∑ w ∈ between,
            (evalB (dM v) vec_P sp * evalB (oMB w) vec_P sp +
              evalB (oMB v) vec_P sp * evalB (dM w) vec_P sp +
              evalB (dM v) vec_P sp * evalB (dM w) vec_P sp)) % 2 := by
        dsimp only [evalQ, QH]
        have hstep1 :
            (∑ sp : Fin r, ∑ β₁ : Fin B, ∑ β₂ : Fin B,
              (decide ((∑ w ∈ betw v u,
                ((dM v β₁ && oMB w β₂).toNat + (oMB v β₁ && dM w β₂).toNat +
                  (dM v β₁ && dM w β₂).toNat)) % 2 = 1)).toNat *
                (vec_P β₁ sp).toNat * (vec_P β₂ sp).toNat) % 2 =
            (∑ sp : Fin r, ∑ β₁ : Fin B, ∑ β₂ : Fin B,
              (∑ w ∈ betw v u,
                ((dM v β₁ && oMB w β₂).toNat + (oMB v β₁ && dM w β₂).toNat +
                  (dM v β₁ && dM w β₂).toNat)) *
                (vec_P β₁ sp).toNat * (vec_P β₂ sp).toNat) % 2 := by
          refine nat_sum_mod_two_eq _ _ _ fun sp _ =>
            nat_sum_mod_two_eq _ _ _ fun β₁ _ => nat_sum_mod_two_eq _ _ _ fun β₂ _ => ?_
          rw [decide_mod2_toNat]
          exact mod2_mul3_left_12 _ _ _
        rw [hstep1]
        congr 1
        refine Finset.sum_congr rfl fun sp _ => ?_
        calc
          ∑ β₁ : Fin B, ∑ β₂ : Fin B,
              (∑ w ∈ betw v u,
                ((dM v β₁ && oMB w β₂).toNat + (oMB v β₁ && dM w β₂).toNat +
                  (dM v β₁ && dM w β₂).toNat)) *
                (vec_P β₁ sp).toNat * (vec_P β₂ sp).toNat
            = ∑ β₁ : Fin B, ∑ β₂ : Fin B, ∑ w ∈ betw v u,
                (((dM v β₁).toNat * (vec_P β₁ sp).toNat) * ((oMB w β₂).toNat * (vec_P β₂ sp).toNat) +
                  ((oMB v β₁).toNat * (vec_P β₁ sp).toNat) * ((dM w β₂).toNat * (vec_P β₂ sp).toNat) +
                  ((dM v β₁).toNat * (vec_P β₁ sp).toNat) * ((dM w β₂).toNat * (vec_P β₂ sp).toNat)) := by
              refine Finset.sum_congr rfl fun β₁ _ => Finset.sum_congr rfl fun β₂ _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w _ => ?_
              simp only [bool_and_toNat]; ring
          _ = ∑ w ∈ betw v u, ∑ β₁ : Fin B, ∑ β₂ : Fin B,
                (((dM v β₁).toNat * (vec_P β₁ sp).toNat) * ((oMB w β₂).toNat * (vec_P β₂ sp).toNat) +
                  ((oMB v β₁).toNat * (vec_P β₁ sp).toNat) * ((dM w β₂).toNat * (vec_P β₂ sp).toNat) +
                  ((dM v β₁).toNat * (vec_P β₁ sp).toNat) * ((dM w β₂).toNat * (vec_P β₂ sp).toNat)) := by
              conv_lhs =>
                arg 2; ext β₁; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
          _ = ∑ w ∈ between,
                (evalB (dM v) vec_P sp * evalB (oMB w) vec_P sp +
                  evalB (oMB v) vec_P sp * evalB (dM w) vec_P sp +
                  evalB (dM v) vec_P sp * evalB (dM w) vec_P sp) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              dsimp only [evalB]
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hL_mod : evalL (LH dM oMB oMK v u) vec_P par_A % 2 =
          (∑ sp : Fin r, ∑ w ∈ between,
            (evalB (dM v) vec_P sp * evalK (oMK w) par_A sp +
              evalK (oMK v) par_A sp * evalB (dM w) vec_P sp)) % 2 := by
        dsimp only [evalL, LH]
        have hstep1 :
            (∑ sp : Fin r, ∑ κ : Fin ν, ∑ β : Fin B,
              (decide ((∑ w ∈ betw v u,
                ((dM v β && oMK w κ).toNat + (oMK v κ && dM w β).toNat)) % 2 = 1)).toNat *
                (vec_P β sp).toNat * (par_A κ sp).toNat) % 2 =
            (∑ sp : Fin r, ∑ κ : Fin ν, ∑ β : Fin B,
              (∑ w ∈ betw v u,
                ((dM v β && oMK w κ).toNat + (oMK v κ && dM w β).toNat)) *
                (vec_P β sp).toNat * (par_A κ sp).toNat) % 2 := by
          refine nat_sum_mod_two_eq _ _ _ fun sp _ =>
            nat_sum_mod_two_eq _ _ _ fun κ _ => nat_sum_mod_two_eq _ _ _ fun β _ => ?_
          rw [decide_mod2_toNat]
          exact mod2_mul3_left_12 _ _ _
        rw [hstep1]
        congr 1
        refine Finset.sum_congr rfl fun sp _ => ?_
        calc
          ∑ κ : Fin ν, ∑ β : Fin B,
              (∑ w ∈ betw v u, ((dM v β && oMK w κ).toNat + (oMK v κ && dM w β).toNat)) *
                (vec_P β sp).toNat * (par_A κ sp).toNat
            = ∑ κ : Fin ν, ∑ β : Fin B, ∑ w ∈ betw v u,
                (((dM v β).toNat * (vec_P β sp).toNat) * ((oMK w κ).toNat * (par_A κ sp).toNat) +
                  ((oMK v κ).toNat * (par_A κ sp).toNat) * ((dM w β).toNat * (vec_P β sp).toNat)) := by
              refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun β _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w _ => ?_
              simp only [bool_and_toNat]; ring
          _ = ∑ w ∈ betw v u, ∑ κ : Fin ν, ∑ β : Fin B,
                (((dM v β).toNat * (vec_P β sp).toNat) * ((oMK w κ).toNat * (par_A κ sp).toNat) +
                  ((oMK v κ).toNat * (par_A κ sp).toNat) * ((dM w β).toNat * (vec_P β sp).toNat)) := by
              conv_lhs =>
                arg 2; ext κ; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
          _ = ∑ w ∈ between,
                (evalB (dM v) vec_P sp * evalK (oMK w) par_A sp +
                  evalK (oMK v) par_A sp * evalB (dM w) vec_P sp) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              dsimp only [evalB, evalK]
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [Nat.add_mod, hQ_mod, hL_mod, ← Nat.add_mod, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun sp _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    exact hRHS.symm
  · -- (QK, LK)
    let sd (e_arr u : Fin S) : Finset (Fin S) :=
      Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e_arr) ∨ (e_arr < w ∧ w ≤ u)
    let QK : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
        Fin B → Fin S → Fin S → Fin B → Fin B → Bool := fun dM oMB _ β_in e_arr u β₁ β₂ =>
      decide (β₁ = β_in ∧ (∑ w ∈ sd e_arr u, ((dM w β₂).toNat + (oMB w β₂).toNat)) % 2 = 1)
    let LK : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
        Fin B → Fin S → Fin S → Fin ν → Fin B → Bool := fun _ _ oMK β_in e_arr u κ β =>
      decide (β = β_in ∧ (∑ w ∈ sd e_arr u, (oMK w κ).toNat) % 2 = 1)
    refine ⟨QK, LK, ?_⟩
    intro dM oMB oMK β_in e_arr u r vec_P par_A par_ev par_od hod hdef symDiff
    have hev_eq : ∀ w sp, par_ev w sp % 2 =
        (evalB (dM w) vec_P sp + evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp) % 2 := by
      intro w sp
      have h1 := hdef w sp
      have h2 := hod w sp
      omega
    have hLHS :
        (∑ sp : Fin r, ∑ w ∈ symDiff, (vec_P β_in sp).toNat * (par_ev w sp % 2)) % 2 =
        (∑ sp : Fin r, ∑ w ∈ symDiff,
          (vec_P β_in sp).toNat *
            (evalB (dM w) vec_P sp + evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp)) % 2 := by
      refine nat_sum_mod_two_eq _ _ _ fun sp _ => nat_sum_mod_two_eq _ _ _ fun w _ => ?_
      rw [hev_eq w sp, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hLHS]
    have hQ_mod : evalQ (QK dM oMB oMK β_in e_arr u) vec_P % 2 =
        (∑ sp : Fin r, ∑ w ∈ symDiff,
          (vec_P β_in sp).toNat * (evalB (dM w) vec_P sp + evalB (oMB w) vec_P sp)) % 2 := by
      dsimp only [evalQ, QK]
      have hcollapse :
          (∑ sp : Fin r, ∑ β₁ : Fin B, ∑ β₂ : Fin B,
            (decide (β₁ = β_in ∧ (∑ w ∈ sd e_arr u, ((dM w β₂).toNat + (oMB w β₂).toNat)) % 2 = 1)).toNat *
              (vec_P β₁ sp).toNat * (vec_P β₂ sp).toNat) % 2 =
          (∑ sp : Fin r, ∑ β₂ : Fin B,
            (∑ w ∈ sd e_arr u, ((dM w β₂).toNat + (oMB w β₂).toNat)) *
              (vec_P β_in sp).toNat * (vec_P β₂ sp).toNat) % 2 := by
        refine nat_sum_mod_two_eq _ _ _ fun sp _ => ?_
        rw [Finset.sum_eq_single β_in]
        · refine nat_sum_mod_two_eq _ _ _ fun β₂ _ => ?_
          simp only [true_and, decide_mod2_toNat]
          exact mod2_mul3_left_12 _ _ _
        · intro β₁ _ hne
          refine Finset.sum_eq_zero fun β₂ _ => by simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hcollapse]
      congr 1
      refine Finset.sum_congr rfl fun sp _ => ?_
      calc
        ∑ β₂ : Fin B, (∑ w ∈ sd e_arr u, ((dM w β₂).toNat + (oMB w β₂).toNat)) *
            (vec_P β_in sp).toNat * (vec_P β₂ sp).toNat
          = ∑ β₂ : Fin B, ∑ w ∈ sd e_arr u,
              (vec_P β_in sp).toNat *
                ((dM w β₂).toNat * (vec_P β₂ sp).toNat + (oMB w β₂).toNat * (vec_P β₂ sp).toNat) := by
            refine Finset.sum_congr rfl fun β₂ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => by ring
        _ = ∑ w ∈ symDiff,
              (vec_P β_in sp).toNat * (evalB (dM w) vec_P sp + evalB (oMB w) vec_P sp) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            dsimp only [evalB]
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hL_mod : evalL (LK dM oMB oMK β_in e_arr u) vec_P par_A % 2 =
        (∑ sp : Fin r, ∑ w ∈ symDiff,
          (vec_P β_in sp).toNat * evalK (oMK w) par_A sp) % 2 := by
      dsimp only [evalL, LK]
      have hcollapse :
          (∑ sp : Fin r, ∑ κ : Fin ν, ∑ β : Fin B,
            (decide (β = β_in ∧ (∑ w ∈ sd e_arr u, (oMK w κ).toNat) % 2 = 1)).toNat *
              (vec_P β sp).toNat * (par_A κ sp).toNat) % 2 =
          (∑ sp : Fin r, ∑ κ : Fin ν,
            (∑ w ∈ sd e_arr u, (oMK w κ).toNat) *
              (vec_P β_in sp).toNat * (par_A κ sp).toNat) % 2 := by
        refine nat_sum_mod_two_eq _ _ _ fun sp _ => nat_sum_mod_two_eq _ _ _ fun κ _ => ?_
        rw [Finset.sum_eq_single β_in]
        · simp only [true_and, decide_mod2_toNat]
          exact mod2_mul3_left_12 _ _ _
        · intro β _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hcollapse]
      congr 1
      refine Finset.sum_congr rfl fun sp _ => ?_
      calc
        ∑ κ : Fin ν, (∑ w ∈ sd e_arr u, (oMK w κ).toNat) *
            (vec_P β_in sp).toNat * (par_A κ sp).toNat
          = ∑ κ : Fin ν, ∑ w ∈ sd e_arr u,
              (vec_P β_in sp).toNat * ((oMK w κ).toNat * (par_A κ sp).toNat) := by
            refine Finset.sum_congr rfl fun κ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => by ring
        _ = ∑ w ∈ symDiff, (vec_P β_in sp).toNat * evalK (oMK w) par_A sp := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            dsimp only [evalK]
            rw [← Finset.mul_sum]
    rw [Nat.add_mod, hQ_mod, hL_mod, ← Nat.add_mod, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun sp _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  · -- (QO, LO)
    let sd (e_seam u_O : Fin S) : Finset (Fin S) :=
      Finset.univ.filter fun w : Fin S => (u_O < w ∧ w ≤ e_seam) ∨ (e_seam < w ∧ w ≤ u_O)
    let QO : (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
        Fin B → Fin S → Fin S → Fin B → Fin B → Bool := fun oMB _ β_od e_seam u_O β₁ β₂ =>
      decide (β₁ = β_od ∧ (∑ w ∈ sd e_seam u_O, (oMB w β₂).toNat) % 2 = 1)
    let LO : (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
        Fin B → Fin S → Fin S → Fin ν → Fin B → Bool := fun _ oMK β_od e_seam u_O κ β =>
      decide (β = β_od ∧ (∑ w ∈ sd e_seam u_O, (oMK w κ).toNat) % 2 = 1)
    refine ⟨QO, LO, ?_⟩
    intro oMB oMK β_od e_seam u_O r vec_P par_A par_od hod symDiff
    have hLHS :
        (∑ sp : Fin r, ∑ w ∈ symDiff, (vec_P β_od sp).toNat * (par_od w sp % 2)) % 2 =
        (∑ sp : Fin r, ∑ w ∈ symDiff,
          (vec_P β_od sp).toNat * (evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp)) % 2 := by
      refine nat_sum_mod_two_eq _ _ _ fun sp _ => nat_sum_mod_two_eq _ _ _ fun w _ => ?_
      rw [hod w sp, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hLHS]
    have hQ_mod : evalQ (QO oMB oMK β_od e_seam u_O) vec_P % 2 =
        (∑ sp : Fin r, ∑ w ∈ symDiff,
          (vec_P β_od sp).toNat * evalB (oMB w) vec_P sp) % 2 := by
      dsimp only [evalQ, QO]
      have hcollapse :
          (∑ sp : Fin r, ∑ β₁ : Fin B, ∑ β₂ : Fin B,
            (decide (β₁ = β_od ∧ (∑ w ∈ sd e_seam u_O, (oMB w β₂).toNat) % 2 = 1)).toNat *
              (vec_P β₁ sp).toNat * (vec_P β₂ sp).toNat) % 2 =
          (∑ sp : Fin r, ∑ β₂ : Fin B,
            (∑ w ∈ sd e_seam u_O, (oMB w β₂).toNat) *
              (vec_P β_od sp).toNat * (vec_P β₂ sp).toNat) % 2 := by
        refine nat_sum_mod_two_eq _ _ _ fun sp _ => ?_
        rw [Finset.sum_eq_single β_od]
        · refine nat_sum_mod_two_eq _ _ _ fun β₂ _ => ?_
          simp only [true_and, decide_mod2_toNat]
          exact mod2_mul3_left_12 _ _ _
        · intro β₁ _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hcollapse]
      congr 1
      refine Finset.sum_congr rfl fun sp _ => ?_
      calc
        ∑ β₂ : Fin B, (∑ w ∈ sd e_seam u_O, (oMB w β₂).toNat) *
            (vec_P β_od sp).toNat * (vec_P β₂ sp).toNat
          = ∑ β₂ : Fin B, ∑ w ∈ sd e_seam u_O,
              (vec_P β_od sp).toNat * ((oMB w β₂).toNat * (vec_P β₂ sp).toNat) := by
            refine Finset.sum_congr rfl fun β₂ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => by ring
        _ = ∑ w ∈ symDiff, (vec_P β_od sp).toNat * evalB (oMB w) vec_P sp := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            dsimp only [evalB]; rw [← Finset.mul_sum]
    have hL_mod : evalL (LO oMB oMK β_od e_seam u_O) vec_P par_A % 2 =
        (∑ sp : Fin r, ∑ w ∈ symDiff,
          (vec_P β_od sp).toNat * evalK (oMK w) par_A sp) % 2 := by
      dsimp only [evalL, LO]
      have hcollapse :
          (∑ sp : Fin r, ∑ κ : Fin ν, ∑ β : Fin B,
            (decide (β = β_od ∧ (∑ w ∈ sd e_seam u_O, (oMK w κ).toNat) % 2 = 1)).toNat *
              (vec_P β sp).toNat * (par_A κ sp).toNat) % 2 =
          (∑ sp : Fin r, ∑ κ : Fin ν,
            (∑ w ∈ sd e_seam u_O, (oMK w κ).toNat) *
              (vec_P β_od sp).toNat * (par_A κ sp).toNat) % 2 := by
        refine nat_sum_mod_two_eq _ _ _ fun sp _ => nat_sum_mod_two_eq _ _ _ fun κ _ => ?_
        rw [Finset.sum_eq_single β_od]
        · simp only [true_and, decide_mod2_toNat]
          exact mod2_mul3_left_12 _ _ _
        · intro β _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hcollapse]
      congr 1
      refine Finset.sum_congr rfl fun sp _ => ?_
      calc
        ∑ κ : Fin ν, (∑ w ∈ sd e_seam u_O, (oMK w κ).toNat) *
            (vec_P β_od sp).toNat * (par_A κ sp).toNat
          = ∑ κ : Fin ν, ∑ w ∈ sd e_seam u_O,
              (vec_P β_od sp).toNat * ((oMK w κ).toNat * (par_A κ sp).toNat) := by
            refine Finset.sum_congr rfl fun κ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w _ => by ring
        _ = ∑ w ∈ symDiff, (vec_P β_od sp).toNat * evalK (oMK w) par_A sp := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            dsimp only [evalK]; rw [← Finset.mul_sum]
    rw [Nat.add_mod, hQ_mod, hL_mod, ← Nat.add_mod, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun sp _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  · -- evalB XOR
    intro m₁ m₂ r vec_P sp
    dsimp only [evalB]
    rw [← Finset.sum_add_distrib]
    refine nat_sum_mod_two_eq _ _ _ fun β _ => ?_
    rw [← add_mul, Nat.mul_mod, bool_xor_toNat_mod2, ← Nat.mul_mod]
  · -- evalK XOR
    intro m₁ m₂ r par_A sp
    dsimp only [evalK]
    rw [← Finset.sum_add_distrib]
    refine nat_sum_mod_two_eq _ _ _ fun κ _ => ?_
    rw [← add_mul, Nat.mul_mod, bool_xor_toNat_mod2, ← Nat.mul_mod]
  · -- evalQ XOR
    intro Q₁ Q₂ r vec_P
    dsimp only [evalQ]
    rw [← Finset.sum_add_distrib]
    refine nat_sum_mod_two_eq _ _ _ fun sp _ => ?_
    rw [← Finset.sum_add_distrib]
    refine nat_sum_mod_two_eq _ _ _ fun β₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine nat_sum_mod_two_eq _ _ _ fun β₂ _ => ?_
    have h1 : (Q₁ β₁ β₂).toNat * (vec_P β₁ sp).toNat * (vec_P β₂ sp).toNat +
        (Q₂ β₁ β₂).toNat * (vec_P β₁ sp).toNat * (vec_P β₂ sp).toNat =
        ((Q₁ β₁ β₂).toNat + (Q₂ β₁ β₂).toNat) * ((vec_P β₁ sp).toNat * (vec_P β₂ sp).toNat) := by ring
    rw [h1, mul_assoc, Nat.mul_mod, bool_xor_toNat_mod2, ← Nat.mul_mod]
  · -- evalL XOR
    intro L₁ L₂ r vec_P par_A
    dsimp only [evalL]
    rw [← Finset.sum_add_distrib]
    refine nat_sum_mod_two_eq _ _ _ fun sp _ => ?_
    rw [← Finset.sum_add_distrib]
    refine nat_sum_mod_two_eq _ _ _ fun κ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine nat_sum_mod_two_eq _ _ _ fun β _ => ?_
    have h1 : (L₁ κ β).toNat * (vec_P β sp).toNat * (par_A κ sp).toNat +
        (L₂ κ β).toNat * (vec_P β sp).toNat * (par_A κ sp).toNat =
        ((L₁ κ β).toNat + (L₂ κ β).toNat) * ((vec_P β sp).toNat * (par_A κ sp).toNat) := by ring
    rw [h1, mul_assoc, Nat.mul_mod, bool_xor_toNat_mod2, ← Nat.mul_mod]
  · -- telescoping mod 2
    intro p₀ p_fin p_sum h; omega

/-! ## Section 4: Initial planted 3-layer `Fin S_tot` Pfaffian contraction (12d) -/


end

/-! ## Top-level `solution` matching `SimpleOmega94.local_conc_step12a` -/

theorem solution :
    -- (12a) Nonvanishing `ξ`-Pfaffian point selection over a fixed finite extension `k₁ / ZMod p`
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (s_other ν e_P e_b : ℕ),
      ∃ (k₁ : Type) (_instF : Field k₁) (_instFin : Fintype k₁) (_instAlg : Algebra (ZMod p) k₁)
        (pts : Fin (s_other + ν) → k₁),
        Function.Injective pts ∧
        Module.finrank (ZMod p) k₁ ≤ Nat.log p (s_other + ν + ν * 2 ^ ν + 3) + 2 ∧
        let ξ : Fin ν → k₁ := fun κ => pts (Fin.natAdd s_other κ)
        (∀ T : Finset (Fin ν), T.card % 2 = 0 →
          pfaffianList (cauchyPairEntry ξ) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) ∧
        (∀ T : Finset (Fin ν), T.card % 2 = 0 →
          pfaffianList (cauchyPairEntry (fun κ => (ξ κ) ^ (p ^ e_b)))
            ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) ∧
        (∀ T : Finset (Fin ν), T.card % 2 = 0 →
          pfaffianList (cauchyPairEntry (fun κ => (ξ κ) ^ (p ^ e_P)))
            ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0)) ∧
    -- (12b) Cascade arithmetic package: Cauchy-Schwarz chunk sums, `K_mark` widths, `N_cross`/`N_exp`/cap bounds
    ((∀ (M_ch r_ch : ℕ) (E : Fin M_ch → ℕ),
        (∑ j : Fin M_ch, (3 * Nat.sqrt (r_ch * E j) + 3)) ≤
          3 * Nat.sqrt (M_ch * r_ch * ∑ j : Fin M_ch, E j) + 3 * M_ch) ∧
     (∀ (g ℓ_ar D F b P M_ch T R_blk : ℕ),
        1 ≤ g → 1 ≤ ℓ_ar → max (1000 * (g + 1) ^ 2 + 10000) (4 * 10 ^ 10) ≤ D →
        let c : ℕ := 2 * (ℓ_ar + 1) + 25
        let a_sc : ℕ := F ^ 3
        let R' : ℕ := R_blk * M_ch
        let R : ℕ := R' * b
        let H_en : ℕ := R * a_sc ^ 2
        let w_min : ℕ := (T + D ^ c - 1) / D ^ c
        let E_cell_cap : ℕ := (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en
        let K_mark : ℕ := 650000 * g * D ^ 2
        M_ch = D ^ (2 * (ℓ_ar + 1) + 10) →
        max (D ^ (1000 * (ℓ_ar + 2))) (10000 * (g + 1) * D) ≤ F →
        1 ≤ R_blk → 1 ≤ b → b = F * P →
        R * a_sc ≤ T →
        2 * a_sc * b * M_ch * D ^ c ≤ T →
        1000 ≤ w_min ∧
        3 * M_ch ≤ w_min ∧
        (∀ E_odd : ℕ, F * E_odd ≤ E_cell_cap →
          1000 * (K_mark + 1) * (3 * Nat.sqrt (2 * (R_blk * b) * E_odd) + 3) ≤ w_min) ∧
        (∀ E_B : ℕ, E_B ≤ P * E_cell_cap →
          1000 * (K_mark + 1) * (3 * Nat.sqrt (2 * R_blk * E_B) + 3) ≤ w_min)) ∧
     (∀ (g D W T H_en N_cross N_exp_hop N_exp_heavy nOcc : ℕ),
        1 ≤ g → 1 ≤ T → max (1000 * (g + 1) ^ 2 + 10000) (4 * 10 ^ 10) ≤ D →
        T * N_cross ≤ 17688 * D * W →
        D ^ 4 * N_exp_hop ≤ N_cross →
        T * (N_exp_heavy * (5 * g * 500000 * D ^ 2)) ≤ (1 + 5 * g) * 168 * W →
        nOcc ≤ W / (D * T) →
        (W < D * T → N_cross = 0) →
        let E_cell_cap : ℕ := (1 + 5 * g) * (g + 1) * 700000 * D ^ 2 * H_en
        nOcc + N_exp_hop + N_exp_heavy ≤ 2 * (W / (D * T)) ∧
        T * (N_exp_hop * ((2 * g + 1) * 1650000 * D ^ 2 * H_en)) ≤ (1 + 5 * g) * W * H_en ∧
        N_cross + g * (W / (D * T)) ≤ 650000 * g * D * (W / T) ∧
        ((2 * g + 1) * 1150000 * D ^ 2 + g * 650000 * D ^ 2 + 323208 * D ^ 2 + 100 * D + 2) * H_en ≤ E_cell_cap ∧
        (1 + 5 * g) * (323208 * D ^ 2 + 100 * D + 2 + g * 650000 * D ^ 2) * H_en ≤ E_cell_cap) ∧
     (∀ (g D R T a_sc m : ℕ) (degV qV : Fin m → ℕ),
        1 ≤ g → 1 ≤ D → 1 ≤ R → 1 ≤ T → 1 ≤ a_sc →
        T ≤ 2 * R * a_sc → 10000 * (g + 1) * D ≤ a_sc →
        m ≤ 100 * D →
        (∑ i : Fin m, degV i) ≤ 100 * D * T →
        (∀ i : Fin m, qV i ≤ degV i / R + 100 * (g + 1) * D) →
        (∑ i : Fin m, 8 * R * (qV i) ^ 2) ≤ 323208 * D ^ 2 * (R * a_sc ^ 2))) ∧
    -- (12c) Universal `𝔽₂` parity-defect bilinear sign-factorization ledger (`H`, `K`, `O`, seam telescoping)
    (∀ (S B ν : ℕ),
      let evalB {r : ℕ} (m : Fin B → Bool) (vec_P : Fin B → Fin r → Bool) (sp : Fin r) : ℕ :=
        ∑ β : Fin B, (m β).toNat * (vec_P β sp).toNat
      let evalK {r : ℕ} (m : Fin ν → Bool) (par_A : Fin ν → Fin r → Bool) (sp : Fin r) : ℕ :=
        ∑ κ : Fin ν, (m κ).toNat * (par_A κ sp).toNat
      let evalQ {r : ℕ} (Q : Fin B → Fin B → Bool) (vec_P : Fin B → Fin r → Bool) : ℕ :=
        ∑ sp : Fin r, ∑ β₁ : Fin B, ∑ β₂ : Fin B,
          (Q β₁ β₂).toNat * (vec_P β₁ sp).toNat * (vec_P β₂ sp).toNat
      let evalL {r : ℕ} (L : Fin ν → Fin B → Bool)
          (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool) : ℕ :=
        ∑ sp : Fin r, ∑ κ : Fin ν, ∑ β : Fin B,
          (L κ β).toNat * (vec_P β sp).toNat * (par_A κ sp).toNat
      (∃ (QH : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
              Fin S → Fin S → Fin B → Fin B → Bool)
         (LH : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
              Fin S → Fin S → Fin ν → Fin B → Bool),
        ∀ (dM oMB : Fin S → Fin B → Bool) (oMK : Fin S → Fin ν → Bool) (v u : Fin S)
          (r : ℕ) (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool)
          (par_ev par_od : Fin S → Fin r → ℕ),
          (∀ w sp, par_od w sp % 2 = (evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp) % 2) →
          (∀ w sp, (par_ev w sp + par_od w sp) % 2 = evalB (dM w) vec_P sp % 2) →
          let between : Finset (Fin S) :=
            if u < v then Finset.univ.filter fun w : Fin S => u < w ∧ w < v
            else Finset.univ.filter fun w : Fin S => v < w ∧ w ≤ u
          (∑ sp : Fin r, ∑ w ∈ between,
            ((par_ev v sp % 2) * (par_ev w sp % 2) + (par_od v sp % 2) * (par_od w sp % 2))) % 2 =
          (evalQ (QH dM oMB oMK v u) vec_P + evalL (LH dM oMB oMK v u) vec_P par_A) % 2) ∧
      (∃ (QK : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
              Fin B → Fin S → Fin S → Fin B → Fin B → Bool)
         (LK : (Fin S → Fin B → Bool) → (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
              Fin B → Fin S → Fin S → Fin ν → Fin B → Bool),
        ∀ (dM oMB : Fin S → Fin B → Bool) (oMK : Fin S → Fin ν → Bool)
          (β_in : Fin B) (e_arr u : Fin S)
          (r : ℕ) (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool)
          (par_ev par_od : Fin S → Fin r → ℕ),
          (∀ w sp, par_od w sp % 2 = (evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp) % 2) →
          (∀ w sp, (par_ev w sp + par_od w sp) % 2 = evalB (dM w) vec_P sp % 2) →
          let symDiff : Finset (Fin S) :=
            Finset.univ.filter fun w : Fin S => (u < w ∧ w ≤ e_arr) ∨ (e_arr < w ∧ w ≤ u)
          (∑ sp : Fin r, ∑ w ∈ symDiff,
            ((vec_P β_in sp).toNat) * (par_ev w sp % 2)) % 2 =
          (evalQ (QK dM oMB oMK β_in e_arr u) vec_P + evalL (LK dM oMB oMK β_in e_arr u) vec_P par_A) % 2) ∧
      (∃ (QO : (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
              Fin B → Fin S → Fin S → Fin B → Fin B → Bool)
         (LO : (Fin S → Fin B → Bool) → (Fin S → Fin ν → Bool) →
              Fin B → Fin S → Fin S → Fin ν → Fin B → Bool),
        ∀ (oMB : Fin S → Fin B → Bool) (oMK : Fin S → Fin ν → Bool)
          (β_od : Fin B) (e_seam u_O : Fin S)
          (r : ℕ) (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool)
          (par_od : Fin S → Fin r → ℕ),
          (∀ w sp, par_od w sp % 2 = (evalB (oMB w) vec_P sp + evalK (oMK w) par_A sp) % 2) →
          let symDiff : Finset (Fin S) :=
            Finset.univ.filter fun w : Fin S => (u_O < w ∧ w ≤ e_seam) ∨ (e_seam < w ∧ w ≤ u_O)
          (∑ sp : Fin r, ∑ w ∈ symDiff,
            ((vec_P β_od sp).toNat) * (par_od w sp % 2)) % 2 =
          (evalQ (QO oMB oMK β_od e_seam u_O) vec_P + evalL (LO oMB oMK β_od e_seam u_O) vec_P par_A) % 2) ∧
      (∀ (m₁ m₂ : Fin B → Bool) (r : ℕ) (vec_P : Fin B → Fin r → Bool) (sp : Fin r),
        evalB (fun β => xor (m₁ β) (m₂ β)) vec_P sp % 2 =
          (evalB m₁ vec_P sp + evalB m₂ vec_P sp) % 2) ∧
      (∀ (m₁ m₂ : Fin ν → Bool) (r : ℕ) (par_A : Fin ν → Fin r → Bool) (sp : Fin r),
        evalK (fun κ => xor (m₁ κ) (m₂ κ)) par_A sp % 2 =
          (evalK m₁ par_A sp + evalK m₂ par_A sp) % 2) ∧
      (∀ (Q₁ Q₂ : Fin B → Fin B → Bool) (r : ℕ) (vec_P : Fin B → Fin r → Bool),
        evalQ (fun β₁ β₂ => xor (Q₁ β₁ β₂) (Q₂ β₁ β₂)) vec_P % 2 =
          (evalQ Q₁ vec_P + evalQ Q₂ vec_P) % 2) ∧
      (∀ (L₁ L₂ : Fin ν → Fin B → Bool) (r : ℕ)
          (vec_P : Fin B → Fin r → Bool) (par_A : Fin ν → Fin r → Bool),
        evalL (fun κ β => xor (L₁ κ β) (L₂ κ β)) vec_P par_A % 2 =
          (evalL L₁ vec_P par_A + evalL L₂ vec_P par_A) % 2) ∧
      (∀ (p₀ p_fin p_sum : ℕ),
        p_fin % 2 = (p₀ + p_sum) % 2 → p₀ % 2 = (p_fin + p_sum) % 2)) :=
  ⟨fun p _ s_other ν e_P e_b => part12a_nonvanishing_field p s_other ν e_P e_b,
   ⟨part12b_chunk_sqrt,
    fun g ℓ_ar D F b P M_ch T R_blk hg hℓ hD hMch hF hRblk hb hbFP hRaT hT0 =>
      part12b_kmark_widths g ℓ_ar D F b P M_ch T R_blk hg hℓ hD hMch hF hRblk hb hbFP hRaT hT0,
    part12b_global_counts,
    part12b_cell_init_energy⟩,
   part12c_sign_ledger⟩
