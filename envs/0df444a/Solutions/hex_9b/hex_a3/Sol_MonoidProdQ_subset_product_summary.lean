-- Prove2me | solution 1 for MonoidProdQ.subset_product_summary
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:12:43.645837+00:00
-- url     : https://prove2.me/submissions/d41e4c8c-1220-4440-861c-be9e6802d026

import Definitions.hex_5c.hex_61.Def_MonoidProdQ_IsAperiodic
import Definitions.hex_a8.hex_21.Def_MonoidProdQ_productBreadth
import Definitions.hex_2b.hex_5d.Def_MonoidProdQ_prodMap
import Definitions.hex_32.hex_9b.Def_MonoidProdQ_subsetProd
import Definitions.hex_4b.hex_af.Def_MonoidProdQ_IncrementalSummary_HasEssWidthLE
import Definitions.hex_9f.hex_85.Def_MonoidProdQ_subsetEss

set_option autoImplicit false

open MonoidProdQ

private theorem a179_mutual_mul_eq {M : Type*} [CommMonoid M]
    (hM : IsAperiodic M) (x y a b : M) (hx : x = y * a) (hy : y = x * b) : x = y := by
  obtain ⟨k, hk, hka⟩ := hM a
  have hfix : y * (a * b) = y := by
    rw [← mul_assoc, ← hx, ← hy]
  have hpow (n : ℕ) : y * (a * b) ^ n = y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, hfix]
  calc
    x = y * a := hx
    _ = (y * (a * b) ^ k) * a := by rw [hpow k]
    _ = y * (a ^ (k + 1) * b ^ k) := by
      rw [mul_pow, pow_succ]
      ac_rfl
    _ = y * (a ^ k * b ^ k) := by rw [← hka]
    _ = y * (a * b) ^ k := by rw [mul_pow]
    _ = y := hpow k

private theorem a179_dvd_antisymm {M : Type*} [CommMonoid M]
    (hM : IsAperiodic M) {x y : M} (hxy : x ∣ y) (hyx : y ∣ x) : x = y := by
  obtain ⟨a, ha⟩ := hyx
  obtain ⟨b, hb⟩ := hxy
  exact a179_mutual_mul_eq hM x y a b ha hb

private theorem a179_intermediate_prod {M I : Type*} [CommMonoid M] [DecidableEq I]
    (hM : IsAperiodic M) (x : I → M) (S U T : Finset I)
    (hSU : S ⊆ U) (hUT : U ⊆ T)
    (hST : (∏ i ∈ S, x i) = ∏ i ∈ T, x i) :
    (∏ i ∈ U, x i) = ∏ i ∈ T, x i := by
  apply a179_dvd_antisymm hM
  · exact Finset.prod_dvd_prod_of_subset U T x hUT
  · rw [← hST]
    exact Finset.prod_dvd_prod_of_subset S U x hSU

private theorem a179_keep_essential {M : Type*} [CommMonoid M] [DecidableEq M]
    (hM : IsAperiodic M) {G : Finset M} {s : ℕ} (x : Fin s → G)
    (S T : Finset (Fin s)) (hST : S ⊆ T)
    (hp : subsetProd x S = subsetProd x T) : subsetEss x T ⊆ S := by
  intro i hi
  obtain ⟨hiT, hi⟩ := Finset.mem_filter.mp hi
  by_contra hn
  have hSE : S ⊆ T.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨by intro h; subst j; exact hn hj, hST hj⟩
  exact hi (a179_intermediate_prod hM (fun j => (x j : M)) S (T.erase i) T
    hSE (Finset.erase_subset _ _) hp).symm

private def a179_word {M : Type*} {s : ℕ} (x : Fin s → M)
    (S : Finset (Fin s)) : List M :=
  ((List.finRange s).filter (fun i => decide (i ∈ S))).map x

private theorem a179_word_indices {s : ℕ} (S : Finset (Fin s)) :
    ((List.finRange s).filter (fun i => decide (i ∈ S))).toFinset = S := by
  ext i
  simp

private theorem a179_word_length {M : Type*} {s : ℕ} (x : Fin s → M)
    (S : Finset (Fin s)) : (a179_word x S).length = S.card := by
  rw [a179_word, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange s).filter _), a179_word_indices]

private theorem a179_word_prod {M : Type*} [CommMonoid M] {s : ℕ} (x : Fin s → M)
    (S : Finset (Fin s)) : (a179_word x S).prod = ∏ i ∈ S, x i := by
  rw [a179_word, ← List.prod_toFinset x ((List.nodup_finRange s).filter _),
    a179_word_indices]

private theorem a179_word_sublist {M : Type*} {s : ℕ} (x : Fin s → M)
    (S : Finset (Fin s)) : (a179_word x S).Sublist (List.ofFn x) := by
  rw [List.ofFn_eq_map]
  exact List.filter_sublist.map x

private theorem a179_essential_le_breadth {M : Type*} [CommMonoid M] [DecidableEq M]
    (hM : IsAperiodic M) (G : Finset M) {n : ℕ} (x : Fin n → G)
    (T : Finset (Fin n)) : ((subsetEss x T).card : ℕ∞) ≤ productBreadth G := by
  let w := a179_word (fun i => (x i : M)) T
  have hw : ∀ a ∈ w, a ∈ G := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact (x i).property
  apply le_trans (b := ⨅ (u : List M) (_ : u.Sublist w ∧ u.prod = w.prod),
      (u.length : ℕ∞))
  · refine le_iInf fun u => le_iInf fun hu => ?_
    obtain ⟨l, hl, heq⟩ := List.sublist_map_iff.mp hu.1
    have hln : l.Nodup := ((List.nodup_finRange n).filter _).sublist hl
    have hlT : l.toFinset ⊆ T := by
      intro i hi
      have hmem := hl.subset (List.mem_toFinset.mp hi)
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    have hp : subsetProd x l.toFinset = subsetProd x T := by
      rw [subsetProd, List.prod_toFinset _ hln, ← heq, hu.2]
      exact a179_word_prod _ _
    have hc := Finset.card_le_card (a179_keep_essential hM x l.toFinset T hlT hp)
    rw [List.toFinset_card_of_nodup hln, ← List.length_map (fun i => (x i : M)),
      ← heq] at hc
    exact_mod_cast hc
  · exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)

theorem solution {M : Type*} [CommMonoid M] [Fintype M] [DecidableEq M]
    (hM : IsAperiodic M) (G : Finset M) (hG : G.Nonempty) (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : IncrementalSummary (prodMap G n) Finset.univ M,
      S.q0 = 1 ∧ (∀ (i : Fin n) (p : M) (a : G), S.δ i p a = p * (a : M)) ∧ S.g = id ∧
      (∀ (x : Fin n → G) (T : Finset (Fin n)), S.s x T = subsetProd x T) ∧
      S.HasEssWidthLE ((min (n : ℕ∞) (productBreadth G)).toNat : ℝ) := by
  let S : IncrementalSummary (prodMap G n) Finset.univ M := {
    q0 := 1
    δ := fun _ p a => p * (a : M)
    g := id
    s := fun x T => subsetProd x T
    s_empty := by intro x _; simp [subsetProd]
    s_insert := by
      intro x _ T i hi
      simp only [subsetProd, Finset.prod_insert hi, mul_comm]
    readout := by
      intro x _
      simp only [prodMap, subsetProd, id_eq, Fin.prod_univ_def, List.ofFn_eq_map]
  }
  refine ⟨S, rfl, (fun _ _ _ => rfl), rfl, (fun _ _ => rfl), ?_⟩
  intro x _ T
  change ((subsetEss x T).card : ℝ) ≤ _
  have hncard : (subsetEss x T).card ≤ n := by
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hbound : ((subsetEss x T).card : ℕ∞) ≤ min (n : ℕ∞) (productBreadth G) := by
    exact le_min (by exact_mod_cast hncard) (a179_essential_le_breadth hM G x T)
  have hfin : min (n : ℕ∞) (productBreadth G) ≠ ⊤ := by
    exact ne_top_of_le_ne_top (by simp) (min_le_left _ _)
  have hnat := ENat.toNat_le_toNat hbound hfin
  simp only [ENat.toNat_natCast] at hnat
  exact_mod_cast hnat

