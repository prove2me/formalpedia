-- Prove2me | solution 1 for MonoidProdQ.lemma_20
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:08:45.506581+00:00
-- url     : https://prove2.me/submissions/e3a90587-5e33-4a20-9628-663bd7f39994

import Definitions.hex_5c.hex_61.Def_MonoidProdQ_IsAperiodic
import Definitions.hex_a8.hex_21.Def_MonoidProdQ_productBreadth
import Definitions.hex_f6.hex_31.Def_MonoidProdQ_kappaG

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

private theorem a179_kappa_le_breadth {M : Type*} [CommMonoid M] [DecidableEq M]
    (hM : IsAperiodic M) (G : Finset M) : kappaG G ≤ productBreadth G := by
  unfold kappaG
  refine iSup_le fun s => iSup_le fun x => ?_
  let w : List M := List.ofFn (fun i => (x i : M))
  have hw : ∀ a ∈ w, a ∈ G := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (x i).property
  apply le_trans (b := ⨅ (u : List M) (_ : u.Sublist w ∧ u.prod = w.prod),
      (u.length : ℕ∞))
  · refine le_iInf fun u => le_iInf fun hu => ?_
    obtain ⟨l, hl, heq⟩ := List.sublist_map_iff.mp
      (show u.Sublist ((List.finRange s).map (fun i => (x i : M))) by
        simpa only [w, List.ofFn_eq_map] using hu.1)
    have hln : l.Nodup := (List.nodup_finRange s).sublist hl
    have hp : subsetProd x l.toFinset = subsetProd x Finset.univ := by
      rw [subsetProd, subsetProd, List.prod_toFinset _ hln]
      rw [← heq, hu.2]
      simpa only [w, List.ofFn_eq_map] using
        (Fin.prod_univ_def (fun i => (x i : M))).symm
    have hc := Finset.card_le_card
      (a179_keep_essential hM x l.toFinset Finset.univ (Finset.subset_univ _) hp)
    rw [List.toFinset_card_of_nodup hln, ← List.length_map (fun i => (x i : M)),
      ← heq] at hc
    exact_mod_cast hc
  · exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)

private theorem a179_breadth_le_kappa {M : Type*} [CommMonoid M] [DecidableEq M]
    (G : Finset M) : productBreadth G ≤ kappaG G := by
  classical
  unfold productBreadth
  refine iSup_le fun w => iSup_le fun hw => ?_
  have hex : ∃ k : ℕ, ∃ u : List M, u.Sublist w ∧ u.prod = w.prod ∧ u.length = k :=
    ⟨w.length, w, List.Sublist.refl _, rfl, rfl⟩
  obtain ⟨u, huw, hup, hul⟩ := Nat.find_spec hex
  have hmin (v : List M) (hvu : v.Sublist u) (hvp : v.prod = u.prod) :
      u.length ≤ v.length := by
    rw [hul]
    exact Nat.find_min' hex ⟨v, hvu.trans huw, hvp.trans hup, rfl⟩
  let x : Fin u.length → G := fun i =>
    ⟨u.get i, hw _ (huw.subset (List.get_mem u i))⟩
  have hxu : List.ofFn (fun i => (x i : M)) = u := by
    exact List.ofFn_get u
  have hxp : subsetProd x Finset.univ = u.prod := by
    rw [subsetProd, Fin.prod_univ_def, ← List.ofFn_eq_map, hxu]
  have he : subsetEss x Finset.univ = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hi
    let v := a179_word (fun j => (x j : M)) (Finset.univ.erase i)
    have hvu : v.Sublist u := by
      rw [← hxu]
      exact a179_word_sublist _ _
    have hvp : v.prod = u.prod := by
      rw [a179_word_prod]
      exact hi.symm.trans hxp
    have hlen := hmin v hvu hvp
    rw [a179_word_length, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin] at hlen
    exact (Nat.not_le_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) (by decide))) hlen
  apply le_trans (b := (u.length : ℕ∞))
  · exact iInf_le_of_le u (iInf_le_of_le ⟨huw, hup⟩ le_rfl)
  · unfold kappaG
    apply le_iSup_of_le u.length
    apply le_iSup_of_le x
    simp only [he, Finset.card_univ, Fintype.card_fin, le_refl]

theorem solution {M : Type*} [CommMonoid M] [Finite M] [DecidableEq M]
    (hM : IsAperiodic M) (G : Finset M) :
    kappaG G = productBreadth G ∧
      ∀ (s : ℕ) (x : Fin s → G) (S T : Finset (Fin s)), S ⊆ T →
        subsetProd x S = subsetProd x T → subsetEss x T ⊆ S := by
  constructor
  · exact le_antisymm (a179_kappa_le_breadth hM G) (a179_breadth_le_kappa G)
  · intro s x S T hST hp
    exact a179_keep_essential hM x S T hST hp

