-- Prove2me | solution 1 for ScatCaps.Caps.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T18:08:53.538381+00:00
-- url     : https://prove2.me/submissions/6a7b735f-6e77-4c2c-8363-5a4abe91c44f

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model

namespace ScatCapsAux

open Polynomial in
lemma card_fixed (E : Type*) [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) (hQ : 2 ≤ Q)
    (hdvd : Q - 1 ∣ Fintype.card E - 1) :
    (Finset.univ.filter (fun x : E => x ^ Q = x)).card = Q := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf g = Fintype.card E - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hprim : IsPrimitiveRoot (g : E) (Fintype.card E - 1) := by
    rw [← hord, ← orderOf_units]; exact IsPrimitiveRoot.orderOf _
  have hk : (Fintype.card E - 1) / (Q - 1) ≠ 0 := by
    have : 0 < Fintype.card E - 1 := by
      have := Fintype.one_lt_card (α := E); omega
    exact (Nat.div_pos (Nat.le_of_dvd this hdvd) (by omega)).ne'
  have hprim' := hprim.pow_of_dvd hk (Nat.div_dvd_of_dvd hdvd)
  rw [Nat.div_div_self hdvd (by have := Fintype.one_lt_card (α := E); omega)] at hprim'
  have hc := hprim'.card_nthRootsFinset
  have heq : Finset.univ.filter (fun x : E => x ^ Q = x) =
      insert 0 (nthRootsFinset (Q - 1) (1 : E)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      mem_nthRootsFinset (show 0 < Q - 1 by omega)]
    constructor
    · intro hx
      by_cases h0 : x = 0
      · left; exact h0
      · right
        have : x ^ (Q - 1) * x = 1 * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hx, one_mul]
        exact mul_right_cancel₀ h0 this
    · rintro (rfl | hx)
      · exact zero_pow (by omega)
      · rw [show Q = Q - 1 + 1 by omega, pow_succ, hx, one_mul]
  rw [heq, Finset.card_insert_of_notMem, hc]
  · omega
  · rw [mem_nthRootsFinset (show 0 < Q - 1 by omega)]
    rw [zero_pow (by omega)]; exact zero_ne_one

lemma mem_sub (E : Type*) [Field E] (p h q d : ℕ) [ExpChar E p] (hq : q = p ^ h) (x : E) :
    x ∈ ScatCaps.LinearSets.subfieldOf E p h d ↔ x ^ q ^ d = x := by
  unfold ScatCaps.LinearSets.subfieldOf
  rw [RingHom.mem_eqLocusField, iterateFrobenius_def, hq, ← pow_mul]
  rfl

lemma card_sub (E : Type*) [Field E] [Fintype E] (p h q d m : ℕ) [ExpChar E p] (hq : q = p ^ h)
    (hq2 : 2 ≤ q) (hd : 0 < d) (hdm : d ∣ m) (hcard : Fintype.card E = q ^ m) :
    Nat.card (ScatCaps.LinearSets.subfieldOf E p h d) = q ^ d := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight (mem_sub E p h q d hq)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  apply card_fixed E (q ^ d)
  · calc 2 ≤ q := hq2
      _ ≤ q ^ d := Nat.le_self_pow hd.ne' q
  · rw [hcard]; exact Nat.pow_sub_one_dvd_pow_sub_one q hdm

end ScatCapsAux

namespace ScatCapsAux
open ScatCaps.LinearSets

lemma two_eq_zero (E : Type*) [Field E] [ExpChar E 2] : (2 : E) = 0 := by
  have h := add_pow_expChar (1 : E) 1 (p := 2)
  rw [one_pow, one_add_one_eq_two] at h
  have : (2 : E) * (2 - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h0 | h1
  · exact h0
  · exfalso; have : (1 : E) = 0 := by linear_combination h1
    exact one_ne_zero this

/-- Algebra behind equation (5) ⇒ G(s) = 0, characteristic 2. -/
lemma algG {R : Type*} [CommRing R] (x x1 x2 y y1 y2 b b2 A : R) (h2 : (2 : R) = 0)
    (e5 : (x2 ^ 2 + b2 * x1 ^ 2) * (y ^ 2 + b * y2 ^ 2) + A * (x2 * y) =
      (x ^ 2 + b * x2 ^ 2) * (y2 ^ 2 + b2 * y1 ^ 2) + A * (x * y2)) :
    (x * y2 - y * x2) ^ 2 + b2 * (x1 * y - y1 * x) ^ 2 + b * b2 * (x2 * y1 - y2 * x1) ^ 2 +
      A * (x * y2 - y * x2) = 0 := by
  linear_combination e5 + (x ^ 2 * y2 ^ 2 - x * y * x2 * y2 + b2 * (x ^ 2 * y1 ^ 2 - x * x1 * y * y1)
    + b * b2 * (x2 ^ 2 * y1 ^ 2 - x1 * x2 * y1 * y2) + A * (x * y2 - y * x2)) * h2

lemma alg17 {R : Type*} [CommRing R] (s s1 s2 b b1 b2 A : R) (h2 : (2 : R) = 0)
    (G : s ^ 2 + b2 * s1 ^ 2 + b * b2 * s2 ^ 2 + A * s = 0)
    (G' : s1 ^ 2 + b * s2 ^ 2 + b1 * b * s ^ 2 + A * s1 = 0) :
    (1 + b * b1 * b2) * s ^ 2 + A * s + A * b2 * s1 = 0 := by
  linear_combination G + b2 * G' - (b2 * s1 ^ 2 + b * b2 * s2 ^ 2) * h2

end ScatCapsAux

namespace ScatCapsAux
open Polynomial

lemma esymm_hom {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (s : Multiset R) (k : ℕ) : φ (s.esymm k) = (s.map φ).esymm k := by
  unfold Multiset.esymm
  rw [map_multiset_sum, Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro t _
  exact map_multiset_prod φ t

lemma esymm_vals_zero {F : Type*} [Field F] [Fintype F] (f : F[X]) (d k : ℕ)
    (hd : f.natDegree ≤ d) (hk : 1 ≤ k) (hkd : k * d + 2 ≤ Fintype.card F)
    (hf0 : f.eval 0 = 0) :
    (Finset.univ.val.map (fun x => f.eval x)).esymm k = 0 := by
  classical
  set g : F → F[X] := fun x => f.comp (C x * X) with hg
  set c := (Finset.univ.val.map g).esymm k with hc
  have hev : ∀ b : F, c.eval b = (Finset.univ.val.map (fun x => f.eval (x * b))).esymm k := by
    intro b
    rw [hc, ← coe_evalRingHom, esymm_hom, Multiset.map_map]
    congr 2; funext x
    show eval b (f.comp (C x * X)) = _
    rw [eval_comp, eval_mul, eval_C, eval_X]
  have hdeg : c.natDegree ≤ k * d := by
    rw [hc, Finset.esymm_map_val]
    apply natDegree_sum_le_of_forall_le
    intro t ht
    rw [Finset.mem_powersetCard] at ht
    calc natDegree (t.prod g) ≤ ∑ x ∈ t, natDegree (g x) := natDegree_prod_le _ _
      _ ≤ ∑ x ∈ t, d := Finset.sum_le_sum (fun x _ => by
          calc natDegree (f.comp (C x * X)) ≤ natDegree f * natDegree (C x * X) :=
                natDegree_comp_le
            _ ≤ d * 1 := Nat.mul_le_mul hd ((natDegree_C_mul_le x X).trans natDegree_X_le)
            _ = d := mul_one d)
      _ = k * d := by rw [Finset.sum_const, ht.2, smul_eq_mul]
  set A := (Finset.univ.val.map (fun x => f.eval x)).esymm k with hA
  have hconst : c - C A = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (Finset.univ.erase 0)
    · intro b hb
      have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
      rw [eval_sub, eval_C, hev]
      have : Finset.univ.val.map (fun x => f.eval (x * b)) =
          Finset.univ.val.map (fun x => f.eval x) := by
        have e := Multiset.map_univ_val_equiv (Equiv.mulRight₀ b hb0)
        conv_rhs => rw [← e]
        rw [Multiset.map_map]; rfl
      rw [this, sub_self]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      calc (c - C A).natDegree ≤ max c.natDegree (C A).natDegree := natDegree_sub_le _ _
        _ ≤ k * d := by rw [natDegree_C]; omega
        _ < _ := by omega
  have h0 := congrArg (eval 0) hconst
  rw [eval_sub, eval_C, hev, eval_zero] at h0
  have hrep : Finset.univ.val.map (fun x : F => f.eval (x * 0)) =
      Multiset.replicate (Fintype.card F) 0 := by
    simp only [mul_zero, hf0]
    rw [Multiset.map_const', Finset.card_val, Finset.card_univ]
  rw [hrep] at h0
  have hz : (Multiset.replicate (Fintype.card F) (0 : F)).esymm k = 0 := by
    unfold Multiset.esymm
    apply Multiset.sum_eq_zero
    intro p hp
    rw [Multiset.mem_map] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    rw [Multiset.mem_powersetCard] at ht
    have : t = Multiset.replicate k 0 := by
      rw [Multiset.eq_replicate]
      exact ⟨ht.2, fun x hx => Multiset.eq_of_mem_replicate (Multiset.mem_of_le ht.1 hx)⟩
    rw [this, Multiset.prod_replicate, zero_pow (by omega)]
  rw [hz] at h0
  linear_combination -h0

/-- Wan's bound, in the form needed: a non-injective polynomial map misses at least `K` values. -/
lemma wan (F : Type*) [Field F] [Fintype F] [DecidableEq F] (f : F[X]) (d K : ℕ)
    (hd : f.natDegree ≤ d) (hd1 : 1 ≤ d) (hK : (K - 1) * d + 2 ≤ Fintype.card F)
    (hf0 : f.eval 0 = 0) (hni : ¬ Function.Injective (fun x => f.eval x)) :
    (Finset.univ.image (fun x => f.eval x)).card + K ≤ Fintype.card F := by
  classical
  set q := Fintype.card F with hqdef
  set vf : Multiset F := Finset.univ.val.map (fun x => f.eval x) with hvf
  set vi : Multiset F := Finset.univ.val.map (fun x : F => x) with hvi
  have cvf : Multiset.card vf = q := by rw [hvf, Multiset.card_map]; rfl
  have cvi : Multiset.card vi = q := by rw [hvi, Multiset.card_map]; rfl
  set Pf := (vf.map fun t => X - C t).prod with hPf
  set Pi := (vi.map fun t => X - C t).prod with hPi
  set D := Pf - Pi with hD
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- esymm vanishing
  have ef : ∀ k, 1 ≤ k → k ≤ K - 1 → vf.esymm k = 0 := fun k hk hkK =>
    esymm_vals_zero f d k hd hk (by nlinarith) hf0
  have ei : ∀ k, 1 ≤ k → k ≤ K - 1 → vi.esymm k = 0 := by
    intro k hk hkK
    have := esymm_vals_zero (X : F[X]) 1 k natDegree_X_le hk (by nlinarith) (by simp)
    rw [hvi, Multiset.map_id']; simpa using this
  have hDdeg : D.natDegree ≤ q - K := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have hj' : q - K < j := by exact_mod_cast hj
    rw [hD, coeff_sub]
    by_cases hjq : j ≤ q
    · rw [hPf, hPi, Multiset.prod_X_sub_C_coeff _ (by rw [cvf]; exact hjq),
        Multiset.prod_X_sub_C_coeff _ (by rw [cvi]; exact hjq), cvf, cvi]
      by_cases hjq' : j = q
      · subst hjq'; rw [Nat.sub_self]; simp [Multiset.esymm, Multiset.powersetCard_zero_left]
      · rw [ef (q - j) (by omega) (by omega), ei (q - j) (by omega) (by omega)]; ring
    · push Not at hjq
      have h1 : Pf.coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [hPf, natDegree_multiset_prod_X_sub_C_eq_card, cvf]; exact hjq
      have h2 : Pi.coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [hPi, natDegree_multiset_prod_X_sub_C_eq_card, cvi]; exact hjq
      rw [h1, h2, sub_zero]
  by_cases hD0 : D = 0
  · exfalso; apply hni
    have hPP : Pf = Pi := sub_eq_zero.mp hD0
    have hr := congrArg roots hPP
    rw [hPf, hPi, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at hr
    have hnd : vf.Nodup := by
      rw [hr, hvi, Multiset.map_id']; exact Finset.univ.nodup
    rw [hvf] at hnd
    intro x y hxy
    exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnd x (Finset.mem_univ _) y
      (Finset.mem_univ _) hxy
  · have hsub : (Finset.univ.image (fun x => f.eval x)).val ⊆ D.roots := by
      intro c hc
      rw [Finset.mem_val, Finset.mem_image] at hc
      obtain ⟨a, -, rfl⟩ := hc
      rw [mem_roots hD0, IsRoot, hD, eval_sub, hPf, hPi, eval_multiset_prod, eval_multiset_prod]
      have z1 : (0 : F) ∈ (vf.map fun t => X - C t).map (eval (f.eval a)) := by
        rw [Multiset.mem_map]
        exact ⟨X - C (f.eval a), Multiset.mem_map.mpr ⟨f.eval a,
          Multiset.mem_map.mpr ⟨a, Finset.mem_univ_val _, rfl⟩, rfl⟩, by simp⟩
      have z2 : (0 : F) ∈ (vi.map fun t => X - C t).map (eval (f.eval a)) := by
        rw [Multiset.mem_map]
        exact ⟨X - C (f.eval a), Multiset.mem_map.mpr ⟨f.eval a,
          Multiset.mem_map.mpr ⟨f.eval a, Finset.mem_univ_val _, rfl⟩, rfl⟩, by simp⟩
      rw [Multiset.prod_eq_zero z1, Multiset.prod_eq_zero z2, sub_zero]
    have := card_le_degree_of_subset_roots hsub
    have : K - 1 ≤ (K - 1) * d := Nat.le_mul_of_pos_right _ hd1
    omega

end ScatCapsAux

namespace ScatCapsAux
open ScatCaps.LinearSets Polynomial

lemma relNorm3 {E : Type*} [Field E] (n : ℕ) (hn : 0 < n) (x : E) :
    relNorm 2 (3 * n) n x = x ^ (2 ^ (2 * n) + 2 ^ n + 1) := by
  unfold relNorm
  rw [show 3 * n / n = 3 by rw [Nat.mul_div_cancel _ hn], Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    mul_zero, pow_zero, pow_one, mul_one, mul_comm n 2, pow_add, pow_add, pow_one]
  ring

/-- Core of Lemma 2.8, inside the finite field `F` of order `2^(3n)`. -/
lemma core28 (F : Type*) [Field F] [Fintype F] [DecidableEq F] [ExpChar F 2] (n : ℕ) (hn : 1 < n)
    (hF : Fintype.card F = 2 ^ (3 * n)) :
    ∃ b : F, b ≠ 0 ∧ b ^ (2 ^ (2 * n) + 2 ^ n + 1) ≠ 1 ∧
      ∀ z : F, z ≠ 0 → b * z ^ (2 ^ (2 * n + 1) - 1) ≠ 1 - z := by
  classical
  have h2 : (2 : F) = 0 := two_eq_zero F
  set u := 2 ^ n with hu
  set v := 2 ^ (n - 1) with hv
  set K := 2 ^ (2 * n) + u + 1 with hKdef
  have huv : u = 2 * v := by rw [hu, hv, ← pow_succ']; congr 1; omega
  have hv2 : 2 ≤ v := by
    rw [hv]; calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hu2 : 2 ^ (2 * n) = u * u := by rw [hu, ← pow_add]; ring_nf
  have hQ : Fintype.card F = u * u * u := by rw [hF, hu, ← pow_add, ← pow_add]; ring_nf
  have hK : K = u * u + u + 1 := by rw [hKdef, hu2]
  have hQK : (u - 1) * K = Fintype.card F - 1 := by
    rw [hK, hQ]
    obtain ⟨w, hw⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
    rw [hw]; simp only [Nat.add_sub_cancel]; ring_nf; omega
  -- Frobenius powers are bijective
  have surjv : ∀ c : F, ∃ y : F, y ^ v = c := by
    intro c
    have hinj : Function.Injective (iterateFrobenius F 2 (n - 1)) := (iterateFrobenius F 2 (n - 1)).injective
    obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.mp hinj) c
    exact ⟨y, by rw [← hy, iterateFrobenius_def]⟩
  -- the polynomial G
  set G : F[X] := X ^ (u - 1) + X ^ (v - 1) with hG
  have hGe : ∀ t : F, G.eval t = t ^ (u - 1) + t ^ (v - 1) := fun t => by
    rw [hG, eval_add, eval_pow, eval_pow, eval_X]
  have hGdeg : G.natDegree ≤ u - 1 := by
    rw [hG]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_X_pow_le _
    · exact (natDegree_X_pow_le _).trans (by omega)
  have hG0 : G.eval 0 = 0 := by
    rw [hGe, zero_pow (by omega), zero_pow (by omega), add_zero]
  have hni : ¬ Function.Injective (fun x => G.eval x) := by
    intro hinj
    have : G.eval 1 = G.eval 0 := by
      rw [hG0, hGe, one_pow, one_pow, one_add_one_eq_two, h2]
    exact one_ne_zero (hinj this)
  have hW := ScatCapsAux.wan F G (u - 1) K hGdeg (by omega) (by
    rw [hQ, hK]
    obtain ⟨w, hw⟩ : ∃ w, u = w + 2 := ⟨u - 2, by omega⟩
    rw [hw]; simp only [Nat.add_sub_cancel, show w + 2 - 1 = w + 1 by omega]; ring_nf; omega)
    hG0 hni
  set I := Finset.univ.image (fun x => G.eval x) with hI
  -- a norm-one value of G
  obtain ⟨τ, hτ⟩ : ∃ τ : F, τ ^ u ≠ τ := by
    by_contra H; push Not at H
    have hc := ScatCapsAux.card_fixed F u (by omega) (by
      rw [hQ]; exact ⟨u * u + u + 1, by
        obtain ⟨w, hw⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
        rw [hw]; simp only [Nat.add_sub_cancel]; ring_nf; omega⟩)
    have : (Finset.univ.filter (fun x : F => x ^ u = x)) = Finset.univ :=
      Finset.filter_true_of_mem (fun x _ => H x)
    rw [this, Finset.card_univ, hQ] at hc
    nlinarith
  have hτ0 : τ ≠ 0 := by intro h0; apply hτ; rw [h0, zero_pow (by omega)]
  have hτ1 : τ ^ (u - 1) ≠ 1 := by
    intro h1; apply hτ
    rw [show u = (u - 1) + 1 by omega, pow_succ, h1, one_mul]
  set w := 1 + τ ^ (u - 1) with hw
  have hw0 : w ≠ 0 := by
    intro h0; apply hτ1
    linear_combination -h0 + τ ^ (u - 1) * h2
  obtain ⟨y, hy⟩ := surjv w⁻¹
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hy; exact (inv_ne_zero hw0) hy.symm
  have hGy : G.eval y = (τ * y) ^ (u - 1) := by
    rw [hGe, mul_pow]
    have e1 : y ^ (u - 1) = y ^ v * y ^ (v - 1) := by rw [← pow_add]; congr 1; omega
    have e2 : y ^ v * w = 1 := by rw [hy, inv_mul_cancel₀ hw0]
    rw [e1]
    linear_combination (-(y ^ (v - 1))) * e2 + (y ^ v * y ^ (v - 1)) * h2
  set c0 := G.eval y with hc0
  have hc0I : c0 ∈ I := Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
  have hc0K : c0 ^ K = 1 := by
    rw [hGy, ← pow_mul, hQK]
    exact FiniteField.pow_card_sub_one_eq_one _ (mul_ne_zero hτ0 hy0)
  -- the norm-one set
  have hN1 : (Finset.univ.filter (fun c : F => c ^ K = 1)).card ≤ K := by
    have hsub : Finset.univ.filter (fun c : F => c ^ K = 1) ⊆ (nthRoots K (1 : F)).toFinset := by
      intro c hc
      rw [Finset.mem_filter] at hc
      rw [Multiset.mem_toFinset, mem_nthRoots (by omega)]; exact hc.2
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      (card_nthRoots K 1))
  -- a value outside the image of G with norm ≠ 1
  obtain ⟨c, hcI, hcK⟩ : ∃ c : F, c ∉ I ∧ c ^ K ≠ 1 := by
    by_contra H; push Not at H
    have hsub : Finset.univ \ I ⊆ (Finset.univ.filter (fun c : F => c ^ K = 1)).erase c0 := by
      intro c hc
      rw [Finset.mem_sdiff] at hc
      rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun h => hc.2 (h ▸ hc0I), Finset.mem_univ _, H c hc.2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_erase_of_mem (s := Finset.univ.filter (fun c : F => c ^ K = 1)) (a := c0)
        (by simp [hc0K])] at h1
    omega
  obtain ⟨b, hb⟩ := surjv c
  refine ⟨b, ?_, ?_, ?_⟩
  · intro h0; apply hcI; rw [← hb, h0, zero_pow (by omega), ← hG0]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  · intro h1; apply hcK; rw [← hb, ← pow_mul, mul_comm, pow_mul, h1, one_pow]
  · intro z hz0 hbz
    apply hcI
    have hzQ : z ^ (u * u * u) = z := by rw [← hQ]; exact FiniteField.pow_card z
    have e1 := congrArg (· ^ v) hbz
    rw [mul_pow, sub_pow_expChar_pow_of_commute, one_pow] at e1
    · have hjv : (2 ^ (2 * n + 1) - 1) * v + v = u * u * u := by
        have : 2 ^ (2 * n + 1) = 2 * (u * u) := by rw [pow_succ, hu2]; ring
        rw [this, huv]
        have hle : v ≤ 2 * (2 * v * (2 * v)) * v := by nlinarith
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hle]; ring
      have e2 : b ^ v * z = (1 - z ^ v) * z ^ v := by
        have := congrArg (· * z ^ v) e1
        rw [mul_assoc, ← pow_mul, ← pow_add, hjv, hzQ] at this
        exact this
      have hGz : G.eval z = c := by
        rw [hGe, ← hb]
        apply mul_right_cancel₀ hz0
        have ea : z ^ (u - 1) * z = z ^ u := by rw [← pow_succ]; congr 1; omega
        have eb : z ^ (v - 1) * z = z ^ v := by rw [← pow_succ]; congr 1; omega
        rw [add_mul, ea, eb, e2, huv, pow_mul, sq]
        linear_combination (z ^ v * z ^ v) * h2
      exact Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hGz⟩
    · exact Commute.one_left _

end ScatCapsAux

namespace ScatCapsAux
open ScatCaps.LinearSets

lemma main28 (E : Type*) [Field E] [Fintype E] [ExpChar E 2] (n : ℕ) (hn : 1 < n)
    (hE : Fintype.card E = 2 ^ (6 * n)) :
    ∃ b ∈ subfieldOf E 2 1 (3 * n), b ≠ 0 ∧ relNorm 2 (3 * n) n b ≠ 1 ∧
      ∀ z ∈ subfieldOf E 2 1 (3 * n), z ≠ 0 → b * z ^ (2 ^ (2 * n + 1) - 1) ≠ 1 - z := by
  classical
  set S := subfieldOf E 2 1 (3 * n) with hS
  have hcS : Nat.card S = 2 ^ (3 * n) :=
    card_sub E 2 1 2 (3 * n) (6 * n) rfl le_rfl (by omega) ⟨2, by ring⟩ hE
  letI : Fintype S := Fintype.ofFinite S
  have hF : Fintype.card S = 2 ^ (3 * n) := by rw [← Nat.card_eq_fintype_card, hcS]
  have h2E : (2 : E) = 0 := two_eq_zero E
  have h2S : (2 : S) = 0 := Subtype.ext (by
    show ((2 : S) : E) = ((0 : S) : E)
    push_cast; exact h2E)
  haveI : CharP S 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2S
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨b, hb0, hbK, hbz⟩ := core28 S n hn hF
  refine ⟨b, b.2, fun h => hb0 (Subtype.ext h), ?_, ?_⟩
  · rw [relNorm3 n (by omega)]
    intro h1; apply hbK
    apply Subtype.ext
    push_cast; exact h1
  · intro z hz hz0 hbz'
    apply hbz ⟨z, hz⟩ (fun h => hz0 (congrArg Subtype.val h))
    apply Subtype.ext
    push_cast; exact hbz'

lemma main29 (E : Type*) [Field E] [Fintype E] [ExpChar E 2] (n : ℕ) (hn : 1 < n)
    (hE : Fintype.card E = 2 ^ (6 * n)) :
    ∃ b ∈ subfieldOf E 2 1 (3 * n), b ≠ 0 ∧
      ∀ x ∈ subfieldOf E 2 1 (3 * n), x ≠ 0 →
        binom 2 n 1 1 b x / x ∉ subfieldOf E 2 1 n := by
  obtain ⟨b, hbS, hb0, hbN, hbz⟩ := main28 E n hn hE
  refine ⟨b, hbS, hb0, ?_⟩
  intro x hx hx0 hmem
  have h2 : (2 : E) = 0 := two_eq_zero E
  have hxQ : x ^ 2 ^ (3 * n) = x := (mem_sub E 2 1 2 (3 * n) rfl x).mp hx
  rw [relNorm3 n (by omega)] at hbN
  have hm1 : ∀ w, w ∈ subfieldOf E 2 1 n ↔ w ^ 2 ^ n = w := mem_sub E 2 1 2 n rfl
  have hgS : binom 2 n 1 1 b x / x ∈ subfieldOf E 2 1 (3 * n) := by
    refine div_mem ?_ hx
    rw [binom]
    exact add_mem (mul_mem (one_mem _) (pow_mem hx _)) (mul_mem hbS (pow_mem hx _))
  set g := binom 2 n 1 1 b x / x with hg
  have hgx : g * x = x ^ 2 + b * x ^ 2 ^ (2 * n + 1) := by
    rw [hg, div_mul_cancel₀ _ hx0, binom, pow_one, one_mul]
  have hgu : g ^ 2 ^ n = g := (hm1 g).mp hmem
  have hu2 : (2 : ℕ) ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← pow_add]; ring_nf
  have h2n1 : (2 : ℕ) ^ (2 * n + 1) = 2 * (2 ^ n * 2 ^ n) := by rw [pow_succ, hu2]; ring
  have hQ : (2 : ℕ) ^ (3 * n) = 2 ^ n * 2 ^ n * 2 ^ n := by rw [← pow_add, ← pow_add]; ring_nf
  have hu1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [hu2] at hbN
  rw [h2n1] at hgx hbz
  rw [hQ] at hxQ
  clear hm1 hmem hu2 h2n1 hQ hE
  generalize 2 ^ n = u at *
  have hQ1 : 1 ≤ u * u * u := Nat.mul_pos (Nat.mul_pos hu1 hu1) hu1
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = u * u * u := ⟨u * u * u - 1, by omega⟩
  have hx1 : x ^ N = 1 := by
    apply mul_left_cancel₀ hx0
    rw [mul_one, ← pow_succ', hN, hxQ]
  by_cases hg0 : g = 0
  · apply hbN
    rw [hg0, zero_mul] at hgx
    have e1 : b * x ^ (2 * (u * u)) = x ^ 2 := by linear_combination -hgx - x ^ 2 * h2
    have e2 := congrArg (· ^ (u * u + u + 1)) e1
    simp only [mul_pow, ← pow_mul] at e2
    have hexp : 2 * (u * u) * (u * u + u + 1) = 2 * (u * u + u + 1) + 2 * (u + 1) * N := by
      nlinarith [hN]
    rw [hexp, show x ^ (2 * (u * u + u + 1) + 2 * (u + 1) * N) = x ^ (2 * (u * u + u + 1)) by
      rw [pow_add, mul_comm (2 * (u + 1)) N, pow_mul x N, hx1, one_pow, mul_one]] at e2
    exact mul_right_cancel₀ (pow_ne_zero _ hx0) (by rw [one_mul]; exact e2)
  · have hguu : g ^ (u * u) = g := by rw [pow_mul, hgu, hgu]
    set z := x / g with hz
    have hz0 : z ≠ 0 := div_ne_zero hx0 hg0
    have hzS : z ∈ subfieldOf E 2 1 (3 * n) := div_mem hx hgS
    apply hbz z hzS hz0
    apply mul_left_cancel₀ hz0
    have hzj : z * z ^ (2 * (u * u) - 1) = z ^ (2 * (u * u)) := by
      rw [← pow_succ', Nat.sub_add_cancel (by nlinarith)]
    have hg2 : g ^ (2 * (u * u)) = g ^ 2 := by rw [mul_comm, pow_mul, hguu]
    calc z * (b * z ^ (2 * (u * u) - 1)) = b * z ^ (2 * (u * u)) := by rw [← hzj]; ring
      _ = b * x ^ (2 * (u * u)) / g ^ 2 := by rw [hz, div_pow, hg2]; ring
      _ = z * (1 - z) := by
        rw [hz]
        field_simp
        linear_combination -hgx

end ScatCapsAux

theorem solution (E : Type*) [Field E] [Fintype E] [CharP E 2] (n : ℕ) (hn : 1 < n)
    (hE : Fintype.card E = 2 ^ (6 * n)) :
    ∃ b ∈ ScatCaps.LinearSets.subfieldOf E 2 1 (3 * n), b ≠ 0 ∧
      (∀ s ∈ ScatCaps.LinearSets.subfieldOf E 2 1 (3 * n), s ≠ 0 → (1 - s) / s ^ (2 ^ (2 * n + 1) - 1) ≠ b) ∧
      ScatCaps.LinearSets.relNorm 2 (3 * n) n b ≠ 1 := by
  obtain ⟨b, hbS, hb0, hbN, hbz⟩ := ScatCapsAux.main28 E n hn hE
  refine ⟨b, hbS, hb0, fun s hs hs0 hb => hbz s hs hs0 ?_, hbN⟩
  rw [← hb, div_mul_cancel₀ _ (pow_ne_zero _ hs0)]
