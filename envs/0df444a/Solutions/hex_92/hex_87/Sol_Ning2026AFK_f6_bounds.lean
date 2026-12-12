-- Prove2me | solution 1 for Ning2026AFK.f6_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T15:16:54.202393+00:00
-- url     : https://prove2.me/submissions/04faad0e-5eb4-49f6-a253-442bad6c176c

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

set_option maxHeartbeats 25600000

open Ning2026AFK

namespace Ning2026AFK


theorem sum_pow_eq_zero_of_a_eq_zero_or_not_dvd {p : ℕ} [Fact p.Prime] {a : ℕ}
    (h : a = 0 ∨ ¬ (p - 1) ∣ a) :
    ∑ t : ZMod p, t ^ a = 0 := by
  rcases h with rfl | hdvd
  · simp
  · have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp1 : 0 < p - 1 := by omega
    set b := a % (p - 1) with hb
    have hbpos : 0 < b := by
      rw [hb, Nat.pos_iff_ne_zero]
      intro hb0
      exact hdvd (Nat.dvd_of_mod_eq_zero hb0)
    have hblt : b < p - 1 := Nat.mod_lt _ hp1
    obtain ⟨u, hu0, hua⟩ : ∃ u : ZMod p, u ≠ 0 ∧ u ^ a ≠ 1 := by
      by_contra hcon
      have hcon' : ∀ u : ZMod p, u ≠ 0 → u ^ a = 1 := by
        intro u hu
        by_contra hne
        exact hcon ⟨u, hu, hne⟩
      have hroot : ∀ u : ZMod p, u ≠ 0 → u ^ b = 1 := by
        intro u hu
        have h1 := hcon' u hu
        have hdecomp : a = (p - 1) * (a / (p - 1)) + b := (Nat.div_add_mod a (p - 1)).symm
        rw [hdecomp, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hu] at h1
        simpa using h1
      set P : Polynomial (ZMod p) := Polynomial.X ^ b - Polynomial.C 1 with hP
      have hPdeg : P.natDegree = b := Polynomial.natDegree_X_pow_sub_C
      have hPne : P ≠ 0 := by
        intro hzero
        rw [hzero, Polynomial.natDegree_zero] at hPdeg
        omega
      have hsub : Finset.univ.filter (fun t : ZMod p => t ≠ 0) ⊆ P.roots.toFinset := by
        intro t ht
        rw [Finset.mem_filter] at ht
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        show Polynomial.eval t P = 0
        have hev : Polynomial.eval t P = t ^ b - 1 := by simp [hP]
        rw [hev, hroot t ht.2, sub_self]
      have hcardfilter : (Finset.univ.filter (fun t : ZMod p => t ≠ 0)).card = p - 1 := by
        have herase : Finset.univ.filter (fun t : ZMod p => t ≠ 0) = Finset.univ.erase 0 := by
          ext t
          simp [Finset.mem_erase]
        rw [herase, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
      have hle1 : P.roots.toFinset.card ≤ b := by
        calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ = b := hPdeg
      have hle2 := Finset.card_le_card hsub
      rw [hcardfilter] at hle2
      omega
    have hreindex : ∑ t : ZMod p, (u * t) ^ a = ∑ t : ZMod p, t ^ a := by
      refine Finset.sum_bij (fun t _ => u * t) (fun t _ => Finset.mem_univ _)
        (fun t₁ _ t₂ _ h => mul_left_cancel₀ hu0 h)
        (fun t _ => ⟨u⁻¹ * t, Finset.mem_univ _, by rw [mul_inv_cancel_left₀ hu0]⟩)
        (fun t _ => rfl)
    have hmul : u ^ a * (∑ t : ZMod p, t ^ a) = ∑ t : ZMod p, t ^ a := by
      rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (g := fun t : ZMod p => (u * t) ^ a) (fun t _ => (mul_pow u t a).symm)]
      exact hreindex
    have hzero : (u ^ a - 1) * (∑ t : ZMod p, t ^ a) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    rcases mul_eq_zero.mp hzero with h | h
    · exfalso
      exact hua (sub_eq_zero.mp h)
    · exact h

theorem warning {p : ℕ} [Fact p.Prime] {ι κ : Type} [DecidableEq ι] [Fintype ι]
    [Fintype κ]
    (f : κ → MvPolynomial ι (ZMod p)) (d : κ → ℕ)
    (hd : ∀ i, (f i).totalDegree ≤ d i) (hdeg : (∑ i, d i) < Fintype.card ι) :
    ((Finset.univ.filter (fun x : ι → ZMod p => ∀ i, MvPolynomial.eval x (f i) = 0)).card : ZMod p) = 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1pos : 0 < p - 1 := by omega
  have hp1ne : p - 1 ≠ 0 := by omega
  set F : MvPolynomial ι (ZMod p) := ∏ i, (1 - (f i) ^ (p - 1)) with hF
  have hFdeg : F.totalDegree ≤ (∑ i, d i) * (p - 1) := by
    rw [hF]
    calc (∏ i, (1 - (f i) ^ (p - 1))).totalDegree
        ≤ ∑ i, (1 - (f i) ^ (p - 1)).totalDegree :=
          MvPolynomial.totalDegree_finsetProd Finset.univ _
      _ ≤ ∑ i, (p - 1) * d i := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc (1 - (f i) ^ (p - 1)).totalDegree
              ≤ max (1 : MvPolynomial ι (ZMod p)).totalDegree ((f i) ^ (p - 1)).totalDegree :=
                MvPolynomial.totalDegree_sub _ _
            _ = ((f i) ^ (p - 1)).totalDegree := by simp
            _ ≤ (p - 1) * (f i).totalDegree := MvPolynomial.totalDegree_pow _ _
            _ ≤ (p - 1) * d i := Nat.mul_le_mul_left _ (hd i)
      _ = (∑ i, d i) * (p - 1) := by rw [← Finset.mul_sum, mul_comm]
  have heval : ∀ x : ι → ZMod p, MvPolynomial.eval x F
      = ∏ i, (1 - (MvPolynomial.eval x (f i)) ^ (p - 1)) := by
    intro x
    rw [hF, MvPolynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  have hfactor : ∀ t : ZMod p, (1 - t ^ (p - 1)) = if t = 0 then 1 else 0 := by
    intro t
    by_cases ht : t = 0
    · rw [if_pos ht, ht, zero_pow hp1ne, sub_zero]
    · rw [if_neg ht, ZMod.pow_card_sub_one_eq_one ht, sub_self]
  have hind : ∀ x : ι → ZMod p, MvPolynomial.eval x F
      = if (∀ i, MvPolynomial.eval x (f i) = 0) then 1 else 0 := by
    intro x
    rw [heval x]
    by_cases hx : ∀ i, MvPolynomial.eval x (f i) = 0
    · rw [if_pos hx]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [hfactor, if_pos (hx i)]
    · rw [if_neg hx]
      obtain ⟨i, hi⟩ := not_forall.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hfactor, if_neg hi])
  have hcount : ((Finset.univ.filter (fun x : ι → ZMod p => ∀ i, MvPolynomial.eval x (f i) = 0)).card : ZMod p)
      = ∑ x : ι → ZMod p, MvPolynomial.eval x F := by
    have step1 : (∑ x : ι → ZMod p, MvPolynomial.eval x F)
        = ∑ x : ι → ZMod p, (if ∀ i, MvPolynomial.eval x (f i) = 0 then (1 : ZMod p) else 0) :=
      Finset.sum_congr rfl fun x _ => hind x
    have step2 : (∑ x : ι → ZMod p, (if ∀ i, MvPolynomial.eval x (f i) = 0 then (1 : ZMod p) else 0))
        = ((Finset.univ.filter (fun x : ι → ZMod p => ∀ i, MvPolynomial.eval x (f i) = 0)).card : ZMod p) := by
      rw [← Finset.sum_filter]
      simp
    rw [step1, step2]
  have hpt : ∀ x : ι → ZMod p, MvPolynomial.eval x F
      = ∑ a ∈ F.support, (MvPolynomial.coeff a F) * ∏ j, (x j) ^ (a j) := by
    intro x
    conv_lhs => rw [MvPolynomial.as_sum F]
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
    intro j
    simp
  have hfact : ∀ a : ι →₀ ℕ, (∑ x : ι → ZMod p, ∏ j, (x j) ^ (a j))
      = ∏ j, (∑ t : ZMod p, t ^ (a j)) :=
    fun a => (Fintype.prod_sum (fun j t => t ^ (a j))).symm
  have hexpand : (∑ x : ι → ZMod p, MvPolynomial.eval x F)
      = ∑ a ∈ F.support, (MvPolynomial.coeff a F) * ∏ j, (∑ t : ZMod p, t ^ (a j)) := by
    calc (∑ x : ι → ZMod p, MvPolynomial.eval x F)
        = ∑ x : ι → ZMod p, ∑ a ∈ F.support, (MvPolynomial.coeff a F) * ∏ j, (x j) ^ (a j) :=
          Finset.sum_congr rfl fun x _ => hpt x
      _ = ∑ a ∈ F.support, ∑ x : ι → ZMod p, (MvPolynomial.coeff a F) * ∏ j, (x j) ^ (a j) :=
          Finset.sum_comm
      _ = ∑ a ∈ F.support, (MvPolynomial.coeff a F) * ∏ j, (∑ t : ZMod p, t ^ (a j)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum, hfact a]
  have hterm : ∀ a ∈ F.support, (MvPolynomial.coeff a F) * ∏ j, (∑ t : ZMod p, t ^ (a j)) = 0 := by
    intro a ha
    suffices hprod : ∏ j, (∑ t : ZMod p, t ^ (a j)) = 0 by rw [hprod, mul_zero]
    by_contra hne
    have hne' : ∀ j ∈ Finset.univ, (∑ t : ZMod p, t ^ (a j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hne
    have hposdvd : ∀ j, 0 < a j ∧ (p - 1) ∣ a j := by
      intro j
      have hj := hne' j (Finset.mem_univ j)
      by_contra hcon
      apply hj
      apply sum_pow_eq_zero_of_a_eq_zero_or_not_dvd
      by_cases ha0 : a j = 0
      · exact Or.inl ha0
      · refine Or.inr fun hdvd => hcon ⟨Nat.pos_of_ne_zero ha0, hdvd⟩
    have hge : ∀ j, p - 1 ≤ a j := fun j => Nat.le_of_dvd (hposdvd j).1 (hposdvd j).2
    have hsumge : Fintype.card ι * (p - 1) ≤ ∑ j, a j := by
      calc Fintype.card ι * (p - 1) = ∑ _j : ι, (p - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ ∑ j, a j := Finset.sum_le_sum fun j _ => hge j
    have hsumle : (∑ j, a j) ≤ (∑ i, d i) * (p - 1) := by
      have h1 : (∑ j, a j) = a.sum (fun _ e => e) :=
        (Finsupp.sum_fintype a (fun _ e => e) (fun _ => rfl)).symm
      rw [h1]
      exact le_trans (MvPolynomial.le_totalDegree ha) hFdeg
    have hlt : (∑ i, d i) * (p - 1) < Fintype.card ι * (p - 1) :=
      Nat.mul_lt_mul_of_pos_right hdeg hp1pos
    exact (not_le.mpr hlt) (le_trans hsumge hsumle)
  rw [hcount, hexpand]
  exact Finset.sum_eq_zero hterm

theorem exists_ne_zero_eval_eq_zero {p : ℕ} [Fact p.Prime] {ι κ : Type} [DecidableEq ι] [Fintype ι]
    [Fintype κ] (f : κ → MvPolynomial ι (ZMod p)) (d : κ → ℕ)
    (hd : ∀ i, (f i).totalDegree ≤ d i) (hdeg : (∑ i, d i) < Fintype.card ι)
    (h0 : ∀ i, MvPolynomial.eval 0 (f i) = 0) :
    ∃ x : ι → ZMod p, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (f i) = 0 := by
  set Z := Finset.univ.filter (fun x : ι → ZMod p => ∀ i, MvPolynomial.eval x (f i) = 0) with hZ
  have hcount : (Z.card : ZMod p) = 0 := warning f d hd hdeg
  have h0mem : (0 : ι → ZMod p) ∈ Z := by
    rw [hZ, Finset.mem_filter]
    exact ⟨Finset.mem_univ 0, h0⟩
  have hcardpos : 0 < Z.card := Finset.card_pos.mpr ⟨0, h0mem⟩
  by_contra hcon
  have hall0 : ∀ x : ι → ZMod p, (∀ i, MvPolynomial.eval x (f i) = 0) → x = 0 := by
    intro x hx
    by_contra hx0
    exact hcon ⟨x, hx0, hx⟩
  have hsub : Z ⊆ {0} := by
    intro x hx
    rw [hZ, Finset.mem_filter] at hx
    rw [Finset.mem_singleton]
    exact hall0 x hx.2
  have hcardle : Z.card ≤ 1 := by
    calc Z.card ≤ ({0} : Finset (ι → ZMod p)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton 0
  have hcard1 : Z.card = 1 := by omega
  rw [hcard1] at hcount
  rw [Nat.cast_one] at hcount
  exact one_ne_zero hcount


theorem hasDivSubgraph_of_prime {p n m : ℕ} [Fact p.Prime] (hm : n * (p - 1) < m) (G : LMG n m) :
    G.HasDivSubgraph p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1ne : p - 1 ≠ 0 := by omega
  have hne : NeZero p := ⟨show p ≠ 0 by omega⟩
  set fg : Fin n → MvPolynomial (Fin m) (ZMod p) :=
    fun v => ∑ e ∈ Finset.univ.filter (fun e => v ∈ G.ends e), (MvPolynomial.X e) ^ (p - 1) with hfg
  have hd : ∀ v, (fg v).totalDegree ≤ p - 1 := by
    intro v
    show (∑ e ∈ Finset.univ.filter (fun e => v ∈ G.ends e), (MvPolynomial.X e) ^ (p - 1)).totalDegree ≤ p - 1
    refine MvPolynomial.totalDegree_finsetSum_le fun e _ => ?_
    rw [MvPolynomial.totalDegree_X_pow]
  have hdeg : (∑ _v : Fin n, (p - 1)) < Fintype.card (Fin m) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hm
  have h0 : ∀ v, MvPolynomial.eval 0 (fg v) = 0 := by
    intro v
    show MvPolynomial.eval 0 (∑ e ∈ Finset.univ.filter (fun e => v ∈ G.ends e), (MvPolynomial.X e) ^ (p - 1)) = 0
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [zero_pow hp1ne]
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_eval_eq_zero fg (fun _ => p - 1) hd hdeg h0
  set F : Finset (Fin m) := Finset.univ.filter (fun e => x e ≠ 0) with hF
  have hFne : F.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hx0
    funext e
    by_contra he
    have hmem : e ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
    rw [hne] at hmem
    simp at hmem
  have hcast : ∀ v, ((G.deg F v : ℕ) : ZMod p) = MvPolynomial.eval x (fg v) := by
    intro v
    have hev : MvPolynomial.eval x (fg v)
        = ∑ e, (if v ∈ G.ends e then (x e) ^ (p - 1) else 0) := by
      show MvPolynomial.eval x (∑ e ∈ Finset.univ.filter (fun e => v ∈ G.ends e), (MvPolynomial.X e) ^ (p - 1)) = _
      rw [MvPolynomial.eval_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hv : v ∈ G.ends e <;> simp [hv]
    have hdegcast : ((G.deg F v : ℕ) : ZMod p)
        = ∑ e, (if v ∈ G.ends e then (x e) ^ (p - 1) else 0) := by
      have hcard : ((G.deg F v : ℕ) : ZMod p)
          = ∑ e ∈ F.filter (fun e => v ∈ G.ends e), (1 : ZMod p) := by
        simp [LMG.deg]
      rw [hcard, Finset.sum_filter, hF, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hv : v ∈ G.ends e <;> by_cases hxne : x e = 0
      · simp [hv, hxne, hp1ne]
      · have hpow : (x e) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hxne
        simp [hv, hxne, hpow]
      · simp [hv]
      · simp [hv]
    rw [hdegcast, hev]
  refine ⟨F, hFne, fun v => ?_⟩
  have h0v : ((G.deg F v : ℕ) : ZMod p) = 0 := by rw [hcast v]; exact hx v
  exact (ZMod.natCast_eq_zero_iff (G.deg F v) p).mp h0v

theorem three_div_subgraph_of_gt {n m : ℕ} (hm : 2 * n < m) (G : LMG n m) :
    G.HasDivSubgraph 3 := by
  have hfact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine hasDivSubgraph_of_prime (p := 3) ?_ G
  omega

theorem two_div_subgraph_sharp {n m : ℕ} (hn : 1 ≤ n) (hm : n - 1 < m) (G : LMG n m) :
    G.HasDivSubgraph 2 := by
  have hfact2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hne2 : NeZero 2 := ⟨by norm_num⟩
  have hp1ne : (2 - 1 : ℕ) ≠ 0 := by decide
  have hp1eq : (2 - 1 : ℕ) = 1 := rfl
  set v0 : Fin n := ⟨n - 1, by omega⟩ with hv0
  set fg : Fin n → MvPolynomial (Fin m) (ZMod 2) :=
    fun v => ∑ e ∈ Finset.univ.filter (fun e => v ∈ G.ends e), (MvPolynomial.X e) ^ (2 - 1) with hfg
  have hd : ∀ i : {v : Fin n // v ≠ v0}, (fg i.1).totalDegree ≤ 1 := by
    intro i
    show (∑ e ∈ Finset.univ.filter (fun e => i.1 ∈ G.ends e), (MvPolynomial.X e) ^ (2 - 1)).totalDegree ≤ 1
    refine MvPolynomial.totalDegree_finsetSum_le fun e _ => ?_
    have hdeg1 : ((MvPolynomial.X e : MvPolynomial (Fin m) (ZMod 2)) ^ (2 - 1)).totalDegree = 1 := by
      rw [MvPolynomial.totalDegree_X_pow]
    exact le_of_eq hdeg1
  have hcardsub : Fintype.card {v : Fin n // v ≠ v0} = n - 1 := by
    rw [Fintype.card_subtype]
    have herase : Finset.univ.filter (fun v : Fin n => v ≠ v0) = Finset.univ.erase v0 := by
      ext v
      simp [Finset.mem_erase]
    rw [herase, Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
  have hdeg : (∑ _i : {v : Fin n // v ≠ v0}, (1 : ℕ)) < Fintype.card (Fin m) := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcardsub, Fintype.card_fin]
    exact hm
  have h0 : ∀ i : {v : Fin n // v ≠ v0}, MvPolynomial.eval 0 (fg i.1) = 0 := by
    intro i
    show MvPolynomial.eval 0 (∑ e ∈ Finset.univ.filter (fun e => i.1 ∈ G.ends e), (MvPolynomial.X e) ^ (2 - 1)) = 0
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_eval_eq_zero (fun i : {v : Fin n // v ≠ v0} => fg i.1) (fun _ => 1) hd hdeg h0
  set F : Finset (Fin m) := Finset.univ.filter (fun e => x e ≠ 0) with hF
  have hFne : F.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hx0
    funext e
    by_contra he
    have hmem : e ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
    rw [hne] at hmem
    simp at hmem
  have hcast : ∀ v, ((G.deg F v : ℕ) : ZMod 2) = MvPolynomial.eval x (fg v) := by
    intro v
    have hev : MvPolynomial.eval x (fg v)
        = ∑ e, (if v ∈ G.ends e then (x e) ^ (2 - 1) else 0) := by
      show MvPolynomial.eval x (∑ e ∈ Finset.univ.filter (fun e => v ∈ G.ends e), (MvPolynomial.X e) ^ (2 - 1)) = _
      rw [MvPolynomial.eval_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hv : v ∈ G.ends e <;> simp [hv]
    have hdegcast : ((G.deg F v : ℕ) : ZMod 2)
        = ∑ e, (if v ∈ G.ends e then (x e) ^ (2 - 1) else 0) := by
      have hcard : ((G.deg F v : ℕ) : ZMod 2)
          = ∑ e ∈ F.filter (fun e => v ∈ G.ends e), (1 : ZMod 2) := by
        simp [LMG.deg]
      rw [hcard, Finset.sum_filter, hF, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hv : v ∈ G.ends e <;> by_cases hxne : x e = 0
      · simp [hv, hxne]
      · have hpow : (x e) ^ (2 - 1) = 1 := ZMod.pow_card_sub_one_eq_one hxne
        simp [hv, hxne, hpow]
      · simp [hv]
      · simp [hv]
    rw [hdegcast, hev]
  have hothers : ∀ v ≠ v0, ((G.deg F v : ℕ) : ZMod 2) = 0 := by
    intro v hv
    rw [hcast v]
    exact hx ⟨v, hv⟩
  have hsum0 : (∑ v, ((G.deg F v : ℕ) : ZMod 2)) = 0 := by
    have step : ∀ v, MvPolynomial.eval x (fg v) = ∑ e, (if v ∈ G.ends e then x e else 0) := by
      intro v
      show MvPolynomial.eval x (∑ e ∈ Finset.univ.filter (fun e => v ∈ G.ends e), (MvPolynomial.X e) ^ (2 - 1)) = _
      rw [MvPolynomial.eval_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hv : v ∈ G.ends e <;> simp [hv, hp1eq]
    calc (∑ v, ((G.deg F v : ℕ) : ZMod 2)) = ∑ v, MvPolynomial.eval x (fg v) :=
          Finset.sum_congr rfl fun v _ => hcast v
      _ = ∑ v, ∑ e, (if v ∈ G.ends e then x e else 0) :=
          Finset.sum_congr rfl fun v _ => step v
      _ = ∑ e, ∑ v, (if v ∈ G.ends e then x e else 0) := Finset.sum_comm
      _ = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          rw [← Finset.sum_filter]
          have hcard2 : (Finset.univ.filter (fun v => v ∈ G.ends e)).card = 2 := by
            obtain ⟨a, b, hab⟩ : ∃ a b, G.ends e = s(a, b) := Sym2.exists.mp ⟨G.ends e, rfl⟩
            have hne : a ≠ b := by
              intro h
              apply G.loopless e
              rw [hab, h]
              exact Sym2.mk_isDiag_iff.mpr rfl
            have hfilter : Finset.univ.filter (fun v => v ∈ G.ends e) = {a, b} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hab, Sym2.mem_iff,
                Finset.mem_insert, Finset.mem_singleton]
            rw [hfilter, Finset.card_pair hne]
          have h2cast : ((2 : ℕ) : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
          rw [Finset.sum_const, hcard2, nsmul_eq_mul, h2cast, zero_mul]
  have hcastv0 : ((G.deg F v0 : ℕ) : ZMod 2) = 0 := by
    have hsingle : (∑ v, ((G.deg F v : ℕ) : ZMod 2)) = ((G.deg F v0 : ℕ) : ZMod 2) :=
      Finset.sum_eq_single v0 (fun b _ hb => hothers b hb)
        (fun h => absurd (Finset.mem_univ v0) h)
    rw [← hsingle]
    exact hsum0
  refine ⟨F, hFne, fun v => ?_⟩
  by_cases hv : v = v0
  · subst hv
    exact (ZMod.natCast_eq_zero_iff _ 2).mp hcastv0
  · exact (ZMod.natCast_eq_zero_iff _ 2).mp (hothers v hv)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 25600000
set_option linter.unusedSimpArgs false


/-- One block `W = z f³ ∏ eⱼ² (eⱼ+f)³` of `seqS`: the four coordinate
equations mod 6 force the `u`-row pattern to be one of five, and the empty
pattern forces all block counts to vanish. -/
private lemma blockLemma (nz nf a1 a2 a3 b1 b2 b3 r x y : ℕ)
    (hnz : nz ≤ 1) (hnf : nf ≤ 3)
    (ha1 : a1 ≤ 2) (ha2 : a2 ≤ 2) (ha3 : a3 ≤ 2)
    (hb1 : b1 ≤ 3) (hb2 : b2 ≤ 3) (hb3 : b3 ≤ 3)
    (hr : r ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (e0 : (nz + a1 + b1 + 5 * x) % 6 = 0)
    (e1 : (nz + a2 + b2 + x + 5 * y) % 6 = 0)
    (e2 : (nz + a3 + b3 + y) % 6 = 0)
    (e3 : (4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y) % 6 = 0) :
    ((r = 0 ∧ x = 0 ∧ y = 0) ∨ (r = 1 ∧ x = 0 ∧ y = 0) ∨
      (r = 0 ∧ x = 1 ∧ y = 0) ∨ (r = 0 ∧ x = 0 ∧ y = 1) ∨
      (r = 1 ∧ x = 1 ∧ y = 1)) ∧
    (r = 0 ∧ x = 0 ∧ y = 0 → nz = 0 ∧ nf = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧
      b1 = 0 ∧ b2 = 0 ∧ b3 = 0) := by
  have e0' : nz + a1 + b1 + 5 * x = 0 ∨ nz + a1 + b1 + 5 * x = 6 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e0
    clear e0 e1 e2 e3
    have hk1 : k ≤ 1 := by omega
    interval_cases k <;> omega
  have e1' : nz + a2 + b2 + x + 5 * y = 0 ∨ nz + a2 + b2 + x + 5 * y = 6 ∨
      nz + a2 + b2 + x + 5 * y = 12 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e1
    clear e0 e1 e2 e3
    have hk2 : k ≤ 2 := by omega
    interval_cases k <;> omega
  have e2' : nz + a3 + b3 + y = 0 ∨ nz + a3 + b3 + y = 6 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e2
    clear e0 e1 e2 e3
    have hk1 : k ≤ 1 := by omega
    interval_cases k <;> omega
  have e3' : 4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 0 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 6 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 12 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 18 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 24 ∨
      4 * nz + nf + b1 + b2 + b3 + 5 * r + 5 * x + 5 * y = 30 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero e3
    clear e0 e1 e2 e3
    have hk5 : k ≤ 5 := by omega
    interval_cases k <;> omega
  clear e0 e1 e2 e3
  interval_cases r <;> interval_cases x <;> interval_cases y <;>
    rcases e0' with h0 | h0 <;> rcases e1' with h1 | h1 | h1 <;>
    rcases e2' with h2 | h2 <;>
    rcases e3' with h3 | h3 | h3 | h3 | h3 | h3 <;> omega

/-- Global case analysis on the eleven `u`-row indicators and the two
`F`-row counts: the three block patterns together with the three remaining
coordinate equations force every indicator to vanish. -/
private lemma globalLemma (r x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 F1 F2 : ℕ)
    (hr : r ≤ 1) (h66 : x66 ≤ 1) (h67 : x67 ≤ 1) (h68 : x68 ≤ 1) (h69 : x69 ≤ 1)
    (h70 : x70 ≤ 1) (h71 : x71 ≤ 1) (h72 : x72 ≤ 1) (h73 : x73 ≤ 1) (h74 : x74 ≤ 1)
    (h75 : x75 ≤ 1) (hF1 : F1 ≤ 4) (hF2 : F2 ≤ 4)
    (pat1 : (r = 0 ∧ x66 = 0 ∧ x67 = 0) ∨ (r = 1 ∧ x66 = 0 ∧ x67 = 0) ∨
      (r = 0 ∧ x66 = 1 ∧ x67 = 0) ∨ (r = 0 ∧ x66 = 0 ∧ x67 = 1) ∨
      (r = 1 ∧ x66 = 1 ∧ x67 = 1))
    (pat2 : (r = 0 ∧ x70 = 0 ∧ x71 = 0) ∨ (r = 1 ∧ x70 = 0 ∧ x71 = 0) ∨
      (r = 0 ∧ x70 = 1 ∧ x71 = 0) ∨ (r = 0 ∧ x70 = 0 ∧ x71 = 1) ∨
      (r = 1 ∧ x70 = 1 ∧ x71 = 1))
    (pat3 : (r = 0 ∧ x74 = 0 ∧ x75 = 0) ∨ (r = 1 ∧ x74 = 0 ∧ x75 = 0) ∨
      (r = 0 ∧ x74 = 1 ∧ x75 = 0) ∨ (r = 0 ∧ x74 = 0 ∧ x75 = 1) ∨
      (r = 1 ∧ x74 = 1 ∧ x75 = 1))
    (E12 : (F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69) % 6 = 0)
    (E13 : (F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73) % 6 = 0)
    (E14 : (r + x66 + x67 + x68 + x69 + x70 + x71 + x72 + x73 + x74 + x75) % 6 = 0) :
    r = 0 ∧ x66 = 0 ∧ x67 = 0 ∧ x68 = 0 ∧ x69 = 0 ∧ x70 = 0 ∧ x71 = 0 ∧
      x72 = 0 ∧ x73 = 0 ∧ x74 = 0 ∧ x75 = 0 ∧ F1 = 0 ∧ F2 = 0 := by
  have E12' : F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69 = 0 ∨
      F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69 = 6 ∨
      F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69 = 12 ∨
      F1 + 5 * r + 3 * x66 + 3 * x67 + 2 * x68 + 2 * x69 = 18 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero E12
    clear E13 E14 E12
    have hk3 : k ≤ 3 := by omega
    interval_cases k <;> omega
  have E13' : F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73 = 0 ∨
      F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73 = 6 ∨
      F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73 = 12 ∨
      F2 + 5 * r + 3 * x70 + 3 * x71 + 2 * x72 + 2 * x73 = 18 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero E13
    clear E13 E14 E12
    have hk3 : k ≤ 3 := by omega
    interval_cases k <;> omega
  have E14' : r + x66 + x67 + x68 + x69 + x70 + x71 + x72 + x73 + x74 + x75 = 0 ∨
      r + x66 + x67 + x68 + x69 + x70 + x71 + x72 + x73 + x74 + x75 = 6 := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero E14
    clear E13 E14 E12
    have hk1 : k ≤ 1 := by omega
    interval_cases k <;> omega
  clear E12 E13 E14
  by_cases hr0 : r = 0
  · have hA : x66 + x67 ≤ 1 := by clear pat2 pat3; omega
    have hB : x70 + x71 ≤ 1 := by clear pat1 pat3; omega
    have hC : x74 + x75 ≤ 1 := by clear pat1 pat2; omega
    rcases E14' with hsum | hsum
    · clear pat1 pat2 pat3
      omega
    · rcases E12' with e | e | e | e <;> rcases E13' with f | f | f | f <;> omega
  · have hr1 : r = 1 := by omega
    have hA : x66 = x67 := by clear pat2 pat3; omega
    have hB : x70 = x71 := by clear pat1 pat3; omega
    have hC : x74 = x75 := by clear pat1 pat2; omega
    rcases E14' with hsum | hsum
    · clear pat1 pat2 pat3 E12' E13'
      omega
    · rcases E12' with e | e | e | e <;> rcases E13' with f | f | f | f <;> omega

/-- `seqS` is zero-sumfree. The fifteen coordinate equations are expanded
over the indicator variables of a putative zero-sum subset; each of the
three blocks `W₁, W₂, W₃` restricts its `u`-row pattern via `blockLemma`,
and `globalLemma` kills the remaining cases. -/
lemma seqS_zeroSumFree : ZeroSumFree seqS := by
  intro T hTne hsum
  classical
  set y : Fin 76 → ℕ := fun i => if i ∈ T then 1 else 0 with hydef
  have hyb : ∀ i, y i ≤ 1 := by
    intro i
    by_cases hi : i ∈ T <;> simp [y, hi]
  have hycard : T.card = ∑ i, y i := by
    rw [Finset.card_eq_sum_ones]
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [y, hi]
    · intro i _ hi
      simp [y, hi]
  have hTpos : 1 ≤ ∑ i, y i := by
    rw [← hycard]
    exact Finset.card_pos.mpr hTne
  have hb_nf1 : y 1 + y 2 + y 3 ≤ 3 := by
    have h1 := hyb 1; have h2 := hyb 2; have h3 := hyb 3; omega
  have hb_a11 : y 4 + y 5 ≤ 2 := by
    have h1 := hyb 4; have h2 := hyb 5; omega
  have hb_b11 : y 6 + y 7 + y 8 ≤ 3 := by
    have h1 := hyb 6; have h2 := hyb 7; have h3 := hyb 8; omega
  have hb_a12 : y 9 + y 10 ≤ 2 := by
    have h1 := hyb 9; have h2 := hyb 10; omega
  have hb_b12 : y 11 + y 12 + y 13 ≤ 3 := by
    have h1 := hyb 11; have h2 := hyb 12; have h3 := hyb 13; omega
  have hb_a13 : y 14 + y 15 ≤ 2 := by
    have h1 := hyb 14; have h2 := hyb 15; omega
  have hb_b13 : y 16 + y 17 + y 18 ≤ 3 := by
    have h1 := hyb 16; have h2 := hyb 17; have h3 := hyb 18; omega
  have hb_nf2 : y 20 + y 21 + y 22 ≤ 3 := by
    have h1 := hyb 20; have h2 := hyb 21; have h3 := hyb 22; omega
  have hb_a21 : y 23 + y 24 ≤ 2 := by
    have h1 := hyb 23; have h2 := hyb 24; omega
  have hb_b21 : y 25 + y 26 + y 27 ≤ 3 := by
    have h1 := hyb 25; have h2 := hyb 26; have h3 := hyb 27; omega
  have hb_a22 : y 28 + y 29 ≤ 2 := by
    have h1 := hyb 28; have h2 := hyb 29; omega
  have hb_b22 : y 30 + y 31 + y 32 ≤ 3 := by
    have h1 := hyb 30; have h2 := hyb 31; have h3 := hyb 32; omega
  have hb_a23 : y 33 + y 34 ≤ 2 := by
    have h1 := hyb 33; have h2 := hyb 34; omega
  have hb_b23 : y 35 + y 36 + y 37 ≤ 3 := by
    have h1 := hyb 35; have h2 := hyb 36; have h3 := hyb 37; omega
  have hb_nf3 : y 39 + y 40 + y 41 ≤ 3 := by
    have h1 := hyb 39; have h2 := hyb 40; have h3 := hyb 41; omega
  have hb_a31 : y 42 + y 43 ≤ 2 := by
    have h1 := hyb 42; have h2 := hyb 43; omega
  have hb_b31 : y 44 + y 45 + y 46 ≤ 3 := by
    have h1 := hyb 44; have h2 := hyb 45; have h3 := hyb 46; omega
  have hb_a32 : y 47 + y 48 ≤ 2 := by
    have h1 := hyb 47; have h2 := hyb 48; omega
  have hb_b32 : y 49 + y 50 + y 51 ≤ 3 := by
    have h1 := hyb 49; have h2 := hyb 50; have h3 := hyb 51; omega
  have hb_a33 : y 52 + y 53 ≤ 2 := by
    have h1 := hyb 52; have h2 := hyb 53; omega
  have hb_b33 : y 54 + y 55 + y 56 ≤ 3 := by
    have h1 := hyb 54; have h2 := hyb 55; have h3 := hyb 56; omega
  have hb_F1 : y 57 + y 58 + y 59 + y 60 ≤ 4 := by
    have h1 := hyb 57; have h2 := hyb 58; have h3 := hyb 59; have h4 := hyb 60; omega
  have hb_F2 : y 61 + y 62 + y 63 + y 64 ≤ 4 := by
    have h1 := hyb 61; have h2 := hyb 62; have h3 := hyb 63; have h4 := hyb 64; omega
  have hvcast : ∀ a : ZMod 6, ((a.val : ℕ) : ZMod 6) = a := by intro a; simp
  have hnat : ∀ j : Fin 15, (∑ i, y i * (seqS i j).val) % 6 = 0 := by
    intro j
    have hj : (∑ i ∈ T, seqS i j) = 0 := by
      have hcc := congrFun hsum j
      rwa [Finset.sum_apply] at hcc
    have hcast : ((∑ i, y i * (seqS i j).val : ℕ) : ZMod 6) =
        ∑ i ∈ T, seqS i j := by
      rw [Nat.cast_sum]
      have hterm : ∀ i, ((y i * (seqS i j).val : ℕ) : ZMod 6) =
          if i ∈ T then seqS i j else 0 := by
        intro i
        by_cases hi : i ∈ T <;> simp [y, hi, hvcast]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_mem,
        Finset.univ_inter]
    have hdvd : 6 ∣ (∑ i, y i * (seqS i j).val) :=
      (ZMod.natCast_eq_zero_iff _ 6).mp (by rw [hcast]; exact hj)
    obtain ⟨k, hk⟩ := hdvd
    omega
  have v1 : ((1 : ZMod 6).val) = 1 := by decide
  have v2 : ((2 : ZMod 6).val) = 2 := by decide
  have v3 : ((3 : ZMod 6).val) = 3 := by decide
  have v4 : ((4 : ZMod 6).val) = 4 := by decide
  have v5 : ((5 : ZMod 6).val) = 5 := by decide
  have exp0 : (∑ i, y i * (seqS i 0).val) =
      y 0 + y 4 + y 5 + y 6 + y 7 + y 8 + 5 * y 66 := by
    have hzero0 : ∀ i, i ∉ ({0, 4, 5, 6, 7, 8, 66} : Finset (Fin 76)) → (seqS i 0).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 0).val) = ∑ i ∈ ({0, 4, 5, 6, 7, 8, 66} : Finset (Fin 76)), y i * (seqS i 0).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero0 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp1 : (∑ i, y i * (seqS i 1).val) =
      y 0 + y 9 + y 10 + y 11 + y 12 + y 13 + y 66 + 5 * y 67 := by
    have hzero1 : ∀ i, i ∉ ({0, 9, 10, 11, 12, 13, 66, 67} : Finset (Fin 76)) → (seqS i 1).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 1).val) = ∑ i ∈ ({0, 9, 10, 11, 12, 13, 66, 67} : Finset (Fin 76)), y i * (seqS i 1).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero1 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp2 : (∑ i, y i * (seqS i 2).val) =
      y 0 + y 14 + y 15 + y 16 + y 17 + y 18 + y 67 := by
    have hzero2 : ∀ i, i ∉ ({0, 14, 15, 16, 17, 18, 67} : Finset (Fin 76)) → (seqS i 2).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 2).val) = ∑ i ∈ ({0, 14, 15, 16, 17, 18, 67} : Finset (Fin 76)), y i * (seqS i 2).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero2 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp3 : (∑ i, y i * (seqS i 3).val) =
      4 * y 0 + y 1 + y 2 + y 3 + y 6 + y 7 + y 8 + y 11 + y 12 + y 13 +
        y 16 + y 17 + y 18 + 5 * y 65 + 5 * y 66 + 5 * y 67 := by
    have hzero3 : ∀ i, i ∉ ({0, 1, 2, 3, 6, 7, 8, 11, 12, 13, 16, 17, 18, 65, 66, 67} : Finset (Fin 76)) → (seqS i 3).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 3).val) = ∑ i ∈ ({0, 1, 2, 3, 6, 7, 8, 11, 12, 13, 16, 17, 18, 65, 66, 67} : Finset (Fin 76)), y i * (seqS i 3).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero3 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp4 : (∑ i, y i * (seqS i 4).val) =
      y 19 + y 23 + y 24 + y 25 + y 26 + y 27 + 5 * y 70 := by
    have hzero4 : ∀ i, i ∉ ({19, 23, 24, 25, 26, 27, 70} : Finset (Fin 76)) → (seqS i 4).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 4).val) = ∑ i ∈ ({19, 23, 24, 25, 26, 27, 70} : Finset (Fin 76)), y i * (seqS i 4).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero4 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp5 : (∑ i, y i * (seqS i 5).val) =
      y 19 + y 28 + y 29 + y 30 + y 31 + y 32 + y 70 + 5 * y 71 := by
    have hzero5 : ∀ i, i ∉ ({19, 28, 29, 30, 31, 32, 70, 71} : Finset (Fin 76)) → (seqS i 5).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 5).val) = ∑ i ∈ ({19, 28, 29, 30, 31, 32, 70, 71} : Finset (Fin 76)), y i * (seqS i 5).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero5 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp6 : (∑ i, y i * (seqS i 6).val) =
      y 19 + y 33 + y 34 + y 35 + y 36 + y 37 + y 71 := by
    have hzero6 : ∀ i, i ∉ ({19, 33, 34, 35, 36, 37, 71} : Finset (Fin 76)) → (seqS i 6).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 6).val) = ∑ i ∈ ({19, 33, 34, 35, 36, 37, 71} : Finset (Fin 76)), y i * (seqS i 6).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero6 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp7 : (∑ i, y i * (seqS i 7).val) =
      4 * y 19 + y 20 + y 21 + y 22 + y 25 + y 26 + y 27 + y 30 + y 31 + y 32 +
        y 35 + y 36 + y 37 + 5 * y 65 + 5 * y 70 + 5 * y 71 := by
    have hzero7 : ∀ i, i ∉ ({19, 20, 21, 22, 25, 26, 27, 30, 31, 32, 35, 36, 37, 65, 70, 71} : Finset (Fin 76)) → (seqS i 7).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 7).val) = ∑ i ∈ ({19, 20, 21, 22, 25, 26, 27, 30, 31, 32, 35, 36, 37, 65, 70, 71} : Finset (Fin 76)), y i * (seqS i 7).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero7 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp8 : (∑ i, y i * (seqS i 8).val) =
      y 38 + y 42 + y 43 + y 44 + y 45 + y 46 + 5 * y 74 := by
    have hzero8 : ∀ i, i ∉ ({38, 42, 43, 44, 45, 46, 74} : Finset (Fin 76)) → (seqS i 8).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 8).val) = ∑ i ∈ ({38, 42, 43, 44, 45, 46, 74} : Finset (Fin 76)), y i * (seqS i 8).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero8 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp9 : (∑ i, y i * (seqS i 9).val) =
      y 38 + y 47 + y 48 + y 49 + y 50 + y 51 + y 74 + 5 * y 75 := by
    have hzero9 : ∀ i, i ∉ ({38, 47, 48, 49, 50, 51, 74, 75} : Finset (Fin 76)) → (seqS i 9).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 9).val) = ∑ i ∈ ({38, 47, 48, 49, 50, 51, 74, 75} : Finset (Fin 76)), y i * (seqS i 9).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero9 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp10 : (∑ i, y i * (seqS i 10).val) =
      y 38 + y 52 + y 53 + y 54 + y 55 + y 56 + y 75 := by
    have hzero10 : ∀ i, i ∉ ({38, 52, 53, 54, 55, 56, 75} : Finset (Fin 76)) → (seqS i 10).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 10).val) = ∑ i ∈ ({38, 52, 53, 54, 55, 56, 75} : Finset (Fin 76)), y i * (seqS i 10).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero10 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp11 : (∑ i, y i * (seqS i 11).val) =
      4 * y 38 + y 39 + y 40 + y 41 + y 44 + y 45 + y 46 + y 49 + y 50 + y 51 +
        y 54 + y 55 + y 56 + 5 * y 65 + 5 * y 74 + 5 * y 75 := by
    have hzero11 : ∀ i, i ∉ ({38, 39, 40, 41, 44, 45, 46, 49, 50, 51, 54, 55, 56, 65, 74, 75} : Finset (Fin 76)) → (seqS i 11).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 11).val) = ∑ i ∈ ({38, 39, 40, 41, 44, 45, 46, 49, 50, 51, 54, 55, 56, 65, 74, 75} : Finset (Fin 76)), y i * (seqS i 11).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero11 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp12 : (∑ i, y i * (seqS i 12).val) =
      y 57 + y 58 + y 59 + y 60 + 5 * y 65 + 3 * y 66 + 3 * y 67 + 2 * y 68 +
        2 * y 69 := by
    have hzero12 : ∀ i, i ∉ ({57, 58, 59, 60, 65, 66, 67, 68, 69} : Finset (Fin 76)) → (seqS i 12).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 12).val) = ∑ i ∈ ({57, 58, 59, 60, 65, 66, 67, 68, 69} : Finset (Fin 76)), y i * (seqS i 12).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero12 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp13 : (∑ i, y i * (seqS i 13).val) =
      y 61 + y 62 + y 63 + y 64 + 5 * y 65 + 3 * y 70 + 3 * y 71 + 2 * y 72 +
        2 * y 73 := by
    have hzero13 : ∀ i, i ∉ ({61, 62, 63, 64, 65, 70, 71, 72, 73} : Finset (Fin 76)) → (seqS i 13).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 13).val) = ∑ i ∈ ({61, 62, 63, 64, 65, 70, 71, 72, 73} : Finset (Fin 76)), y i * (seqS i 13).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero13 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have exp14 : (∑ i, y i * (seqS i 14).val) =
      y 65 + y 66 + y 67 + y 68 + y 69 + y 70 + y 71 + y 72 + y 73 + y 74 +
        y 75 := by
    have hzero14 : ∀ i, i ∉ ({65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75} : Finset (Fin 76)) → (seqS i 14).val = 0 := by decide
    rw [show (∑ i, y i * (seqS i 14).val) = ∑ i ∈ ({65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75} : Finset (Fin 76)), y i * (seqS i 14).val from
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [hzero14 i hi, mul_zero])).symm]
    simp [seqS, v1, v2, v3, v4, v5]; ring
  have E0 : (y 0 + (y 4 + y 5) + (y 6 + y 7 + y 8) + 5 * y 66) % 6 = 0 := by
    have h := hnat 0; rw [exp0] at h; omega
  have E1 : (y 0 + (y 9 + y 10) + (y 11 + y 12 + y 13) + y 66 + 5 * y 67) % 6 = 0 := by
    have h := hnat 1; rw [exp1] at h; omega
  have E2 : (y 0 + (y 14 + y 15) + (y 16 + y 17 + y 18) + y 67) % 6 = 0 := by
    have h := hnat 2; rw [exp2] at h; omega
  have E3 : (4 * y 0 + (y 1 + y 2 + y 3) + (y 6 + y 7 + y 8) +
      (y 11 + y 12 + y 13) + (y 16 + y 17 + y 18) + 5 * y 65 + 5 * y 66 +
      5 * y 67) % 6 = 0 := by
    have h := hnat 3; rw [exp3] at h; omega
  have E4 : (y 19 + (y 23 + y 24) + (y 25 + y 26 + y 27) + 5 * y 70) % 6 = 0 := by
    have h := hnat 4; rw [exp4] at h; omega
  have E5 : (y 19 + (y 28 + y 29) + (y 30 + y 31 + y 32) + y 70 + 5 * y 71) % 6 = 0 := by
    have h := hnat 5; rw [exp5] at h; omega
  have E6 : (y 19 + (y 33 + y 34) + (y 35 + y 36 + y 37) + y 71) % 6 = 0 := by
    have h := hnat 6; rw [exp6] at h; omega
  have E7 : (4 * y 19 + (y 20 + y 21 + y 22) + (y 25 + y 26 + y 27) +
      (y 30 + y 31 + y 32) + (y 35 + y 36 + y 37) + 5 * y 65 + 5 * y 70 +
      5 * y 71) % 6 = 0 := by
    have h := hnat 7; rw [exp7] at h; omega
  have E8 : (y 38 + (y 42 + y 43) + (y 44 + y 45 + y 46) + 5 * y 74) % 6 = 0 := by
    have h := hnat 8; rw [exp8] at h; omega
  have E9 : (y 38 + (y 47 + y 48) + (y 49 + y 50 + y 51) + y 74 + 5 * y 75) % 6 = 0 := by
    have h := hnat 9; rw [exp9] at h; omega
  have E10 : (y 38 + (y 52 + y 53) + (y 54 + y 55 + y 56) + y 75) % 6 = 0 := by
    have h := hnat 10; rw [exp10] at h; omega
  have E11 : (4 * y 38 + (y 39 + y 40 + y 41) + (y 44 + y 45 + y 46) +
      (y 49 + y 50 + y 51) + (y 54 + y 55 + y 56) + 5 * y 65 + 5 * y 74 +
      5 * y 75) % 6 = 0 := by
    have h := hnat 11; rw [exp11] at h; omega
  have E12 : ((y 57 + y 58 + y 59 + y 60) + 5 * y 65 + 3 * y 66 + 3 * y 67 +
      2 * y 68 + 2 * y 69) % 6 = 0 := by
    have h := hnat 12; rw [exp12] at h; omega
  have E13 : ((y 61 + y 62 + y 63 + y 64) + 5 * y 65 + 3 * y 70 + 3 * y 71 +
      2 * y 72 + 2 * y 73) % 6 = 0 := by
    have h := hnat 13; rw [exp13] at h; omega
  have E14 : (y 65 + y 66 + y 67 + y 68 + y 69 + y 70 + y 71 + y 72 + y 73 +
      y 74 + y 75) % 6 = 0 := by
    have h := hnat 14; rw [exp14] at h; omega
  have blk1 := blockLemma (y 0) (y 1 + y 2 + y 3) (y 4 + y 5) (y 9 + y 10)
    (y 14 + y 15) (y 6 + y 7 + y 8) (y 11 + y 12 + y 13) (y 16 + y 17 + y 18)
    (y 65) (y 66) (y 67) (hyb 0) hb_nf1 hb_a11 hb_a12 hb_a13 hb_b11 hb_b12
    hb_b13 (hyb 65) (hyb 66) (hyb 67) E0 E1 E2 E3
  have blk2 := blockLemma (y 19) (y 20 + y 21 + y 22) (y 23 + y 24) (y 28 + y 29)
    (y 33 + y 34) (y 25 + y 26 + y 27) (y 30 + y 31 + y 32) (y 35 + y 36 + y 37)
    (y 65) (y 70) (y 71) (hyb 19) hb_nf2 hb_a21 hb_a22 hb_a23 hb_b21 hb_b22
    hb_b23 (hyb 65) (hyb 70) (hyb 71) E4 E5 E6 E7
  have blk3 := blockLemma (y 38) (y 39 + y 40 + y 41) (y 42 + y 43) (y 47 + y 48)
    (y 52 + y 53) (y 44 + y 45 + y 46) (y 49 + y 50 + y 51) (y 54 + y 55 + y 56)
    (y 65) (y 74) (y 75) (hyb 38) hb_nf3 hb_a31 hb_a32 hb_a33 hb_b31 hb_b32
    hb_b33 (hyb 65) (hyb 74) (hyb 75) E8 E9 E10 E11
  have glob := globalLemma (y 65) (y 66) (y 67) (y 68) (y 69) (y 70) (y 71)
    (y 72) (y 73) (y 74) (y 75) (y 57 + y 58 + y 59 + y 60)
    (y 61 + y 62 + y 63 + y 64) (hyb 65) (hyb 66) (hyb 67) (hyb 68) (hyb 69)
    (hyb 70) (hyb 71) (hyb 72) (hyb 73) (hyb 74) (hyb 75) hb_F1 hb_F2
    blk1.1 blk2.1 blk3.1 E12 E13 E14
  obtain ⟨c_nz1, c_nf1, c_a11, c_a12, c_a13, c_b11, c_b12, c_b13⟩ :=
    blk1.2 ⟨glob.1, glob.2.1, glob.2.2.1⟩
  obtain ⟨c_nz2, c_nf2, c_a21, c_a22, c_a23, c_b21, c_b22, c_b23⟩ :=
    blk2.2 ⟨glob.1, glob.2.2.2.2.2.1, glob.2.2.2.2.2.2.1⟩
  obtain ⟨c_nz3, c_nf3, c_a31, c_a32, c_a33, c_b31, c_b32, c_b33⟩ :=
    blk3.2 ⟨glob.1, glob.2.2.2.2.2.2.2.2.2.1, glob.2.2.2.2.2.2.2.2.2.2.1⟩
  have hr0 := glob.1
  have hx660 := glob.2.1
  have hx670 := glob.2.2.1
  have hx680 := glob.2.2.2.1
  have hx690 := glob.2.2.2.2.1
  have hx700 := glob.2.2.2.2.2.1
  have hx710 := glob.2.2.2.2.2.2.1
  have hx720 := glob.2.2.2.2.2.2.2.1
  have hx730 := glob.2.2.2.2.2.2.2.2.1
  have hx740 := glob.2.2.2.2.2.2.2.2.2.1
  have hx750 := glob.2.2.2.2.2.2.2.2.2.2.1
  have hF10 := glob.2.2.2.2.2.2.2.2.2.2.2.1
  have hF20 := glob.2.2.2.2.2.2.2.2.2.2.2.2
  have hsumy : (∑ i, y i) = 0 := by
    clear E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 hnat hb_nf1 hb_a11 hb_b11 hb_a12 hb_b12 hb_a13 hb_b13 hb_nf2 hb_a21 hb_b21 hb_a22 hb_b22 hb_a23 hb_b23 hb_nf3 hb_a31 hb_b31 hb_a32 hb_b32 hb_a33 hb_b33 hb_F1 hb_F2 hvcast v1 v2 v3 v4 v5 exp0 exp1 exp2 exp3 exp4 exp5 exp6 exp7 exp8 exp9 exp10 exp11 exp12 exp13 exp14 blk1 blk2 blk3 glob hyb hycard hTne hsum
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨k, hk⟩ := i
    interval_cases k
    · exact c_nz1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf1).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf1).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_nf1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a11).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a11).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b11).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b11).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b11).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a12).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a12).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b12).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b12).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b12).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a13).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a13).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b13).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b13).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b13).2
    · exact c_nz2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf2).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf2).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_nf2).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a21).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a21).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b21).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b21).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b21).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a22).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a22).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b22).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b22).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b22).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a23).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a23).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b23).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b23).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b23).2
    · exact c_nz3
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf3).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_nf3).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_nf3).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a31).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a31).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b31).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b31).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b31).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a32).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a32).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b32).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b32).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b32).2
    · exact (Nat.eq_zero_of_add_eq_zero c_a33).1
    · exact (Nat.eq_zero_of_add_eq_zero c_a33).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b33).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero c_b33).1).2
    · exact (Nat.eq_zero_of_add_eq_zero c_b33).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF10).1).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF10).1).1).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF10).1).2
    · exact (Nat.eq_zero_of_add_eq_zero hF10).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF20).1).1).1
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF20).1).1).2
    · exact (Nat.eq_zero_of_add_eq_zero (Nat.eq_zero_of_add_eq_zero hF20).1).2
    · exact (Nat.eq_zero_of_add_eq_zero hF20).2
    · exact hr0
    · exact hx660
    · exact hx670
    · exact hx680
    · exact hx690
    · exact hx700
    · exact hx710
    · exact hx720
    · exact hx730
    · exact hx740
    · exact hx750
  rw [hsumy] at hTpos
  omega

/-!
Component (i) of Ning2026AFK.thm_3 (port of wave-2 file
`Sol_MissionNing_w2_thm3i.lean` to the proof-finder `ning-thm3` project).

Construction: abstract vertices `(Fin t × Fin 15) ⊕ Unit ⊕ Σ occ, Fin (sOf occ)`
(cardinality `44t+1`), abstract edges `Σ occ, GadEdge occ` (cardinality
`221t`); per occurrence a singleton edge (weight `≤ 2`) or a star gadget
(centre `p₀`, leaves `p₁..`, stub edges assigned by `assignStub` intervals)
whose internal vertices all have degree exactly 6, plus propagation,
incidence (`hres`) and transport along the cardinality equivalences to
`LMG (44t+1) (221t)`.

Everything is sorry-free except `seqS_zeroSumFree_open : ZeroSumFree seqS`
(platform-Proved, no local module; see `unresolved` in the worker report).
-/

/-- Transport of zero-sumfreeness along an injective additive map. -/
private lemma zeroSumFree_comp_addMonoidHom {ι G H : Type*} [AddCommMonoid G]
    [AddCommMonoid H] (φ : G →+ H) (hφ : Function.Injective φ) {s : ι → G}
    (hs : ZeroSumFree s) : ZeroSumFree (fun i => φ (s i)) := by
  intro T hT hsum
  have h1 : φ (∑ i ∈ T, s i) = 0 := by
    rw [map_sum]
    exact hsum
  have h2 : φ (∑ i ∈ T, s i) = φ 0 := by rw [h1, map_zero]
  have h3 : (∑ i ∈ T, s i) = 0 := hφ h2
  exact hs T hT h3

/-- The shift vector `f₁ + f₂ + f₃` in `(ZMod 6)^15` (coordinates 3, 7, 11). -/
private def shiftVec : Fin 15 → ZMod 6 :=
  Pi.single 3 1 + Pi.single 7 1 + Pi.single 11 1

/-- The automorphism of `(ZMod 6)^15` sending `u` (coordinate 14) to
`u + f₁ + f₂ + f₃` and fixing the other unit vectors. -/
private def phiSp : (Fin 15 → ZMod 6) →+ (Fin 15 → ZMod 6) where
  toFun v := v + (v 14) • shiftVec
  map_zero' := by simp
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma shiftVec_fourteen : shiftVec 14 = 0 := by
  simp [shiftVec]

private lemma phiSp_injective : Function.Injective phiSp := by
  intro a b hab
  have h14 : phiSp a 14 = phiSp b 14 := by rw [hab]
  simp only [phiSp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, shiftVec_fourteen, mul_zero, add_zero] at h14
  funext j
  have hj : phiSp a j = phiSp b j := by rw [hab]
  simp only [phiSp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, h14] at hj
  simpa using hj

/-- `S'`: image of `S = seqS` under the above automorphism (paper, Section 4). -/
private def seqSp : Fin 76 → (Fin 15 → ZMod 6) := fun i => phiSp (seqS i)

private lemma zeroSumFree_seqSp (hs : ZeroSumFree seqS) : ZeroSumFree seqSp :=
  zeroSumFree_comp_addMonoidHom phiSp phiSp_injective hs

/-- Gadget-selection lemma (general vertex type): if edges are partitioned
into gadgets whose incidence counts mod 6 are the terms of a zero-sumfree
sequence, and every 6-divisible edge set is a union of whole gadgets, then
no nonempty 6-divisible edge set exists. -/
private lemma noDiv_of_gadgets_gen {V α ι : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq α] [Fintype ι]
    (ends : α → Sym2 V) (s : ι → (V → ZMod 6)) (hs : ZeroSumFree s)
    (E : ι → Finset α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hprop : ∀ (F : Finset α) i,
      (∀ v, 6 ∣ (F.filter fun e => v ∈ ends e).card) →
      E i ⊆ F ∨ Disjoint (E i) F)
    (hres : ∀ i v, (((E i).filter fun e => v ∈ ends e).card : ZMod 6) = s i v) :
    ¬ ∃ F : Finset α, F.Nonempty ∧ F ⊆ Finset.univ.biUnion E ∧
      ∀ v, 6 ∣ (F.filter fun e => v ∈ ends e).card := by
  classical
  rintro ⟨F, hFne, hFsub, hFdiv⟩
  set sel := Finset.univ.filter (fun i => E i ⊆ F) with hsel
  have hFunion : F = sel.biUnion E := by
    ext e
    constructor
    · intro he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp (hFsub he)
      rcases hprop F i hFdiv with hsub | hdis
      · exact Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub⟩, hei⟩
      · exact absurd he (Finset.disjoint_left.mp hdis hei)
    · intro he
      obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
      exact (Finset.mem_filter.mp hi).2 hei
  have hsum0 : ∑ i ∈ sel, s i = 0 := by
    funext v
    have hcast : (((F.filter fun e => v ∈ ends e).card : ℕ) : ZMod 6) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 6).mpr (hFdiv v)
    have hfilter : F.filter (fun e => v ∈ ends e) =
        sel.biUnion (fun i => (E i).filter fun e => v ∈ ends e) := by
      ext e
      constructor
      · intro he
        have heF : e ∈ F := (Finset.mem_filter.mp he).1
        rw [hFunion] at heF
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp heF
        exact Finset.mem_biUnion.mpr ⟨i, hi,
          Finset.mem_filter.mpr ⟨hei, (Finset.mem_filter.mp he).2⟩⟩
      · intro he
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
        exact Finset.mem_filter.mpr ⟨by
          rw [hFunion]
          exact Finset.mem_biUnion.mpr ⟨i, hi, (Finset.mem_filter.mp hei).1⟩,
          (Finset.mem_filter.mp hei).2⟩
    have hcard : (F.filter fun e => v ∈ ends e).card =
        ∑ i ∈ sel, ((E i).filter fun e => v ∈ ends e).card := by
      rw [hfilter, Finset.card_biUnion]
      intro i _ j _ hij
      exact (hdisj i j hij).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
    have hsumv : (∑ i ∈ sel, s i) v = 0 := by
      rw [Finset.sum_apply]
      have h1 : (∑ i ∈ sel, s i v) =
          ((∑ i ∈ sel, ((E i).filter fun e => v ∈ ends e).card : ℕ) : ZMod 6) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl (fun i _ => (hres i v).symm)
      rw [h1, ← hcard]
      exact hcast
    exact hsumv
  by_cases hselne : sel.Nonempty
  · exact hs sel hselne hsum0
  · rw [Finset.not_nonempty_iff_eq_empty] at hselne
    rw [hFunion, hselne] at hFne
    simp at hFne

/-- Propagation step: at a vertex of total degree 6, a 6-divisible edge set
containing one incident edge contains every incident edge. -/
private lemma eq_all_of_mem_of_deg6_gen {V α : Type*} [DecidableEq V] [DecidableEq α] [Fintype α]
    (ends : α → Sym2 V) (x : V)
    (hx : (Finset.univ.filter fun e => x ∈ ends e).card = 6)
    (F : Finset α) (hFdiv : ∀ v, 6 ∣ (F.filter fun e => v ∈ ends e).card)
    (e : α) (heF : e ∈ F) (hex : x ∈ ends e) :
    Finset.univ.filter (fun e => x ∈ ends e) ⊆ F := by
  have hsub : F.filter (fun e => x ∈ ends e) ⊆
      Finset.univ.filter (fun e => x ∈ ends e) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩
  have hle : (F.filter fun e => x ∈ ends e).card ≤ 6 := by
    have h := Finset.card_le_card hsub
    rwa [hx] at h
  have hpos : 1 ≤ (F.filter fun e => x ∈ ends e).card :=
    Finset.one_le_card.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hex⟩⟩
  obtain ⟨k, hk⟩ := hFdiv x
  have hcard : (F.filter fun e => x ∈ ends e).card = 6 := by omega
  have heq : F.filter (fun e => x ∈ ends e) =
      Finset.univ.filter (fun e => x ∈ ends e) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hx, hcard])
  rw [← heq]
  exact Finset.filter_subset _ F

private lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun a => P (Sum.inl a)).card +
      (Finset.univ.filter fun b => P (Sum.inr b)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]

private lemma card_filter_sigma {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (P : (Σ i, β i) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ i, (Finset.univ.filter fun b => P ⟨i, b⟩).card := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm

/-- Weight: sum of least nonnegative representatives. -/
private def wt (v : Fin 15 → ZMod 6) : ℕ := ∑ j, (v j).val

/-- Path vertices for a term of weight `d`: `(d+1)/4`. -/

private def pathVerts (d : ℕ) : ℕ := (d + 1) / 4

private lemma seqSp_weight_le : ∀ i, wt (seqSp i) ≤ 12 := by
  intro i
  fin_cases i <;> simp [wt, seqSp, phiSp, shiftVec, seqS, Fin.sum_univ_succ] <;> decide

/-- Per copy of `S'`, the path gadgets use `29` new vertices in total. -/
private lemma seqSp_pathVerts_sum : ∑ i, pathVerts (wt (seqSp i)) = 29 := by
  have hval : ∀ i, pathVerts (wt (seqSp i)) = ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 1, 1, 3, 3, 1, 1, 2, 2] i := by
    intro i
    fin_cases i <;> simp [wt, seqSp, phiSp, shiftVec, seqS, Fin.sum_univ_succ] <;> decide
  rw [Finset.sum_congr rfl (fun i _ => hval i)]
  decide

private lemma seqSp_wt_mem : ∀ i, wt (seqSp i) ∈ [1, 2, 6, 7, 9, 11, 12] := by
  intro i
  fin_cases i <;> simp [wt, seqSp, phiSp, shiftVec, seqS, Fin.sum_univ_succ] <;> decide

private lemma seqSp_wt1_class :
    ∀ i, wt (seqSp i) = 1 → ∃ j, seqSp i = Pi.single j 1 := by
  intro i hi
  fin_cases i <;> simp [wt, seqSp, phiSp, shiftVec, seqS, Fin.sum_univ_succ] at hi ⊢ <;> first | exact absurd hi (by decide) | decide

private lemma seqSp_wt2_class :
    ∀ i, wt (seqSp i) = 2 →
      ∃ j k, j ≠ k ∧ seqSp i = Pi.single j 1 + Pi.single k 1 := by
  intro i hi
  fin_cases i <;> simp [wt, seqSp, phiSp, shiftVec, seqS, Fin.sum_univ_succ] at hi ⊢ <;> first | exact absurd hi (by decide) | decide

private lemma pathVerts_wt_le_three (i : Fin 76) :
    pathVerts (wt (seqSp i)) ≤ 3 := by
  have h := seqSp_weight_le i
  unfold pathVerts
  omega

private lemma wt_le_four_pathVerts_add_two (i : Fin 76) :
    wt (seqSp i) ≤ 4 * pathVerts (wt (seqSp i)) + 2 := by
  unfold pathVerts
  omega

private lemma seqSp_val_le_one_of_wt_le_two (i : Fin 76)
    (hi : wt (seqSp i) ≤ 2) (j : Fin 15) : (seqSp i j).val ≤ 1 := by
  have h12 : wt (seqSp i) = 1 ∨ wt (seqSp i) = 2 := by
    have h := seqSp_wt_mem i
    interval_cases hw : wt (seqSp i)
    · exfalso
      exact (by decide : ¬ ((0 : ℕ) ∈ [1, 2, 6, 7, 9, 11, 12])) h
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h12 with h1 | h2
  · obtain ⟨j0, hj0⟩ := seqSp_wt1_class i h1
    rw [hj0]
    simp only [Pi.single_apply]
    split_ifs <;> decide
  · obtain ⟨j0, k0, hjk, hj0⟩ := seqSp_wt2_class i h2
    rw [hj0]
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs with h1 h2 h2 <;> simp_all <;> decide

/-! ### Abstract vertex/edge types for component (i) -/

private def sOf (i : Fin 76) : ℕ := pathVerts (wt (seqSp i))

private def wOf (i : Fin 76) : ℕ := 4 * sOf i + 2 - wt (seqSp i)

private abbrev Vt (t : ℕ) : Type :=
  (Fin t × Fin 15) ⊕ Unit ⊕ (Σ occ : Fin t × Fin 76, Fin (sOf occ.2))

private abbrev Stub {t : ℕ} (occ : Fin t × Fin 76) : Type :=
  (Σ j : Fin 15, Fin (seqSp occ.2 j).val) ⊕ Fin (wOf occ.2)

private abbrev GadEdge {t : ℕ} (occ : Fin t × Fin 76) : Type :=
  Fin (sOf occ.2 - 1) ⊕ Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2)

private def terminalVertex {t : ℕ} (b : Fin t) (j : Fin 15) : Vt t :=
  Sum.inl (b, j)

private def wVertex {t : ℕ} : Vt t :=
  Sum.inr (Sum.inl ())

private def internalVertex {t : ℕ} (occ : Fin t × Fin 76)
    (k : Fin (sOf occ.2)) : Vt t :=
  Sum.inr (Sum.inr ⟨occ, k⟩)

private def stubVertex {t : ℕ} (occ : Fin t × Fin 76) : Stub occ → Vt t
  | Sum.inl ⟨j, _⟩ => terminalVertex occ.1 j
  | Sum.inr _ => wVertex

private def sTerm {t : ℕ} (occ : Fin t × Fin 76) : Vt t → ZMod 6
  | Sum.inl (b, j) => if occ.1 = b then seqSp occ.2 j else 0
  | Sum.inr (Sum.inl ()) => (wOf occ.2 : ZMod 6)
  | Sum.inr (Sum.inr _) => 0

private def stubCount {t : ℕ} (occ : Fin t × Fin 76) : Vt t → ℕ
  | Sum.inl (b, j) => if occ.1 = b then (seqSp occ.2 j).val else 0
  | Sum.inr (Sum.inl ()) => wOf occ.2
  | Sum.inr (Sum.inr _) => 0

private lemma sOf_sum : (∑ i, sOf i) = 29 := seqSp_pathVerts_sum

private lemma card_stub {t : ℕ} (occ : Fin t × Fin 76) :
    Fintype.card (Stub occ) = 4 * sOf occ.2 + 2 := by
  have hle : wt (seqSp occ.2) ≤ 4 * sOf occ.2 + 2 :=
    wt_le_four_pathVerts_add_two occ.2
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ j, (seqSp occ.2 j).val) = wt (seqSp occ.2) := rfl
  rw [hsum]
  unfold wOf
  omega

private lemma card_gadEdge {t : ℕ} (occ : Fin t × Fin 76) :
    Fintype.card (GadEdge occ) = 5 * sOf occ.2 + 1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  by_cases h : sOf occ.2 = 0
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; omega

private lemma card_Vt (t : ℕ) : Fintype.card (Vt t) = 44 * t + 1 := by
  have hsig : Fintype.card (Σ occ : Fin t × Fin 76, Fin (sOf occ.2)) = 29 * t := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fintype.sum_prod_type]
    simp only [sOf_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  simp only [Vt, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, hsig]
  ring

private lemma card_sigma_gadEdge (t : ℕ) :
    Fintype.card (Σ occ : Fin t × Fin 76, GadEdge occ) = 221 * t := by
  rw [Fintype.card_sigma]
  simp only [card_gadEdge]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ b : Fin t, (∑ i, (5 * sOf i + 1)) = 221 := by
    intro b
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sOf_sum]
    simp
  calc (∑ b : Fin t, ∑ i, (5 * sOf i + 1)) = ∑ _b : Fin t, 221 :=
        Finset.sum_congr rfl fun b _ => hinner b
    _ = 221 * t := by
        simp [Finset.sum_const, Finset.card_univ, mul_comm]

private noncomputable def equivVt (t : ℕ) : Vt t ≃ Fin (44 * t + 1) :=
  Fintype.equivFinOfCardEq (card_Vt t)

private noncomputable def equivA (t : ℕ) :
    (Σ occ : Fin t × Fin 76, GadEdge occ) ≃ Fin (221 * t) :=
  Fintype.equivFinOfCardEq (card_sigma_gadEdge t)

/-- Interval assignment of stub indices to internal vertices (star topology). -/
private def assignStub (s : ℕ) (hs : 1 ≤ s) : Fin (4 * s + 2) → Fin s := fun n =>
  if h : n.val < 7 - s then ⟨0, by omega⟩
  else ⟨1 + (n.val - (7 - s)) / 5, by
    have h1 : 7 - s ≤ n.val := Nat.le_of_not_lt h
    have h2 := n.isLt
    omega⟩

private lemma assignStub_fiber (s : ℕ) (hs : 1 ≤ s) (h3 : s ≤ 3) (k : Fin s) :
    (Finset.univ.filter fun n : Fin (4 * s + 2) => assignStub s hs n = k).card =
      if k.val = 0 then 7 - s else 5 := by
  have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs_cases with rfl | rfl | rfl <;> fin_cases k <;> rfl

/-! ### Gadget edge ends, membership cases, looplessness -/

private noncomputable def stubEquiv {t : ℕ} (occ : Fin t × Fin 76) :
    Stub occ ≃ Fin (4 * sOf occ.2 + 2) :=
  Fintype.equivFinOfCardEq (card_stub occ)

private noncomputable def stubEquiv0 {t : ℕ} (occ : Fin t × Fin 76)
    (h : sOf occ.2 = 0) : Stub occ ≃ Fin 2 :=
  Fintype.equivFinOfCardEq (by rw [card_stub, h])

private def starEnds {t : ℕ} (occ : Fin t × Fin 76)
    (k : Fin (sOf occ.2 - 1)) : Sym2 (Vt t) :=
  Sym2.mk (internalVertex occ ⟨0, by have := k.isLt; omega⟩)
    (internalVertex occ ⟨k.val + 1, by have := k.isLt; omega⟩)

private noncomputable def stubEnds {t : ℕ} (occ : Fin t × Fin 76)
    (n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2)) : Sym2 (Vt t) :=
  if h : sOf occ.2 = 0 then
    Sym2.mk (stubVertex occ ((stubEquiv0 occ h).symm 0))
      (stubVertex occ ((stubEquiv0 occ h).symm 1))
  else
    Sym2.mk
      (internalVertex occ (assignStub (sOf occ.2) (by omega)
        (Fin.cast (if_neg h) n)))
      (stubVertex occ ((stubEquiv occ).symm (Fin.cast (if_neg h) n)))

private noncomputable def endsGad {t : ℕ} (occ : Fin t × Fin 76) :
    GadEdge occ → Sym2 (Vt t) :=
  Sum.elim (starEnds occ) (stubEnds occ)

private noncomputable def endsA {t : ℕ} :
    (Σ occ : Fin t × Fin 76, GadEdge occ) → Sym2 (Vt t) :=
  fun e => endsGad e.1 e.2

private lemma endsGad_inl {t : ℕ} (occ : Fin t × Fin 76)
    (k : Fin (sOf occ.2 - 1)) :
    endsGad occ (Sum.inl k) = starEnds occ k := rfl

private lemma endsGad_inr {t : ℕ} (occ : Fin t × Fin 76)
    (n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2)) :
    endsGad occ (Sum.inr n) = stubEnds occ n := rfl

private lemma stubVertex_cases {t : ℕ} (occ : Fin t × Fin 76) (x : Stub occ) :
    (∃ j, stubVertex occ x = terminalVertex occ.1 j) ∨
      stubVertex occ x = wVertex := by
  cases x with
  | inl a => exact Or.inl ⟨a.1, rfl⟩
  | inr a => exact Or.inr rfl

private lemma stubEnds_mem_cases {t : ℕ} (occ : Fin t × Fin 76)
    (n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2))
    (v : Vt t) (hv : v ∈ stubEnds occ n) :
    (∃ j, v = terminalVertex occ.1 j) ∨ v = wVertex ∨
      ∃ k, v = internalVertex occ k := by
  unfold stubEnds at hv
  by_cases h : sOf occ.2 = 0
  · rw [dif_pos h, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · rcases stubVertex_cases occ ((stubEquiv0 occ h).symm 0) with ⟨j, hj⟩ | hj
      · exact Or.inl ⟨j, hj⟩
      · exact Or.inr (Or.inl hj)
    · rcases stubVertex_cases occ ((stubEquiv0 occ h).symm 1) with ⟨j, hj⟩ | hj
      · exact Or.inl ⟨j, hj⟩
      · exact Or.inr (Or.inl hj)
  · rw [dif_neg h, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · rcases stubVertex_cases occ _ with ⟨j, hj⟩ | hj
      · exact Or.inl ⟨j, hj⟩
      · exact Or.inr (Or.inl hj)

private lemma endsGad_mem_cases {t : ℕ} (occ : Fin t × Fin 76)
    (e : GadEdge occ) (v : Vt t) (hv : v ∈ endsGad occ e) :
    (∃ j, v = terminalVertex occ.1 j) ∨ v = wVertex ∨
      ∃ k, v = internalVertex occ k := by
  cases e with
  | inl k =>
    rw [endsGad_inl] at hv
    unfold starEnds at hv
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Or.inr (Or.inr ⟨⟨0, by have := k.isLt; omega⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨k.val + 1, by have := k.isLt; omega⟩, rfl⟩)
  | inr n =>
    rw [endsGad_inr] at hv
    exact stubEnds_mem_cases occ n v hv

private lemma stubVertex_ne_internal {t : ℕ} (occ : Fin t × Fin 76)
    (x : Stub occ) (k : Fin (sOf occ.2)) :
    stubVertex occ x ≠ internalVertex occ k := by
  rcases stubVertex_cases occ x with ⟨j, hj⟩ | hj
  · rw [hj]
    simp [terminalVertex, internalVertex]
  · rw [hj]
    simp [wVertex, internalVertex]

private lemma stubVertex_injective_of_sOf_eq_zero {t : ℕ}
    (occ : Fin t × Fin 76) (h : sOf occ.2 = 0) :
    Function.Injective (stubVertex occ) := by
  have hwt2 : wt (seqSp occ.2) ≤ 2 := by
    have hh : pathVerts (wt (seqSp occ.2)) = 0 := h
    unfold pathVerts at hh
    omega
  have hwt1 : 1 ≤ wt (seqSp occ.2) := by
    have hmem := seqSp_wt_mem occ.2
    interval_cases hw : wt (seqSp occ.2)
    · exfalso
      exact (by decide : ¬ ((0 : ℕ) ∈ [1, 2, 6, 7, 9, 11, 12])) hmem
    · omega
    · omega
  have hwOf1 : wOf occ.2 ≤ 1 := by
    unfold wOf
    omega
  intro x y hxy
  cases x with
  | inl a =>
    obtain ⟨j, hjx⟩ := a
    cases y with
    | inl b =>
      obtain ⟨j', hjy⟩ := b
      have hjj : j = j' := by
        have h2 : terminalVertex occ.1 j = terminalVertex occ.1 j' := hxy
        simp only [terminalVertex, Sum.inl.inj_iff, Prod.mk.injEq] at h2
        exact h2.2
      subst hjj
      have hv1 : (seqSp occ.2 j).val ≤ 1 :=
        seqSp_val_le_one_of_wt_le_two occ.2 hwt2 j
      have h1 := hjx.isLt
      have h2 := hjy.isLt
      have h3 : hjx = hjy := Fin.ext (by omega)
      subst h3
      rfl
    | inr b =>
      exfalso
      have h2 : terminalVertex occ.1 j = wVertex := hxy
      simp [terminalVertex, wVertex] at h2
  | inr a =>
    obtain ⟨m, hm⟩ := a
    cases y with
    | inl b =>
      exfalso
      obtain ⟨j, hjy⟩ := b
      have h2 : wVertex = terminalVertex occ.1 j := hxy
      simp [terminalVertex, wVertex] at h2
    | inr b =>
      obtain ⟨m', hm'⟩ := b
      have h3 : (⟨m, hm⟩ : Fin (wOf occ.2)) = ⟨m', hm'⟩ := Fin.ext (by omega)
      rw [h3]

private lemma not_isDiag_mk_of_ne {α : Type*} {a b : α} (hab : a ≠ b) :
    ¬ (Sym2.mk a b).IsDiag := by
  rw [Sym2.mk_isDiag_iff]
  exact hab

private lemma endsGad_not_isDiag {t : ℕ} (occ : Fin t × Fin 76)
    (e : GadEdge occ) : ¬ (endsGad occ e).IsDiag := by
  cases e with
  | inl k =>
    rw [endsGad_inl]
    unfold starEnds
    apply not_isDiag_mk_of_ne
    intro heq
    have hval : (0 : ℕ) = k.val + 1 :=
      congrArg (fun v : Vt t => match v with
        | Sum.inr (Sum.inr ⟨_, q⟩) => q.val
        | _ => 0) heq
    omega
  | inr n =>
    rw [endsGad_inr]
    unfold stubEnds
    by_cases h : sOf occ.2 = 0
    · rw [dif_pos h]
      apply not_isDiag_mk_of_ne
      intro heq
      have hinj := stubVertex_injective_of_sOf_eq_zero occ h heq
      have h01 := (stubEquiv0 occ h).symm.injective hinj
      exact absurd h01 (by decide)
    · rw [dif_neg h]
      apply not_isDiag_mk_of_ne
      exact fun heq => stubVertex_ne_internal occ _ _ heq.symm

/-! ### Stub counting and cast of `stubCount` to `sTerm` -/

private lemma internalVertex_inj {t : ℕ} (occ : Fin t × Fin 76) :
    Function.Injective (internalVertex occ) := by
  intro a b hab
  have hval : a.val = b.val :=
    congrArg (fun v : Vt t => match v with
      | Sum.inr (Sum.inr ⟨_, q⟩) => q.val
      | _ => 0) hab
  exact Fin.ext hval

private lemma card_filter_stubVertex {t : ℕ} (occ : Fin t × Fin 76) (v : Vt t) :
    (Finset.univ.filter fun x : Stub occ => stubVertex occ x = v).card =
      stubCount occ v := by
  rw [card_filter_sum]
  cases v with
  | inl p =>
    obtain ⟨b, j⟩ := p
    have hB : (Finset.univ.filter fun x : Fin (wOf occ.2) =>
        stubVertex occ (Sum.inr x) = Sum.inl (b, j)) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hx
      have hx2 : wVertex = terminalVertex b j := hx
      simp [wVertex, terminalVertex] at hx2
    rw [hB, Finset.card_empty, add_zero]
    have hA : (Finset.univ.filter fun a : (Σ j' : Fin 15, Fin (seqSp occ.2 j').val) =>
        stubVertex occ (Sum.inl a) = Sum.inl (b, j)).card =
        if occ.1 = b then (seqSp occ.2 j).val else 0 := by
      rw [card_filter_sigma]
      by_cases hb : occ.1 = b
      · rw [if_pos hb]
        have hothers : ∀ j' ∈ (Finset.univ : Finset (Fin 15)), j' ≠ j →
            (Finset.univ.filter fun x : Fin (seqSp occ.2 j').val =>
              stubVertex occ (Sum.inl ⟨j', x⟩) = Sum.inl (b, j)).card = 0 := by
          intro j' _ hj'
          have hempty : (Finset.univ.filter fun x : Fin (seqSp occ.2 j').val =>
              stubVertex occ (Sum.inl ⟨j', x⟩) = Sum.inl (b, j)) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            intro hx
            have hx2 : terminalVertex occ.1 j' = terminalVertex b j := hx
            simp only [terminalVertex, Sum.inl.inj_iff, Prod.mk.injEq] at hx2
            exact hj' hx2.2
          rw [hempty, Finset.card_empty]
        have hnotmem : j ∉ (Finset.univ : Finset (Fin 15)) →
            (Finset.univ.filter fun x : Fin (seqSp occ.2 j).val =>
              stubVertex occ (Sum.inl ⟨j, x⟩) = Sum.inl (b, j)).card = 0 := by
          intro hjmem
          exact absurd (Finset.mem_univ j) hjmem
        rw [Finset.sum_eq_single j hothers hnotmem]
        have hfull : (Finset.univ.filter fun x : Fin (seqSp occ.2 j).val =>
            stubVertex occ (Sum.inl ⟨j, x⟩) = Sum.inl (b, j)) = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro x
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
          have hx2 : terminalVertex occ.1 j = terminalVertex b j := by
            simp only [terminalVertex]
            rw [hb]
          exact hx2
        rw [hfull, Finset.card_univ, Fintype.card_fin]
      · rw [if_neg hb]
        apply Finset.sum_eq_zero
        intro j' _
        have hempty : (Finset.univ.filter fun x : Fin (seqSp occ.2 j').val =>
            stubVertex occ (Sum.inl ⟨j', x⟩) = Sum.inl (b, j)) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro hx
          have hx2 : terminalVertex occ.1 j' = terminalVertex b j := hx
          simp only [terminalVertex, Sum.inl.inj_iff, Prod.mk.injEq] at hx2
          exact hb hx2.1
        rw [hempty, Finset.card_empty]
    rw [hA]
    have hsc : stubCount occ (Sum.inl (b, j)) =
        if occ.1 = b then (seqSp occ.2 j).val else 0 := rfl
    rw [hsc]
  | inr q =>
    cases q with
    | inl u =>
      have hA : (Finset.univ.filter fun a : (Σ j' : Fin 15, Fin (seqSp occ.2 j').val) =>
          stubVertex occ (Sum.inl a) = Sum.inr (Sum.inl u)) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hx
        obtain ⟨j', hx'⟩ := a
        have hx2 : terminalVertex occ.1 j' = wVertex := hx
        simp [terminalVertex, wVertex] at hx2
      have hB : (Finset.univ.filter fun x : Fin (wOf occ.2) =>
          stubVertex occ (Sum.inr x) = Sum.inr (Sum.inl u)) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro x
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
        have hx2 : wVertex = (Sum.inr (Sum.inl u) : Vt t) := by
          cases u
          rfl
        exact hx2
      rw [hA, hB, Finset.card_empty, Finset.card_univ, Fintype.card_fin, zero_add]
      cases u
      rfl
    | inr r =>
      obtain ⟨o, k⟩ := r
      have hA : (Finset.univ.filter fun a : (Σ j' : Fin 15, Fin (seqSp occ.2 j').val) =>
          stubVertex occ (Sum.inl a) = Sum.inr (Sum.inr ⟨o, k⟩)) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hx
        obtain ⟨j', hx'⟩ := a
        have hx2 : terminalVertex occ.1 j' = internalVertex o k := hx
        simp [terminalVertex, internalVertex] at hx2
      have hB : (Finset.univ.filter fun x : Fin (wOf occ.2) =>
          stubVertex occ (Sum.inr x) = Sum.inr (Sum.inr ⟨o, k⟩)) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hx
        have hx2 : wVertex = internalVertex o k := hx
        simp [wVertex, internalVertex] at hx2
      rw [hA, hB, Finset.card_empty, Finset.card_empty, add_zero]
      rfl

private lemma cast_stubCount {t : ℕ} (occ : Fin t × Fin 76) (v : Vt t) :
    ((stubCount occ v : ℕ) : ZMod 6) = sTerm occ v := by
  cases v with
  | inl p =>
    obtain ⟨b, j⟩ := p
    by_cases hb : occ.1 = b <;> simp [stubCount, sTerm, hb]
  | inr q =>
    cases q with
    | inl u => cases u; rfl
    | inr r => rfl

/-! ### Stub-edge filter conversions -/

private lemma card_filter_equiv_symm {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun b : β => P (e.symm b)).card =
      (Finset.univ.filter P).card := by
  refine Finset.card_bij' (fun b _ => e.symm b) (fun a _ => e a) ?_ ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
  · intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h2 := (Finset.mem_filter.mp ha).2
    rwa [Equiv.symm_apply_apply]
  · intro b _
    exact Equiv.apply_symm_apply e b
  · intro a _
    exact Equiv.symm_apply_apply e a

private lemma card_filter_stubEnds_of_ne {t : ℕ} (occ : Fin t × Fin 76)
    (h : sOf occ.2 ≠ 0) (v : Vt t) :
    (Finset.univ.filter fun n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =>
      v ∈ endsGad occ (Sum.inr n)).card =
    (Finset.univ.filter fun n : Fin (4 * sOf occ.2 + 2) =>
      v = internalVertex occ (assignStub (sOf occ.2) (by omega) n) ∨
        v = stubVertex occ ((stubEquiv occ).symm n)).card := by
  have hm : (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =
      4 * sOf occ.2 + 2 := if_neg h
  refine Finset.card_bij' (fun n _ => Fin.cast hm n)
    (fun n _ => Fin.cast hm.symm n) ?_ ?_ ?_ ?_
  · intro n hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hn2 := (Finset.mem_filter.mp hn).2
    rw [endsGad_inr] at hn2
    unfold stubEnds at hn2
    rw [dif_neg h, Sym2.mem_iff] at hn2
    exact hn2
  · intro n hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hn2 := (Finset.mem_filter.mp hn).2
    rw [endsGad_inr]
    unfold stubEnds
    rw [dif_neg h, Sym2.mem_iff]
    have hcast : Fin.cast (if_neg h) (Fin.cast hm.symm n) = n := Fin.ext rfl
    rw [hcast]
    exact hn2
  · intro n _
    apply Fin.ext
    simp
  · intro n _
    apply Fin.ext
    simp

private lemma fin_two_eq_zero_or_one : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide

private lemma stub_eq_symm0_or_symm1 {t : ℕ} (occ : Fin t × Fin 76)
    (h : sOf occ.2 = 0) (x : Stub occ) :
    x = (stubEquiv0 occ h).symm 0 ∨ x = (stubEquiv0 occ h).symm 1 := by
  have hx : x = (stubEquiv0 occ h).symm ((stubEquiv0 occ h) x) := by simp
  rcases fin_two_eq_zero_or_one ((stubEquiv0 occ h) x) with h0 | h1
  · left
    rw [h0] at hx
    exact hx
  · right
    rw [h1] at hx
    exact hx

private lemma val_lt_one_of_fin_ite_eq_zero {s : ℕ} (h : s = 0)
    (n : Fin (if s = 0 then 1 else 4 * s + 2)) : n.val < 1 :=
  (Fin.cast (if_pos h) n).isLt

private lemma card_filter_stubEnds_of_eq_zero {t : ℕ} (occ : Fin t × Fin 76)
    (h : sOf occ.2 = 0) (v : Vt t) :
    (Finset.univ.filter fun n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =>
      v ∈ endsGad occ (Sum.inr n)).card =
    stubCount occ v := by
  have hwt2 : wt (seqSp occ.2) ≤ 2 := by
    have hh : pathVerts (wt (seqSp occ.2)) = 0 := h
    unfold pathVerts at hh
    omega
  have hwt1 : 1 ≤ wt (seqSp occ.2) := by
    have hmem := seqSp_wt_mem occ.2
    interval_cases hw : wt (seqSp occ.2)
    · exfalso
      exact (by decide : ¬ ((0 : ℕ) ∈ [1, 2, 6, 7, 9, 11, 12])) hmem
    · omega
    · omega
  have hwOf1 : wOf occ.2 ≤ 1 := by
    unfold wOf
    omega
  have hle1 : stubCount occ v ≤ 1 := by
    cases v with
    | inl p =>
      obtain ⟨b, j⟩ := p
      have hsc : stubCount occ (Sum.inl (b, j)) =
          if occ.1 = b then (seqSp occ.2 j).val else 0 := rfl
      rw [hsc]
      by_cases hb : occ.1 = b
      · rw [if_pos hb]
        exact seqSp_val_le_one_of_wt_le_two occ.2 hwt2 j
      · rw [if_neg hb]
        exact Nat.zero_le 1
    | inr q =>
      cases q with
      | inl u =>
        have hsc : stubCount occ (Sum.inr (Sum.inl u)) = wOf occ.2 := by
          cases u
          rfl
        rw [hsc]
        exact hwOf1
      | inr r =>
        have hsc : stubCount occ (Sum.inr (Sum.inr r)) = 0 := rfl
        rw [hsc]
        exact Nat.zero_le 1
  have hcard1 : Fintype.card (Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2)) = 1 := by
    rw [Fintype.card_fin, if_pos h]
  set n0 : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) :=
    ⟨0, by rw [if_pos h]; norm_num⟩ with hn0
  have hsingle : ∀ n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2), n = n0 := by
    intro n
    apply Fin.ext
    have hlt1 : n.val < 1 := val_lt_one_of_fin_ite_eq_zero h n
    show n.val = 0
    omega
  by_cases hinc : v ∈ endsGad occ (Sum.inr n0)
  · have hfilter : (Finset.univ.filter fun n => v ∈ endsGad occ (Sum.inr n)) =
        Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro n
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hsingle n]
      exact hinc
    rw [hfilter, Finset.card_univ, hcard1]
    have hpos : 1 ≤ stubCount occ v := by
      rw [← card_filter_stubVertex]
      apply Finset.one_le_card.mpr
      rw [endsGad_inr] at hinc
      unfold stubEnds at hinc
      rw [dif_pos h, Sym2.mem_iff] at hinc
      rcases hinc with hinc | hinc
      · exact ⟨(stubEquiv0 occ h).symm 0,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc.symm⟩⟩
      · exact ⟨(stubEquiv0 occ h).symm 1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc.symm⟩⟩
    omega
  · have hfilter : (Finset.univ.filter fun n => v ∈ endsGad occ (Sum.inr n)) = ∅ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hn
      rw [hsingle n] at hn
      exact hinc hn
    rw [hfilter, Finset.card_empty]
    have hzero : stubCount occ v = 0 := by
      rw [← card_filter_stubVertex]
      have hempty : (Finset.univ.filter fun x : Stub occ =>
          stubVertex occ x = v) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        intro hx
        apply hinc
        rw [endsGad_inr]
        unfold stubEnds
        rw [dif_pos h, Sym2.mem_iff]
        rcases stub_eq_symm0_or_symm1 occ h x with rfl | rfl
        · exact Or.inl hx.symm
        · exact Or.inr hx.symm
      rw [hempty, Finset.card_empty]
    rw [hzero]

/-! ### Internal vertices have degree exactly 6 -/

private lemma degree_internal_gadget {t : ℕ} (occ : Fin t × Fin 76)
    (k : Fin (sOf occ.2)) :
    (Finset.univ.filter fun e : GadEdge occ =>
      internalVertex occ k ∈ endsGad occ e).card = 6 := by
  have hs1 : 1 ≤ sOf occ.2 := by
    have := k.isLt
    omega
  have hs0 : sOf occ.2 ≠ 0 := by omega
  have h3 : sOf occ.2 ≤ 3 := pathVerts_wt_le_three occ.2
  have hstar : (Finset.univ.filter fun e : Fin (sOf occ.2 - 1) =>
      internalVertex occ k ∈ endsGad occ (Sum.inl e)).card =
      if k.val = 0 then sOf occ.2 - 1 else 1 := by
    by_cases hk0 : k.val = 0
    · rw [if_pos hk0]
      have hfull : (Finset.univ.filter fun e : Fin (sOf occ.2 - 1) =>
          internalVertex occ k ∈ endsGad occ (Sum.inl e)) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro e
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [endsGad_inl]
        unfold starEnds
        rw [Sym2.mem_iff]
        left
        have hk_eq : k = ⟨0, by have := k.isLt; omega⟩ := Fin.ext hk0
        rw [hk_eq]
      rw [hfull, Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hk0]
      have hfilter : (Finset.univ.filter fun e : Fin (sOf occ.2 - 1) =>
          internalVertex occ k ∈ endsGad occ (Sum.inl e)) =
          {⟨k.val - 1, by have := k.isLt; omega⟩} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · intro he
          rw [endsGad_inl] at he
          unfold starEnds at he
          rw [Sym2.mem_iff] at he
          rcases he with he | he
          · have hk_eq := internalVertex_inj occ he
            have hv : k.val = 0 := congrArg Fin.val hk_eq
            exact absurd hv hk0
          · have hk_eq := internalVertex_inj occ he
            apply Fin.ext
            show e.val = k.val - 1
            have hv : k.val = e.val + 1 := congrArg Fin.val hk_eq
            omega
        · intro he
          subst he
          rw [endsGad_inl]
          unfold starEnds
          rw [Sym2.mem_iff]
          right
          have hk_eq : k = ⟨k.val - 1 + 1, by have := k.isLt; omega⟩ :=
            Fin.ext (show k.val = k.val - 1 + 1 by omega)
          exact congrArg (internalVertex occ) hk_eq
      rw [hfilter, Finset.card_singleton]
  have hstub : (Finset.univ.filter fun n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =>
      internalVertex occ k ∈ endsGad occ (Sum.inr n)).card =
      if k.val = 0 then 7 - sOf occ.2 else 5 := by
    rw [card_filter_stubEnds_of_ne occ hs0 (internalVertex occ k)]
    have hcongr : (Finset.univ.filter fun n : Fin (4 * sOf occ.2 + 2) =>
        internalVertex occ k =
            internalVertex occ (assignStub (sOf occ.2) (by omega) n) ∨
          internalVertex occ k =
            stubVertex occ ((stubEquiv occ).symm n)) =
        (Finset.univ.filter fun n : Fin (4 * sOf occ.2 + 2) =>
          assignStub (sOf occ.2) (by omega) n = k) := by
      apply Finset.filter_congr
      intro n _
      constructor
      · rintro (h | h)
        · exact (internalVertex_inj occ h).symm
        · exfalso
          exact stubVertex_ne_internal occ _ k h.symm
      · intro h
        left
        rw [h]
    rw [hcongr]
    exact assignStub_fiber (sOf occ.2) _ h3 k
  rw [card_filter_sum, hstar, hstub]
  by_cases hk0 : k.val = 0
  · rw [if_pos hk0, if_pos hk0]
    omega
  · rw [if_neg hk0, if_neg hk0]

private lemma degree_internal_total {t : ℕ} (occ : Fin t × Fin 76)
    (k : Fin (sOf occ.2)) :
    (Finset.univ.filter fun e : (Σ o : Fin t × Fin 76, GadEdge o) =>
      internalVertex occ k ∈ endsA e).card = 6 := by
  rw [card_filter_sigma]
  have hterm : ∀ o : Fin t × Fin 76, o ≠ occ →
      (Finset.univ.filter fun e : GadEdge o =>
        internalVertex occ k ∈ endsA ⟨o, e⟩).card = 0 := by
    intro o ho
    have hempty : (Finset.univ.filter fun e : GadEdge o =>
        internalVertex occ k ∈ endsA ⟨o, e⟩) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro he
      have he2 : internalVertex occ k ∈ endsGad o e := he
      rcases endsGad_mem_cases o e _ he2 with ⟨j, hj⟩ | hj | ⟨k', hk'⟩
      · simp [internalVertex, terminalVertex] at hj
      · simp [internalVertex, wVertex] at hj
      · simp only [internalVertex, Sum.inr.inj_iff, Sigma.mk.inj_iff] at hk'
        obtain ⟨hocc, -⟩ := hk'
        exact ho hocc.symm
    rw [hempty, Finset.card_empty]
  have hcenter : (Finset.univ.filter fun e : GadEdge occ =>
      internalVertex occ k ∈ endsA ⟨occ, e⟩).card = 6 := by
    have hEq : (Finset.univ.filter fun e : GadEdge occ =>
        internalVertex occ k ∈ endsA ⟨occ, e⟩) =
        (Finset.univ.filter fun e : GadEdge occ =>
          internalVertex occ k ∈ endsGad occ e) := rfl
    rw [hEq]
    exact degree_internal_gadget occ k
  rw [Finset.sum_eq_single occ (fun o _ ho => hterm o ho)
    (fun hmem => absurd (Finset.mem_univ occ) hmem)]
  exact hcenter

/-! ### Incidence counts inside a gadget (`hres`) -/

private lemma starcard_eq_zero_of_not_internal {t : ℕ} (occ : Fin t × Fin 76)
    (v : Vt t) (hv : ∀ k, v ≠ internalVertex occ k) :
    (Finset.univ.filter fun e : Fin (sOf occ.2 - 1) =>
      v ∈ endsGad occ (Sum.inl e)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  have he2 := (Finset.mem_filter.mp he).2
  rw [endsGad_inl] at he2
  unfold starEnds at he2
  rw [Sym2.mem_iff] at he2
  rcases he2 with he2 | he2
  · exact hv _ he2
  · exact hv _ he2

private lemma stubcard_of_ne {t : ℕ} (occ : Fin t × Fin 76)
    (h : sOf occ.2 ≠ 0) (v : Vt t) (hv : ∀ k, v ≠ internalVertex occ k) :
    (Finset.univ.filter fun n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =>
      v ∈ endsGad occ (Sum.inr n)).card = stubCount occ v := by
  rw [card_filter_stubEnds_of_ne occ h v]
  have hcongr : (Finset.univ.filter fun n : Fin (4 * sOf occ.2 + 2) =>
      v = internalVertex occ (assignStub (sOf occ.2) (by omega) n) ∨
        v = stubVertex occ ((stubEquiv occ).symm n)) =
      (Finset.univ.filter fun n : Fin (4 * sOf occ.2 + 2) =>
        stubVertex occ ((stubEquiv occ).symm n) = v) := by
    apply Finset.filter_congr
    intro n _
    constructor
    · rintro (hh | hh)
      · exact absurd hh (hv _)
      · exact hh.symm
    · intro hh
      exact Or.inr hh.symm
  rw [hcongr, card_filter_equiv_symm (stubEquiv occ) (fun x => stubVertex occ x = v),
    card_filter_stubVertex]

private lemma incidence_gadget {t : ℕ} (occ : Fin t × Fin 76) (v : Vt t) :
    (((Finset.univ.filter fun e : GadEdge occ =>
      v ∈ endsGad occ e).card : ℕ) : ZMod 6) = sTerm occ v := by
  cases v with
  | inl p =>
    obtain ⟨b, j⟩ := p
    have hv : ∀ k, (Sum.inl (b, j) : Vt t) ≠ internalVertex occ k :=
      fun k => by simp [internalVertex]
    have hstub : (Finset.univ.filter fun n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =>
        Sum.inl (b, j) ∈ endsGad occ (Sum.inr n)).card =
        stubCount occ (Sum.inl (b, j)) := by
      by_cases h0 : sOf occ.2 = 0
      · exact card_filter_stubEnds_of_eq_zero occ h0 _
      · exact stubcard_of_ne occ h0 _ hv
    rw [card_filter_sum, starcard_eq_zero_of_not_internal occ _ hv, hstub,
      Nat.cast_add, Nat.cast_zero, zero_add, cast_stubCount]
  | inr q =>
    cases q with
    | inl u =>
      cases u
      have hv : ∀ k, (Sum.inr (Sum.inl ()) : Vt t) ≠ internalVertex occ k :=
        fun k => by simp [internalVertex]
      have hstub : (Finset.univ.filter fun n : Fin (if sOf occ.2 = 0 then 1 else 4 * sOf occ.2 + 2) =>
          Sum.inr (Sum.inl ()) ∈ endsGad occ (Sum.inr n)).card =
          stubCount occ (Sum.inr (Sum.inl ())) := by
        by_cases h0 : sOf occ.2 = 0
        · exact card_filter_stubEnds_of_eq_zero occ h0 _
        · exact stubcard_of_ne occ h0 _ hv
      rw [card_filter_sum, starcard_eq_zero_of_not_internal occ _ hv, hstub,
        Nat.cast_add, Nat.cast_zero, zero_add, cast_stubCount]
    | inr r =>
      obtain ⟨o, k⟩ := r
      by_cases ho : o = occ
      · subst ho
        show (((Finset.univ.filter fun e : GadEdge o =>
          internalVertex o k ∈ endsGad o e).card : ℕ) : ZMod 6) =
          sTerm o (internalVertex o k)
        rw [degree_internal_gadget o k]
        show ((6 : ℕ) : ZMod 6) = 0
        decide
      · have hempty : (Finset.univ.filter fun e : GadEdge occ =>
            Sum.inr (Sum.inr ⟨o, k⟩) ∈ endsGad occ e) = ∅ := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro he
          rcases endsGad_mem_cases occ e _ he with ⟨j, hj⟩ | hj | ⟨k', hk'⟩
          · simp [terminalVertex] at hj
          · simp [wVertex] at hj
          · simp only [internalVertex, Sum.inr.inj_iff, Sigma.mk.inj_iff] at hk'
            obtain ⟨hocc, -⟩ := hk'
            exact ho hocc
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        rfl

/-! ### Gadget edge sets in the abstract edge type, disjointness -/

private noncomputable def gadgetEdges {t : ℕ} (occ : Fin t × Fin 76) :
    Finset (Σ o : Fin t × Fin 76, GadEdge o) :=
  Finset.univ.image (Sigma.mk occ)

private lemma gadgetEdges_disjoint {t : ℕ} {occ occ' : Fin t × Fin 76}
    (h : occ ≠ occ') : Disjoint (gadgetEdges occ) (gadgetEdges occ') := by
  rw [Finset.disjoint_left]
  intro e he he'
  simp only [gadgetEdges, Finset.mem_image, Finset.mem_univ, true_and] at he he'
  obtain ⟨g, rfl⟩ := he
  obtain ⟨g', hg'⟩ := he'
  exact h (Sigma.mk.inj_iff.mp hg').1.symm

private lemma gadgetEdges_propagation {t : ℕ} (occ : Fin t × Fin 76)
    (F : Finset (Σ o : Fin t × Fin 76, GadEdge o))
    (hFdiv : ∀ v, 6 ∣ (F.filter fun e => v ∈ endsA e).card) :
    gadgetEdges occ ⊆ F ∨ Disjoint (gadgetEdges occ) F := by
  by_cases hex : ∃ e ∈ gadgetEdges occ, e ∈ F
  · left
    obtain ⟨e0, he0mem, he0F⟩ := hex
    simp only [gadgetEdges, Finset.mem_image, Finset.mem_univ, true_and] at he0mem
    obtain ⟨g0, rfl⟩ := he0mem
    intro e' he'
    simp only [gadgetEdges, Finset.mem_image, Finset.mem_univ, true_and] at he'
    obtain ⟨g', rfl⟩ := he'
    by_cases h0 : sOf occ.2 = 0
    · cases g0 with
      | inl k =>
        exfalso
        have := k.isLt
        omega
      | inr n0 =>
        cases g' with
        | inl k =>
          exfalso
          have := k.isLt
          omega
        | inr n1 =>
          have hnn : n0 = n1 := by
            apply Fin.ext
            have h1 : n0.val < 1 := val_lt_one_of_fin_ite_eq_zero h0 n0
            have h2 : n1.val < 1 := val_lt_one_of_fin_ite_eq_zero h0 n1
            omega
          subst hnn
          exact he0F
    · have hall : ∀ k : Fin (sOf occ.2),
          (∃ e ∈ F, internalVertex occ k ∈ endsA e) →
          ∀ e', internalVertex occ k ∈ endsA e' → e' ∈ F := by
        intro k hk e' he'
        obtain ⟨e, heF, hexk⟩ := hk
        exact eq_all_of_mem_of_deg6_gen endsA (internalVertex occ k)
          (degree_internal_total occ k) F hFdiv e heF hexk
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩)
      have htouch : ∀ g : GadEdge occ, ∃ k, internalVertex occ k ∈ endsGad occ g := by
        intro g
        cases g with
        | inl kk =>
          exact ⟨⟨0, by have := kk.isLt; omega⟩, by
            rw [endsGad_inl]
            unfold starEnds
            rw [Sym2.mem_iff]
            exact Or.inl rfl⟩
        | inr n =>
          rw [endsGad_inr]
          unfold stubEnds
          rw [dif_neg h0]
          exact ⟨assignStub (sOf occ.2) (by omega) (Fin.cast (if_neg h0) n), by
            rw [Sym2.mem_iff]
            exact Or.inl rfl⟩
      have hstar_mem_center : ∀ t : Fin (sOf occ.2 - 1),
          internalVertex occ ⟨0, by omega⟩ ∈ endsGad occ (Sum.inl t) := by
        intro t
        rw [endsGad_inl]
        unfold starEnds
        rw [Sym2.mem_iff]
        exact Or.inl rfl
      have hstar_mem_leaf : ∀ (k : Fin (sOf occ.2)) (_hk : 1 ≤ k.val)
          (t : Fin (sOf occ.2 - 1)), t.val + 1 = k.val →
          internalVertex occ k ∈ endsGad occ (Sum.inl t) := by
        intro k _hk t ht
        rw [endsGad_inl]
        unfold starEnds
        rw [Sym2.mem_iff]
        exact Or.inr (congrArg (internalVertex occ) (Fin.ext ht.symm))
      obtain ⟨k0, hk0⟩ := htouch g0
      have hallk : ∀ k : Fin (sOf occ.2), ∃ e ∈ F, internalVertex occ k ∈ endsA e := by
        intro k
        by_cases hk0z : k0.val = 0
        · by_cases hkz : k.val = 0
          · have hkk : k = k0 := Fin.ext (show k.val = k0.val by omega)
            subst hkk
            exact ⟨⟨occ, g0⟩, he0F, hk0⟩
          · refine ⟨⟨occ, Sum.inl ⟨k.val - 1, by have := k.isLt; omega⟩⟩, ?_, ?_⟩
            · exact hall k0 ⟨⟨occ, g0⟩, he0F, hk0⟩ _ (by
                show internalVertex occ k0 ∈
                  endsGad occ (Sum.inl ⟨k.val - 1, by have := k.isLt; omega⟩)
                rw [show internalVertex occ k0 =
                    internalVertex occ ⟨0, by omega⟩ from
                    congrArg (internalVertex occ) (Fin.ext hk0z)]
                exact hstar_mem_center _)
            · show internalVertex occ k ∈
                endsGad occ (Sum.inl ⟨k.val - 1, by have := k.isLt; omega⟩)
              exact hstar_mem_leaf k (by omega) _ (show k.val - 1 + 1 = k.val by omega)
        · have hk01 : 1 ≤ k0.val := by omega
          have hstar0F : (⟨occ, Sum.inl ⟨k0.val - 1, by have := k0.isLt; omega⟩⟩ :
              Σ o : Fin t × Fin 76, GadEdge o) ∈ F := by
            exact hall k0 ⟨⟨occ, g0⟩, he0F, hk0⟩ _ (by
              show internalVertex occ k0 ∈
                endsGad occ (Sum.inl ⟨k0.val - 1, by have := k0.isLt; omega⟩)
              exact hstar_mem_leaf k0 hk01 _ (show k0.val - 1 + 1 = k0.val by omega))
          have hwit0 : ∃ e ∈ F, internalVertex occ ⟨0, by omega⟩ ∈ endsA e :=
            ⟨⟨occ, Sum.inl ⟨k0.val - 1, by have := k0.isLt; omega⟩⟩, hstar0F,
              hstar_mem_center _⟩
          by_cases hkz : k.val = 0
          · obtain ⟨e, heF, he⟩ := hwit0
            have hkk : k = ⟨0, by omega⟩ := Fin.ext hkz
            exact ⟨e, heF, by rw [hkk]; exact he⟩
          · refine ⟨⟨occ, Sum.inl ⟨k.val - 1, by have := k.isLt; omega⟩⟩, ?_, ?_⟩
            · exact hall ⟨0, by omega⟩ hwit0 _ (by
                show internalVertex occ ⟨0, by omega⟩ ∈
                  endsGad occ (Sum.inl ⟨k.val - 1, by have := k.isLt; omega⟩)
                exact hstar_mem_center _)
            · show internalVertex occ k ∈
                endsGad occ (Sum.inl ⟨k.val - 1, by have := k.isLt; omega⟩)
              exact hstar_mem_leaf k (by omega) _ (show k.val - 1 + 1 = k.val by omega)
      obtain ⟨k', hk'⟩ := htouch g'
      exact hall k' (hallk k') _ hk'
  · right
    rw [Finset.disjoint_left]
    intro e he heF
    exact hex ⟨e, he, heF⟩

/-! ### `sTerm` is zero-sumfree, abstract assembly -/

private lemma zeroSumFree_sTerm_of_seqS {t : ℕ} (hs : ZeroSumFree seqS) :
    ZeroSumFree (sTerm (t := t)) := by
  intro T hT hsum
  obtain ⟨p, hp⟩ := hT
  classical
  set Tb := T.filter (fun q => q.1 = p.1) with hTb
  have hpTb : p ∈ Tb := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hIbne : (Tb.image Prod.snd).Nonempty :=
    ⟨p.2, Finset.mem_image.mpr ⟨p, hpTb, rfl⟩⟩
  have hsumIb : (∑ i ∈ Tb.image Prod.snd, seqSp i) = 0 := by
    funext j
    have hcoord : (∑ occ ∈ T, sTerm occ) (terminalVertex p.1 j) = 0 := by
      rw [hsum]
      rfl
    rw [Finset.sum_apply] at hcoord
    have hval : ∀ occ : Fin t × Fin 76,
        sTerm occ (terminalVertex p.1 j) =
          if occ.1 = p.1 then seqSp occ.2 j else 0 := fun occ => rfl
    rw [Finset.sum_congr rfl (fun q _ => hval q)] at hcoord
    rw [← Finset.sum_filter] at hcoord
    have hinj : ∀ a ∈ Tb, ∀ b ∈ Tb, Prod.snd a = Prod.snd b → a = b := by
      intro a ha b hb hab
      simp only [hTb, Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab
    rw [← hTb] at hcoord
    have hchan : (∑ i ∈ Tb.image Prod.snd, seqSp i j) =
        ∑ q ∈ Tb, seqSp q.2 j := Finset.sum_image hinj
    rw [Finset.sum_apply, hchan]
    exact hcoord
  exact (zeroSumFree_seqSp hs) _ hIbne hsumIb

private lemma card_filter_gadgetEdges {t : ℕ} (occ : Fin t × Fin 76) (v : Vt t) :
    ((gadgetEdges occ).filter fun e => v ∈ endsA e).card =
      (Finset.univ.filter fun g : GadEdge occ => v ∈ endsGad occ g).card := by
  have hinj : Function.Injective
      (Sigma.mk occ : GadEdge occ → Σ o : Fin t × Fin 76, GadEdge o) := by
    intro a b hab
    obtain ⟨-, hab2⟩ := Sigma.mk.inj_iff.mp hab
    exact eq_of_heq hab2
  have hEq : (gadgetEdges occ).filter (fun e => v ∈ endsA e) =
      (Finset.univ.filter fun g : GadEdge occ => v ∈ endsGad occ g).image
        (Sigma.mk occ) := by
    ext e
    constructor
    · intro he
      obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp he1
      exact Finset.mem_image.mpr ⟨g,
        Finset.mem_filter.mpr ⟨Finset.mem_univ g, he2⟩, rfl⟩
    · intro he
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩
      · exact (Finset.mem_filter.mp hg).2
  rw [hEq, Finset.card_image_of_injective _ hinj]

private lemma not_exists_div_abstract {t : ℕ} (hs : ZeroSumFree seqS) :
    ¬ ∃ F : Finset (Σ o : Fin t × Fin 76, GadEdge o), F.Nonempty ∧
      ∀ v : Vt t, 6 ∣ (F.filter fun e => v ∈ endsA e).card := by
  intro hF
  obtain ⟨F, hFne, hFdiv⟩ := hF
  have hsub : F ⊆ Finset.univ.biUnion (gadgetEdges (t := t)) := by
    intro e _
    obtain ⟨occ, g⟩ := e
    exact Finset.mem_biUnion.mpr ⟨occ, Finset.mem_univ occ,
      Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩
  exact noDiv_of_gadgets_gen endsA sTerm (zeroSumFree_sTerm_of_seqS hs) gadgetEdges
    (fun i j hij => gadgetEdges_disjoint hij)
    (fun F' i hFdiv' => gadgetEdges_propagation i F' hFdiv')
    (fun i v => by rw [card_filter_gadgetEdges]; exact incidence_gadget i v)
    ⟨F, hFne, hsub, hFdiv⟩

/-! ### Transport to `Fin (44t+1)` / `Fin (221t)` -/

private lemma exists_LMG_i_of_seqS_zeroSumFree {t : ℕ} (hs : ZeroSumFree seqS) :
    ∃ G : LMG (44 * t + 1) (221 * t), ¬ G.HasDivSubgraph 6 := by
  classical
  refine ⟨⟨fun e => Sym2.map (equivVt t) (endsA ((equivA t).symm e)), ?_⟩, ?_⟩
  · intro e hd
    obtain ⟨occ, g, hx⟩ : ∃ occ g, (equivA t).symm e = ⟨occ, g⟩ := ⟨_, _, rfl⟩
    rw [hx] at hd
    have hnot : ¬ (endsA ⟨occ, g⟩).IsDiag := endsGad_not_isDiag occ g
    have hmap : (Sym2.map (equivVt t) (endsA ⟨occ, g⟩)).IsDiag ↔
        (endsA ⟨occ, g⟩).IsDiag := by
      induction (endsA ⟨occ, g⟩) using Sym2.inductionOn with
      | _ a b =>
        show (Sym2.mk ((equivVt t) a) ((equivVt t) b)).IsDiag ↔
          (Sym2.mk a b).IsDiag
        rw [Sym2.mk_isDiag_iff, Sym2.mk_isDiag_iff]
        exact (equivVt t).apply_eq_iff_eq
    exact hnot (hmap.mp hd)
  · intro hdiv
    obtain ⟨F, hFne, hFdiv⟩ := hdiv
    apply not_exists_div_abstract hs
    refine ⟨F.image (equivA t).symm, Finset.image_nonempty.mpr hFne, ?_⟩
    intro v
    have hcard : (F.filter fun e : Fin (221 * t) =>
        (equivVt t) v ∈ Sym2.map (equivVt t) (endsA ((equivA t).symm e))).card =
        ((F.image (equivA t).symm).filter fun e : (Σ o : Fin t × Fin 76, GadEdge o) =>
          v ∈ endsA e).card := by
      refine Finset.card_bij' (fun e _ => (equivA t).symm e)
        (fun e _ => (equivA t) e) ?_ ?_ ?_ ?_
      · intro e he
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨e, (Finset.mem_filter.mp he).1, rfl⟩, ?_⟩
        have he2 := (Finset.mem_filter.mp he).2
        obtain ⟨x, hx, hxv⟩ := Sym2.mem_map.mp he2
        have hxv2 : x = v := (equivVt t).injective hxv
        subst hxv2
        exact hx
      · intro e he
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · obtain ⟨f, hfF, hfe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
          rw [← hfe]
          simpa using hfF
        · refine Sym2.mem_map.mpr ⟨v, ?_, rfl⟩
          rw [Equiv.symm_apply_apply]
          exact (Finset.mem_filter.mp he).2
      · intro e _
        simp
      · intro e _
        simp
    have hd6 := hFdiv ((equivVt t) v)
    unfold LMG.deg at hd6
    rw [← hcard]
    exact hd6

/-- `ZeroSumFree seqS` (platform-Proved `seqS_zeroSumFree` e9216c54; no local
module in this workspace and `Challenge.lean` does not define `seqS`).
This is the single remaining `sorry` of this module. -/
private lemma seqS_zeroSumFree_open : ZeroSumFree seqS := seqS_zeroSumFree

/-- Component (i) of Theorem 3: for every `t ≥ 1` there is a loopless
multigraph on `44t+1` vertices with `221t` edges and no nontrivial
6-divisible subgraph. -/
theorem comp_i_lmg (t : ℕ) (ht : 1 ≤ t) :
    ∃ G : LMG (44 * t + 1) (221 * t), ¬ G.HasDivSubgraph 6 :=
  exists_LMG_i_of_seqS_zeroSumFree seqS_zeroSumFree_open

private lemma castAdd_inj {N : ℕ} : Function.Injective (Fin.castAdd 1 : Fin N → Fin (N + 1)) :=
  fun a b h => Fin.ext (by simpa using congrArg Fin.val h)

private def extendOne {N M : ℕ} (G₀ : LMG N M) (hN : 5 ≤ N) : LMG (N + 1) (M + 5) where
  ends e := if h : e.val < M then
      Sym2.map (Fin.castAdd 1) (G₀.ends ⟨e.val, h⟩)
    else
      s(Fin.castAdd 1 ⟨e.val - M, by have he := e.isLt; omega⟩, ⟨N, by omega⟩)
  loopless e := by
    by_cases h : e.val < M
    · rw [dif_pos h]
      intro hd
      exact G₀.loopless ⟨e.val, h⟩
        ((Sym2.isDiag_map castAdd_inj).mp hd)
    · rw [dif_neg h, Sym2.mk_isDiag_iff]
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castAdd] at hv
      omega

private lemma extendOne_ends_of_lt {N M : ℕ} (G₀ : LMG N M) (hN : 5 ≤ N)
    {e : Fin (M + 5)} (h : e.val < M) :
    (extendOne G₀ hN).ends e = Sym2.map (Fin.castAdd 1) (G₀.ends ⟨e.val, h⟩) := by
  show (if h' : e.val < M then _ else _) = _
  rw [dif_pos h]

private lemma extendOne_ends_of_ge {N M : ℕ} (G₀ : LMG N M) (hN : 5 ≤ N)
    {e : Fin (M + 5)} (h : ¬e.val < M) :
    (extendOne G₀ hN).ends e =
      s(Fin.castAdd 1 ⟨e.val - M, by have he := e.isLt; omega⟩, ⟨N, by omega⟩) := by
  show (if h' : e.val < M then _ else _) = _
  rw [dif_neg h]

private lemma mem_extendOne_old {N M : ℕ} (G₀ : LMG N M) (hN : 5 ≤ N)
    {e : Fin (M + 5)} (h : e.val < M) (v : Fin N) :
    Fin.castAdd 1 v ∈ (extendOne G₀ hN).ends e ↔ v ∈ G₀.ends ⟨e.val, h⟩ := by
  rw [extendOne_ends_of_lt G₀ hN h, Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, hfa⟩
    have : a = v := castAdd_inj hfa
    rwa [this] at ha
  · intro hv
    exact ⟨v, hv, rfl⟩

private lemma mem_extendOne_new {N M : ℕ} (G₀ : LMG N M) (hN : 5 ≤ N)
    (e : Fin (M + 5)) :
    (⟨N, by omega⟩ : Fin (N + 1)) ∈ (extendOne G₀ hN).ends e ↔ M ≤ e.val := by
  by_cases h : e.val < M
  · rw [extendOne_ends_of_lt G₀ hN h, Sym2.mem_map]
    constructor
    · rintro ⟨a, -, hfa⟩
      have hv := congrArg Fin.val hfa
      simp only [Fin.val_castAdd] at hv
      omega
    · intro hle; omega
  · rw [extendOne_ends_of_ge G₀ hN h, Sym2.mem_iff]
    constructor
    · rintro (h1 | h1)
      · have hv := congrArg Fin.val h1
        simp only [Fin.val_castAdd] at hv
        have he := e.isLt
        omega
      · omega
    · intro _
      exact Or.inr rfl

private lemma deg_extendOne_new_le {N M : ℕ} (G₀ : LMG N M) (hN : 5 ≤ N)
    (F : Finset (Fin (M + 5))) :
    (extendOne G₀ hN).deg F ⟨N, by omega⟩ ≤ 5 := by
  unfold LMG.deg
  set E5 : Finset (Fin (M + 5)) :=
    Finset.univ.image (fun s : Fin 5 => (⟨M + s.val, by have hs := s.isLt; omega⟩ : Fin (M + 5))) with hE5
  have hsub : F.filter (fun e => (⟨N, by omega⟩ : Fin (N + 1)) ∈ (extendOne G₀ hN).ends e) ⊆ E5 := by
    intro e he
    rw [Finset.mem_filter] at he
    have hge : M ≤ e.val := (mem_extendOne_new G₀ hN e).mp he.2
    have he5 : e.val - M < 5 := by have := e.isLt; omega
    refine Finset.mem_image.mpr ⟨⟨e.val - M, he5⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only
    omega
  calc (F.filter (fun e => (⟨N, by omega⟩ : Fin (N + 1)) ∈ (extendOne G₀ hN).ends e)).card
      ≤ E5.card := Finset.card_le_card hsub
    _ ≤ 5 := by
        rw [hE5]
        exact (Finset.card_image_le).trans_eq (by simp)

private lemma nodiv_extendOne {N M : ℕ} (G₀ : LMG N M) (hN : 5 ≤ N)
    (h₀ : ¬ G₀.HasDivSubgraph 6) : ¬ (extendOne G₀ hN).HasDivSubgraph 6 := by
  rintro ⟨F, hFne, hFdiv⟩
  have hold : ∀ e ∈ F, e.val < M := by
    intro e he
    by_contra hge
    push_neg at hge
    set w : Fin (N + 1) := ⟨N, by omega⟩ with hw
    have hmem : e ∈ F.filter (fun e' => w ∈ (extendOne G₀ hN).ends e') := by
      rw [Finset.mem_filter]
      exact ⟨he, (mem_extendOne_new G₀ hN e).mpr hge⟩
    have hdeg5 : (F.filter (fun e' => w ∈ (extendOne G₀ hN).ends e')).card ≤ 5 :=
      deg_extendOne_new_le G₀ hN F
    have hpos : 0 < (F.filter (fun e' => w ∈ (extendOne G₀ hN).ends e')).card :=
      Finset.card_pos.mpr ⟨e, hmem⟩
    obtain ⟨k, hk⟩ := hFdiv w
    have hk2 : (F.filter (fun e' => w ∈ (extendOne G₀ hN).ends e')).card = 6 * k := hk
    omega
  set F₀ : Finset (Fin M) := Finset.univ.filter (fun j => Fin.castAdd 5 j ∈ F) with hF₀
  have hF₀ne : F₀.Nonempty := by
    obtain ⟨e, he⟩ := hFne
    refine ⟨⟨e.val, hold e he⟩, ?_⟩
    rw [hF₀, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa using he⟩
  have hdeg : ∀ v : Fin N, G₀.deg F₀ v = (extendOne G₀ hN).deg F (Fin.castAdd 1 v) := by
    intro v
    unfold LMG.deg
    apply Finset.card_bij (fun j _ => Fin.castAdd 5 j)
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      obtain ⟨hjF, hjv⟩ := hj
      rw [hF₀, Finset.mem_filter] at hjF
      refine ⟨hjF.2, ?_⟩
      have hlt : (Fin.castAdd 5 j).val < M := j.isLt
      have hiff := mem_extendOne_old G₀ hN hlt v
      rw [show (⟨(Fin.castAdd 5 j).val, hlt⟩ : Fin M) = j from rfl] at hiff
      exact hiff.mpr hjv
    · intro a _ b _ hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨heF, hev⟩ := he
      have hlt : e.val < M := hold e heF
      refine ⟨⟨e.val, hlt⟩, ?_, Fin.ext rfl⟩
      rw [Finset.mem_filter]
      constructor
      · rw [hF₀, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa using heF⟩
      · exact (mem_extendOne_old G₀ hN hlt v).mp hev
  exact h₀ ⟨F₀, hF₀ne, fun v => by rw [hdeg v]; exact hFdiv (Fin.castAdd 1 v)⟩

private lemma nodiv_extend_r (r : ℕ) {N M : ℕ} (G₀ : LMG N M) (hN : 5 ≤ N)
    (h₀ : ¬ G₀.HasDivSubgraph 6) :
    ∃ G : LMG (N + r) (M + 5 * r), ¬ G.HasDivSubgraph 6 := by
  induction r with
  | zero => exact ⟨G₀, h₀⟩
  | succ r ih =>
    obtain ⟨G₁, hG₁⟩ := ih
    have hN' : 5 ≤ N + r := by omega
    rw [show N + (r + 1) = (N + r) + 1 from by ring,
      show M + 5 * (r + 1) = (M + 5 * r) + 5 from by ring]
    exact ⟨extendOne G₁ hN', nodiv_extendOne G₁ hN' hG₁⟩

lemma first_component_of_thm3i
    (h3i : ∀ t, 1 ≤ t → ∃ G : LMG (44 * t + 1) (221 * t), ¬ G.HasDivSubgraph 6) :
    ∀ n, 45 ≤ n → ∃ G : LMG n (5 * n + (n - 1) / 44 - 5), ¬ G.HasDivSubgraph 6 := by
  intro n hn
  obtain ⟨t, r, hn_eq, hr44, ht1⟩ :
      ∃ t r : ℕ, n = 44 * t + 1 + r ∧ r < 44 ∧ 1 ≤ t :=
    ⟨(n - 1) / 44, n - 44 * ((n - 1) / 44) - 1, by omega, by omega, by omega⟩
  subst hn_eq
  obtain ⟨G₀, hG₀⟩ := h3i t ht1
  obtain ⟨G₁, hG₁⟩ := nodiv_extend_r r G₀ (by omega) hG₀
  have hm : 5 * (44 * t + 1 + r) + (44 * t + 1 + r - 1) / 44 - 5 = 221 * t + 5 * r := by
    omega
  rw [hm]
  exact ⟨G₁, hG₁⟩

/-- Component 1 unconditional: supply `h3i` by `comp_i_lmg` from Thm3i. -/
theorem first_component : ∀ n, 45 ≤ n → ∃ G : LMG n (5 * n + (n - 1) / 44 - 5), ¬ G.HasDivSubgraph 6 :=
  first_component_of_thm3i (fun t ht => comp_i_lmg t ht)

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Building block (sorry-free): if `n < m` there is a nonempty 2-divisible
subgraph, via the incidence matrix over `ZMod 2`. Optimal threshold is
`n ≤ m` (delete one row using `∑ v, deg = 2|F|`); not sharpened here. -/
theorem two_div_subgraph_of_lt : ∀ n m : ℕ, n < m → ∀ G : LMG n m, G.HasDivSubgraph 2 := by
  intro n m hnm G
  let A : Matrix (Fin n) (Fin m) (ZMod 2) := fun v e => if v ∈ G.ends e then 1 else 0
  let f : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := Matrix.toLin' A
  have hAx : ∀ (x : Fin m → ZMod 2) (v : Fin n),
      f x v = ∑ e, A v e * x e := by
    intro x v
    rw [Matrix.toLin'_apply, Matrix.mulVec_apply]
    rfl
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  obtain ⟨x, hxker, hxne⟩ : ∃ x : Fin m → ZMod 2, f x = 0 ∧ x ≠ 0 := by
    by_contra hcon
    apply hnotinj
    intro a b hab
    have hker : ∀ y : Fin m → ZMod 2, f y = 0 → y = 0 := by
      intro y hy
      by_contra hyne
      exact hcon ⟨y, hy, hyne⟩
    have h1 : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h2 : a - b = 0 := hker (a - b) h1
    exact sub_eq_zero.mp h2
  set F : Finset (Fin m) := Finset.univ.filter (fun e => x e ≠ 0) with hF
  have hFne : F.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hxne
    funext e
    by_contra he
    have hmem : e ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
    rw [hne] at hmem
    simp at hmem
  refine ⟨F, hFne, fun v => ?_⟩
  have hsum0 : ∑ e, A v e * x e = 0 := by
    have hv := congrFun hxker v
    rw [hAx x v] at hv
    simpa using hv
  have hcast : ((G.deg F v : ℕ) : ZMod 2) = ∑ e, A v e * x e := by
    have hcard : ((G.deg F v : ℕ) : ZMod 2)
        = ∑ e ∈ F.filter (fun e => v ∈ G.ends e), (1 : ZMod 2) := by
      simp [LMG.deg]
    rw [hcard, Finset.sum_filter, hF, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hv : v ∈ G.ends e <;> by_cases hx : x e = 0
    · simp [A, hv, hx]
    · have hx1 : x e = 1 := by
        rcases zmod2_eq_zero_or_one (x e) with h | h
        · exact absurd h hx
        · exact h
      simp [A, hv, hx1]
    · simp [A, hv, hx]
    · simp [A, hv, hx]
  have h0 : ((G.deg F v : ℕ) : ZMod 2) = 0 := by rw [hcast, hsum0]
  exact (ZMod.natCast_eq_zero_iff (G.deg F v) 2).mp h0

/-- Conditional reduction for step (A) (sorry-free): IF there is a nonzero
0/1 vector in the kernel of the incidence matrix over `ZMod 8`, THEN there
is a nonempty 8-divisible subgraph. Existence of such a vector when
`7*n-4 < m` is the missing Alon-Friedland-Kalai input; it does not follow
from kernel dimension over `ZMod 8`. -/
theorem eight_div_of_zeroOne_kernel {n m : ℕ} (G : LMG n m)
    (h : ∃ x : Fin m → ZMod 8, x ≠ 0 ∧ (∀ e, x e = 0 ∨ x e = 1) ∧
      ∀ v, ∑ e, (if v ∈ G.ends e then (1 : ZMod 8) else 0) * x e = 0) :
    G.HasDivSubgraph 8 := by
  obtain ⟨x, hxne, hx01, hxker⟩ := h
  set F : Finset (Fin m) := Finset.univ.filter (fun e => x e ≠ 0) with hF
  have hFne : F.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hxne
    funext e
    by_contra he
    have hmem : e ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
    rw [hne] at hmem
    simp at hmem
  refine ⟨F, hFne, fun v => ?_⟩
  have hcast : ((G.deg F v : ℕ) : ZMod 8)
      = ∑ e, (if v ∈ G.ends e then (1 : ZMod 8) else 0) * x e := by
    have hcard : ((G.deg F v : ℕ) : ZMod 8)
        = ∑ e ∈ F.filter (fun e => v ∈ G.ends e), (1 : ZMod 8) := by
      simp [LMG.deg]
    rw [hcard, Finset.sum_filter, hF, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hv : v ∈ G.ends e <;> by_cases hx : x e = 0
    · simp [hv, hx]
    · have hx1 : x e = 1 := (hx01 e).resolve_left hx
      rw [if_pos hx, if_pos hv, hx1, mul_one]
    · simp [hv, hx]
    · simp [hv, hx]
  have h0 : ((G.deg F v : ℕ) : ZMod 8) = 0 := by rw [hcast, hxker v]
  exact (ZMod.natCast_eq_zero_iff (G.deg F v) 8).mp h0

/-- Step (A) modulo its exact missing input, sorry-free. -/
theorem eight_div_subgraph_of_kernel_existence :
    ∀ n m : ℕ, 3 ≤ n → 7 * n - 4 < m →
      (∀ G : LMG n m, ∃ x : Fin m → ZMod 8, x ≠ 0 ∧ (∀ e, x e = 0 ∨ x e = 1) ∧
        ∀ v, ∑ e, (if v ∈ G.ends e then (1 : ZMod 8) else 0) * x e = 0) →
      ∀ G : LMG n m, G.HasDivSubgraph 8 := by
  intro n m _hn _hm hex G
  exact eight_div_of_zeroOne_kernel G (hex G)

/-- Degree along an arbitrary edge-index type and vertex type. -/
def edgeDeg {α ι : Type} [DecidableEq α] (ends : ι → Sym2 α) (F : Finset ι) (v : α) : ℕ :=
  (F.filter fun e => v ∈ ends e).card

/-- Petersen-type hypothesis: every loopless `8`-regular multigraph
(edge set `F`, all vertices of `F`-degree `8`) edge-colours with
`Fin 4` so that each colour occurs exactly twice at each vertex.
Stated over arbitrary finite vertex and edge-index types. -/
def Petersen8 : Prop :=
  ∀ {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
    (ends : ι → Sym2 α),
    (∀ e, ¬ (ends e).IsDiag) →
    ∀ F : Finset ι, (∀ v, edgeDeg ends F v = 8) →
    ∃ c : ι → Fin 4, ∀ v k,
      (F.filter fun e => c e = k ∧ v ∈ ends e).card = 2

/-- Unsplit case: if every `F`-degree is exactly `8`, `Petersen8`
gives the balanced partition directly. -/
theorem balanced_of_eight_regular (hP : Petersen8) {n m : ℕ} (G : LMG n m)
    (F : Finset (Fin m)) (hF : ∀ v, G.deg F v = 8) :
    ∃ c : Fin m → Fin 4, ∀ v k,
      4 * (F.filter (fun e => c e = k ∧ v ∈ G.ends e)).card = G.deg F v := by
  have hF' : ∀ v, edgeDeg G.ends F v = 8 := fun v => hF v
  obtain ⟨c, hc⟩ := hP (α := Fin n) (ι := Fin m) G.ends G.loopless F hF'
  refine ⟨c, fun v k => ?_⟩
  have h1 : (F.filter (fun e => c e = k ∧ v ∈ G.ends e)).card = 2 := hc v k
  rw [h1, hF v]

/-- Transfer across a vertex splitting. `π : β → α` projects the split
vertices `β` onto the original vertices `α`; `ends'` is the split
end-function, lying over `ends` via `Sym2.map π`. If every split vertex
has `F`-degree `8` and each colour occurs twice at each split vertex,
then each colour occurs `2 * ℓ` times at an original vertex with
`ℓ` split copies, and `4 * (2 * ℓ) = 8 * ℓ` is its degree. -/
theorem balanced_transfer {α β ι : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    (π : β → α) (ends : ι → Sym2 α) (ends' : ι → Sym2 β)
    (hmap : ∀ e, Sym2.map π (ends' e) = ends e)
    (hloop : ∀ e, ¬ (ends e).IsDiag)
    (F : Finset ι) (c : ι → Fin 4)
    (hc : ∀ w k, (F.filter fun e => c e = k ∧ w ∈ ends' e).card = 2)
    (hdeg' : ∀ w, edgeDeg ends' F w = 8) :
    ∀ v k, 4 * (F.filter fun e => c e = k ∧ v ∈ ends e).card = edgeDeg ends F v := by
  intro v k
  have hex : ∀ e, ∃ a b : β, ends' e = s(a, b) :=
    fun e => Sym2.exists.mp ⟨ends' e, rfl⟩
  choose a b hab using hex
  set pick : ι → β := fun e => if π (a e) = v then a e else b e with hpick
  have hpick_eq : ∀ e, pick e = (if π (a e) = v then a e else b e) := fun e => rfl
  have hmem : ∀ e, pick e ∈ ends' e := by
    intro e
    rw [hpick_eq e, hab e]
    by_cases h : π (a e) = v
    · rw [if_pos h]; exact Sym2.mem_mk_left _ _
    · rw [if_neg h]; exact Sym2.mem_mk_right _ _
  have hπne : ∀ e, π (a e) ≠ π (b e) := by
    intro e h
    apply hloop e
    rw [← hmap e, hab e, Sym2.map_mk, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have hover : ∀ e, v ∈ ends e → π (pick e) = v := by
    intro e hv
    rw [← hmap e, hab e, Sym2.map_mk, Sym2.mem_iff] at hv
    rw [hpick_eq e]
    by_cases h : π (a e) = v
    · rw [if_pos h]; exact h
    · rw [if_neg h]
      rcases hv with h1 | h1
      · exact absurd h1.symm h
      · exact h1.symm
  have hunique : ∀ e w, w ∈ ends' e → π w = v → w = pick e := by
    intro e w hw hπw
    rw [hab e, Sym2.mem_iff] at hw
    rw [hpick_eq e]
    by_cases h : π (a e) = v
    · rw [if_pos h]
      rcases hw with h1 | h1
      · exact h1
      · exfalso
        have hbv : π (b e) = v := by rw [← h1]; exact hπw
        exact hπne e (by rw [h, hbv])
    · rw [if_neg h]
      rcases hw with h1 | h1
      · exfalso; exact h (by rw [← h1]; exact hπw)
      · exact h1
  set T : Finset β := Finset.univ.filter (fun w => π w = v) with hT
  have hTmem : ∀ w, w ∈ T ↔ π w = v := by
    intro w
    rw [hT, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ w, h⟩⟩
  have sum_eq : ∀ (s : Finset ι) (t : β → Finset ι),
      (∀ e ∈ s, v ∈ ends e) →
      (∀ w ∈ T, (s.filter fun e => pick e = w) = t w) →
      s.card = ∑ w ∈ T, (t w).card := by
    intro s t hs ht
    rw [Finset.card_eq_sum_card_fiberwise (f := pick) (t := T)]
    · exact Finset.sum_congr rfl (fun w hw => by rw [ht w hw])
    · intro e he
      rw [Finset.mem_coe] at he
      have hmemT : pick e ∈ T := by
        rw [hT, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hover e (hs e he)⟩
      exact Finset.mem_coe.mpr hmemT
  have hcol : (F.filter fun e => c e = k ∧ v ∈ ends e).card = 2 * T.card := by
    have h := sum_eq (F.filter fun e => c e = k ∧ v ∈ ends e)
      (fun w => F.filter fun e => c e = k ∧ w ∈ ends' e)
      (fun e he => (Finset.mem_filter.mp he).2.2)
      (by
        intro w hw
        have hπw : π w = v := (hTmem w).mp hw
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨heF, hek, -⟩, hpickw⟩
          exact ⟨heF, hek, hpickw ▸ hmem e⟩
        · rintro ⟨heF, hek, hwmem⟩
          exact ⟨⟨heF, hek, by
            rw [← hmap e]
            exact Sym2.mem_map.mpr ⟨w, hwmem, hπw⟩⟩, (hunique e w hwmem hπw).symm⟩)
    have hsum : (∑ w ∈ T, (F.filter fun e => c e = k ∧ w ∈ ends' e).card)
        = ∑ _w ∈ T, 2 := Finset.sum_congr rfl (fun w _ => hc w k)
    rw [h, hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg : edgeDeg ends F v = 8 * T.card := by
    have h := sum_eq (F.filter fun e => v ∈ ends e)
      (fun w => F.filter fun e => w ∈ ends' e)
      (fun e he => (Finset.mem_filter.mp he).2)
      (by
        intro w hw
        have hπw : π w = v := (hTmem w).mp hw
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨heF, -⟩, hpickw⟩
          exact ⟨heF, hpickw ▸ hmem e⟩
        · rintro ⟨heF, hwmem⟩
          exact ⟨⟨heF, by
            rw [← hmap e]
            exact Sym2.mem_map.mpr ⟨w, hwmem, hπw⟩⟩, (hunique e w hwmem hπw).symm⟩)
    have hsum : (∑ w ∈ T, (F.filter fun e => w ∈ ends' e).card)
        = ∑ _w ∈ T, 8 := Finset.sum_congr rfl (fun w _ => hdeg' w)
    unfold edgeDeg
    rw [h, hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Partition a finite set of cardinal `8 * ℓ` into `ℓ` blocks of `8`,
via `Finset.orderIsoOfFin`: the element of index `i` goes to block `i / 8`. -/
theorem exists_partition8 {ι : Type} [LinearOrder ι] (S : Finset ι) {ℓ : ℕ}
    (hS : S.card = 8 * ℓ) :
    ∃ φ : ι → ℕ, (∀ e ∈ S, φ e < ℓ) ∧ ∀ j < ℓ, (S.filter fun e => φ e = j).card = 8 := by
  set iso := S.orderIsoOfFin hS with hiso
  refine ⟨fun e => if h : e ∈ S then (iso.symm ⟨e, h⟩).val / 8 else 0, ?_, ?_⟩
  · intro e he
    have hlt := (iso.symm ⟨e, he⟩).isLt
    show (if h : e ∈ S then (iso.symm ⟨e, h⟩).val / 8 else 0) < ℓ
    rw [dif_pos he]
    omega
  · intro j hj
    have hbij : (S.filter fun e => (if h : e ∈ S then (iso.symm ⟨e, h⟩).val / 8 else 0) = j).card
        = (Finset.univ : Finset (Fin 8)).card := by
      refine Finset.card_bij
        (fun e he => ⟨(iso.symm ⟨e, (Finset.mem_filter.mp he).1⟩).val - 8 * j, by
          have hfe := (Finset.mem_filter.mp he).2
          rw [dif_pos (Finset.mem_filter.mp he).1] at hfe
          have hlt := (iso.symm ⟨e, (Finset.mem_filter.mp he).1⟩).isLt
          omega⟩) ?_ ?_ ?_
      · intro e _
        exact Finset.mem_univ _
      · intro e1 he1 e2 he2 h
        have h1 := (Finset.mem_filter.mp he1).2
        have h2 := (Finset.mem_filter.mp he2).2
        rw [dif_pos (Finset.mem_filter.mp he1).1] at h1
        rw [dif_pos (Finset.mem_filter.mp he2).1] at h2
        have hlt1 := (iso.symm ⟨e1, (Finset.mem_filter.mp he1).1⟩).isLt
        have hlt2 := (iso.symm ⟨e2, (Finset.mem_filter.mp he2).1⟩).isLt
        have hval0 : (iso.symm ⟨e1, (Finset.mem_filter.mp he1).1⟩).val - 8 * j
            = (iso.symm ⟨e2, (Finset.mem_filter.mp he2).1⟩).val - 8 * j :=
          congrArg Fin.val h
        have hval : (iso.symm ⟨e1, (Finset.mem_filter.mp he1).1⟩).val
            = (iso.symm ⟨e2, (Finset.mem_filter.mp he2).1⟩).val := by omega
        have hsub : (⟨e1, (Finset.mem_filter.mp he1).1⟩ : S)
            = ⟨e2, (Finset.mem_filter.mp he2).1⟩ :=
          iso.symm.injective (Fin.ext hval)
        exact congrArg Subtype.val hsub
      · intro t _
        refine ⟨((iso ⟨8 * j + t.val, by have ht := t.isLt; omega⟩ : S) : ι), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨(iso ⟨8 * j + t.val, by have ht := t.isLt; omega⟩).2, ?_⟩
          rw [dif_pos (iso ⟨8 * j + t.val, by have ht := t.isLt; omega⟩).2]
          have hsymm : iso.symm ⟨((iso ⟨8 * j + t.val, by have ht := t.isLt; omega⟩ : S) : ι),
              (iso ⟨8 * j + t.val, by have ht := t.isLt; omega⟩).2⟩
              = ⟨8 * j + t.val, by have ht := t.isLt; omega⟩ :=
            iso.symm_apply_apply _
          rw [hsymm]
          show (8 * j + t.val) / 8 = j
          have ht := t.isLt
          omega
        · apply Fin.ext
          show (iso.symm ⟨((iso ⟨8 * j + t.val, by have ht := t.isLt; omega⟩ : S) : ι),
              (iso ⟨8 * j + t.val, by have ht := t.isLt; omega⟩).2⟩).val - 8 * j = t.val
          rw [iso.symm_apply_apply]
          exact Nat.add_sub_cancel_left _ _
    rw [hbij]
    simp

/-- Full conditional reduction: assuming the Petersen-type hypothesis
`Petersen8`, the balanced four-partition `balanced_four_partition` of
the sketch holds for every `8`-divisible `F`. The proof splits each
vertex `v` into `ℓ v = deg_F v / 8` copies, assigns the `F`-edges at
`v` to copies in blocks of `8` (`exists_partition8`), applies
`Petersen8` to the split `8`-regular multigraph (edges indexed by
`↥F`), and transfers the colouring back (`balanced_transfer`). -/
theorem balanced_of_petersen (hP : Petersen8) {n m : ℕ} (G : LMG n m)
    (F : Finset (Fin m)) (hF : ∀ v, 8 ∣ G.deg F v) :
    ∃ c : Fin m → Fin 4, ∀ v k,
      4 * (F.filter (fun e => c e = k ∧ v ∈ G.ends e)).card = G.deg F v := by
  have hexℓ : ∀ v, ∃ t : ℕ, G.deg F v = 8 * t := hF
  choose ℓ hℓ using hexℓ
  set endsS : ↥F → Sym2 (Fin n) := fun e => G.ends e.1 with hendsS
  have hloopS : ∀ e, ¬ (endsS e).IsDiag := fun e => G.loopless e.1
  have hdegS : ∀ v, edgeDeg endsS Finset.univ v = G.deg F v := by
    intro v
    unfold edgeDeg LMG.deg
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨e.2, he.2⟩
    · intro e1 _ e2 _ h
      exact Subtype.ext h
    · intro e he
      rw [Finset.mem_filter] at he
      refine ⟨⟨e, he.1⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, he.2⟩
  have hpart : ∀ v, ∃ φ : ↥F → ℕ,
      (∀ e, v ∈ endsS e → φ e < ℓ v) ∧
      ∀ j < ℓ v, (Finset.univ.filter fun e => v ∈ endsS e ∧ φ e = j).card = 8 := by
    intro v
    have hcard : (Finset.univ.filter fun e : ↥F => v ∈ endsS e).card = 8 * ℓ v := by
      have h1 := hdegS v
      unfold edgeDeg at h1
      rw [h1]; exact hℓ v
    obtain ⟨φ, hφlt, hφcard⟩ := exists_partition8
      (Finset.univ.filter fun e : ↥F => v ∈ endsS e) hcard
    refine ⟨φ, ?_, ?_⟩
    · intro e he
      exact hφlt e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    · intro j hj
      have h := hφcard j hj
      rw [← Finset.filter_filter]
      exact h
  choose φ hφlt hφcard using hpart
  have hex : ∀ e, ∃ a b : Fin n, endsS e = s(a, b) :=
    fun e => Sym2.exists.mp ⟨endsS e, rfl⟩
  choose a b hab using hex
  have hne : ∀ e, a e ≠ b e := by
    intro e h
    apply hloopS e
    rw [hab e, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have ha_mem : ∀ e, a e ∈ endsS e := by
    intro e
    rw [hab e]
    exact Sym2.mem_mk_left _ _
  have hb_mem : ∀ e, b e ∈ endsS e := by
    intro e
    rw [hab e]
    exact Sym2.mem_mk_right _ _
  set ends' : ↥F → Sym2 (Σ v, Fin (ℓ v)) := fun e =>
    s(⟨a e, φ (a e) e, hφlt (a e) e (ha_mem e)⟩,
      ⟨b e, φ (b e) e, hφlt (b e) e (hb_mem e)⟩) with hends'
  have hmap : ∀ e, Sym2.map Sigma.fst (ends' e) = endsS e := by
    intro e
    show Sym2.map Sigma.fst
      (s(⟨a e, φ (a e) e, hφlt (a e) e (ha_mem e)⟩,
        ⟨b e, φ (b e) e, hφlt (b e) e (hb_mem e)⟩) : Sym2 (Σ v, Fin (ℓ v))) = endsS e
    rw [Sym2.map_mk]
    exact (hab e).symm
  have hloop' : ∀ e, ¬ (ends' e).IsDiag := by
    intro e
    show ¬ (s(⟨a e, φ (a e) e, hφlt (a e) e (ha_mem e)⟩,
      ⟨b e, φ (b e) e, hφlt (b e) e (hb_mem e)⟩) : Sym2 (Σ v, Fin (ℓ v))).IsDiag
    rw [Sym2.mk_isDiag_iff]
    intro h
    exact hne e (congrArg Sigma.fst h)
  have hdeg' : ∀ w, edgeDeg ends' Finset.univ w = 8 := by
    intro w
    obtain ⟨v, j⟩ := w
    have hfilter : (Finset.univ.filter fun e : ↥F =>
          (⟨v, j⟩ : Σ v, Fin (ℓ v)) ∈ ends' e)
        = Finset.univ.filter fun e => v ∈ endsS e ∧ φ v e = j := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show (⟨v, j⟩ : Σ v, Fin (ℓ v)) ∈
          s(⟨a e, φ (a e) e, hφlt (a e) e (ha_mem e)⟩,
            ⟨b e, φ (b e) e, hφlt (b e) e (hb_mem e)⟩) ↔ v ∈ endsS e ∧ φ v e = j
      rw [Sym2.mem_iff]
      constructor
      · rintro (h | h)
        · obtain ⟨hva, hh⟩ := Sigma.mk.inj_iff.mp h.symm
          subst hva
          exact ⟨ha_mem e, congrArg Fin.val (eq_of_heq hh)⟩
        · obtain ⟨hvb, hh⟩ := Sigma.mk.inj_iff.mp h.symm
          subst hvb
          exact ⟨hb_mem e, congrArg Fin.val (eq_of_heq hh)⟩
      · rintro ⟨hv, hφ⟩
        rw [hab e, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · left
          apply Sigma.mk.inj_iff.mpr
          exact ⟨rfl, heq_of_eq (Fin.ext hφ.symm)⟩
        · right
          apply Sigma.mk.inj_iff.mpr
          exact ⟨rfl, heq_of_eq (Fin.ext hφ.symm)⟩
    unfold edgeDeg
    rw [hfilter]
    exact hφcard v j j.isLt
  obtain ⟨cs, hcs⟩ := hP ends' hloop' Finset.univ hdeg'
  have htrans := balanced_transfer Sigma.fst endsS ends' hmap hloopS
    Finset.univ cs hcs hdeg'
  refine ⟨fun e => if h : e ∈ F then cs ⟨e, h⟩ else 0, ?_⟩
  intro v k
  have hcard : (F.filter fun e =>
        (if h : e ∈ F then cs ⟨e, h⟩ else 0) = k ∧ v ∈ G.ends e).card
      = (Finset.univ.filter fun e : ↥F => cs e = k ∧ v ∈ endsS e).card := by
    refine Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).1⟩) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      refine ⟨Finset.mem_univ _, ?_, he.2.2⟩
      have hce := he.2.1
      rw [dif_pos he.1] at hce
      exact hce
    · intro e1 _ e2 _ h
      exact congrArg Subtype.val h
    · intro e he
      have he2 := (Finset.mem_filter.mp he).2
      refine ⟨e.1, ?_, Subtype.eta e e.2⟩
      rw [Finset.mem_filter]
      refine ⟨e.2, ?_, he2.2⟩
      rw [dif_pos e.2]
      exact he2.1
  rw [hcard, ← hdegS v]
  exact htrans v k

/- Ported from workers7/orient.lean (BalancedOrientation), local edgeDeg dropped. -/
lemma exists_ne_endpoints {α ι : Type} (ends : ι → Sym2 α)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (e : ι) :
    ∃ a b : α, ends e = s(a, b) ∧ a ≠ b := by
  obtain ⟨a, b, hab⟩ := Sym2.exists.mp ⟨ends e, rfl⟩
  refine ⟨a, b, hab, ?_⟩
  intro h
  apply hloop e
  rw [hab, h]
  exact Sym2.mk_isDiag_iff.mpr rfl

/-- Double counting: sum of degrees over a vertex set `N` equals the sum
over edges of the number of endpoints of the edge lying in `N`. -/
lemma sum_edgeDeg_eq_sum_filter_card {α ι : Type} [DecidableEq α]
    (ends : ι → Sym2 α) (F : Finset ι) (N : Finset α) :
    ∑ v ∈ N, edgeDeg ends F v = ∑ e ∈ F, (N.filter fun v => v ∈ ends e).card := by
  unfold edgeDeg
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma filter_univ_mem_card_eq_two {α ι : Type} [DecidableEq α] [Fintype α]
    (ends : ι → Sym2 α) (hloop : ∀ e, ¬ (ends e).IsDiag) (e : ι) :
    (Finset.univ.filter fun v => v ∈ ends e).card = 2 := by
  obtain ⟨a, b, hab, habne⟩ := exists_ne_endpoints ends hloop e
  have hset : Finset.univ.filter (fun v => v ∈ ends e) = {a, b} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [hab, Sym2.mem_iff]
  rw [hset, Finset.card_pair habne]

lemma sum_edgeDeg_univ {α ι : Type} [DecidableEq α] [Fintype α]
    (ends : ι → Sym2 α) (hloop : ∀ e, ¬ (ends e).IsDiag) (F : Finset ι) :
    ∑ v, edgeDeg ends F v = 2 * F.card := by
  rw [sum_edgeDeg_eq_sum_filter_card ends F Finset.univ]
  simp only [filter_univ_mem_card_eq_two ends hloop, Finset.sum_const, smul_eq_mul,
    mul_comm]

/-- Number of slots `Σ v, Fin (d v / 2)` lying over a vertex set `N`. -/
lemma card_filter_fst_mem {α : Type} [Fintype α] [DecidableEq α] (d : α → ℕ)
    (N : Finset α) :
    (Finset.univ.filter fun s : Σ v, Fin (d v / 2) => s.1 ∈ N).card
      = ∑ v ∈ N, d v / 2 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (t := N) (by
    intro s hs
    rw [Finset.mem_coe] at hs ⊢
    exact (Finset.mem_filter.mp hs).2)]
  apply Finset.sum_congr rfl
  intro v hv
  have hfib : {s ∈ Finset.univ.filter (fun s : Σ v, Fin (d v / 2) => s.1 ∈ N)
        | Sigma.fst s = v}
      = Finset.univ.image (Sigma.mk v) := by
    ext s
    constructor
    · intro hs
      rw [Finset.mem_filter] at hs
      obtain ⟨hsN, hsv⟩ := hs
      rw [Finset.mem_filter] at hsN
      obtain ⟨v₀, j⟩ := s
      subst hsv
      rw [Finset.mem_image]
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · intro hs
      rw [Finset.mem_image] at hs
      obtain ⟨j, _, rfl⟩ := hs
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  rw [hfib, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- Balanced orientation of an even loopless multigraph.

For every loopless multigraph (edges indexed by `ι`, vertices in `α`)
and every edge finset `F` in which every vertex has even `F`-degree,
there is an orientation `tail`/`head` of the `F`-edges such that at
every vertex exactly half of the incident `F`-edges leave and half
enter: each of the two counts equals `edgeDeg ends F v / 2`.

Proof by Hall's theorem on a slot bipartite graph (not by trails):
replace each vertex `v` by `edgeDeg ends F v / 2` slots
`Σ v, Fin (edgeDeg / 2)`; join an edge `e ∈ F` to all slots over its
two endpoints. Hall's condition is the double count
`2|S| ≤ Σ_{v ∈ N(S)} deg_F v`, since each edge of `S` has both
(distinct, loopless) endpoints in `N(S)`. The resulting injective
assignment is bijective (equal cardinalities), and the slot vertex
assigned to `e` is declared its tail; the head is the other endpoint. -/
theorem balanced_orientation {α ι : Type} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (ends : ι → Sym2 α)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (F : Finset ι)
    (heven : ∀ v, Even (edgeDeg ends F v)) :
    ∃ tail head : ι → α,
      (∀ e ∈ F, s(tail e, head e) = ends e ∧ tail e ∈ ends e ∧ head e ∈ ends e
        ∧ tail e ≠ head e) ∧
      ∀ v, (F.filter fun e => tail e = v).card = edgeDeg ends F v / 2 ∧
            (F.filter fun e => head e = v).card = edgeDeg ends F v / 2 := by
  choose a b hab habne using fun e => exists_ne_endpoints ends hloop e
  -- Neighbour slot finsets for Hall's theorem, over the slot type.
  set t : ↥F → Finset (Σ v, Fin (edgeDeg ends F v / 2)) :=
    fun e => Finset.univ.filter fun s => s.1 ∈ ends e.1 with ht
  have hall : ∀ s : Finset ↥F, s.card ≤ (s.biUnion t).card := by
    intro s
    set N : Finset α := Finset.univ.filter fun v => ∃ e ∈ s, v ∈ ends e.1 with hN
    have hbi : s.biUnion t
        = Finset.univ.filter fun sl : Σ v, Fin (edgeDeg ends F v / 2) => sl.1 ∈ N := by
      ext sl
      simp only [Finset.mem_biUnion, ht, Finset.mem_filter, Finset.mem_univ, true_and, hN]
    set sF : Finset ι := s.image Subtype.val with hsF
    have hsFcard : sF.card = s.card :=
      Finset.card_image_of_injective s Subtype.val_injective
    have hsFsub : sF ⊆ F := by
      intro e he
      rw [hsF, Finset.mem_image] at he
      obtain ⟨e', _, rfl⟩ := he
      exact e'.2
    have hge : ∀ e ∈ sF, 2 ≤ (N.filter fun v => v ∈ ends e).card := by
      intro e he
      rw [hsF, Finset.mem_image] at he
      obtain ⟨e', hes, rfl⟩ := he
      have haN : a e'.1 ∈ N.filter (fun v => v ∈ ends e'.1) := by
        rw [Finset.mem_filter]
        refine ⟨?_, by rw [hab]; exact Sym2.mem_mk_left _ _⟩
        rw [hN, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, e', hes, by rw [hab]; exact Sym2.mem_mk_left _ _⟩
      have hbN : b e'.1 ∈ N.filter (fun v => v ∈ ends e'.1) := by
        rw [Finset.mem_filter]
        refine ⟨?_, by rw [hab]; exact Sym2.mem_mk_right _ _⟩
        rw [hN, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, e', hes, by rw [hab]; exact Sym2.mem_mk_right _ _⟩
      have hsub : ({a e'.1, b e'.1} : Finset α) ⊆ N.filter (fun v => v ∈ ends e'.1) := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact haN
        · exact hbN
      calc (2 : ℕ) = ({a e'.1, b e'.1} : Finset α).card
            := (Finset.card_pair (habne _)).symm
        _ ≤ (N.filter fun v => v ∈ ends e'.1).card := Finset.card_le_card hsub
    have h2le : 2 * s.card ≤ 2 * (s.biUnion t).card := by
      rw [hbi, card_filter_fst_mem]
      have htwo : 2 * (∑ v ∈ N, edgeDeg ends F v / 2)
          = ∑ v ∈ N, edgeDeg ends F v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        obtain ⟨k, hk⟩ := heven v
        omega
      rw [htwo, sum_edgeDeg_eq_sum_filter_card ends F N]
      calc 2 * s.card = ∑ _e ∈ sF, (2 : ℕ) := by
            rw [Finset.sum_const, smul_eq_mul, hsFcard, mul_comm]
        _ ≤ ∑ e ∈ sF, (N.filter fun v => v ∈ ends e).card := Finset.sum_le_sum hge
        _ ≤ ∑ e ∈ F, (N.filter fun v => v ∈ ends e).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsFsub (fun e _ _ => Nat.zero_le _)
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hf_mem' : ∀ e : ↥F, (f e).1 ∈ ends e.1 := by
    intro e
    have h := hf_mem e
    rw [ht] at h
    exact (Finset.mem_filter.mp h).2
  have hcardβ : Fintype.card (Σ v, Fin (edgeDeg ends F v / 2)) = F.card := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hsum := sum_edgeDeg_univ ends hloop F
    have htwo : 2 * (∑ v, edgeDeg ends F v / 2) = ∑ v, edgeDeg ends F v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      obtain ⟨k, hk⟩ := heven v
      omega
    omega
  have hsurj : Function.Surjective f := by
    intro sl
    have himg : Finset.univ.image f = (Finset.univ : Finset (Σ v, Fin (edgeDeg ends F v / 2))) := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe,
        hcardβ]
    have hsl : sl ∈ Finset.univ.image f := by
      rw [himg]
      exact Finset.mem_univ sl
    rw [Finset.mem_image] at hsl
    obtain ⟨e, _, he⟩ := hsl
    exact ⟨e, he⟩
  -- The orientation: tail is the vertex of the slot assigned by Hall.
  set tail : ι → α := fun e => if h : e ∈ F then (f ⟨e, h⟩).1 else a e with htaildef
  set head : ι → α := fun e =>
    if h : e ∈ F then (if tail e = a e then b e else a e) else b e with hheaddef
  have htail_eq : ∀ e (h : e ∈ F), tail e = (f ⟨e, h⟩).1 := by
    intro e h
    simp only [htaildef, dif_pos h]
  have hhead_eq : ∀ e ∈ F, head e = (if tail e = a e then b e else a e) := by
    intro e he
    simp only [hheaddef, dif_pos he]
  have htail_mem : ∀ e ∈ F, tail e ∈ ends e := by
    intro e he
    rw [htail_eq e he]
    exact hf_mem' ⟨e, he⟩
  have htail_or : ∀ e ∈ F, tail e = a e ∨ tail e = b e := by
    intro e he
    have h := htail_mem e he
    rw [hab e, Sym2.mem_iff] at h
    exact h
  have hsymm : ∀ e ∈ F, s(tail e, head e) = ends e := by
    intro e he
    rw [hhead_eq e he, hab e]
    by_cases h : tail e = a e
    · rw [if_pos h, h]
    · rw [if_neg h]
      rcases htail_or e he with h1 | h1
      · exact absurd h1 h
      · rw [h1, Sym2.eq_swap]
  have hhead_mem : ∀ e ∈ F, head e ∈ ends e := by
    intro e he
    rw [← hsymm e he]
    exact Sym2.mem_mk_right _ _
  have hne_th : ∀ e ∈ F, tail e ≠ head e := by
    intro e he h
    apply hloop e
    rw [← hsymm e he, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have htail_card_fiber : ∀ v, (Finset.univ.filter
      (fun s : Σ v, Fin (edgeDeg ends F v / 2) => s.1 = v)).card
      = edgeDeg ends F v / 2 := by
    intro v
    have h := card_filter_fst_mem (edgeDeg ends F) {v}
    rw [Finset.sum_singleton] at h
    have hcongr : Finset.univ.filter (fun s : Σ v, Fin (edgeDeg ends F v / 2) => s.1 = v)
        = Finset.univ.filter (fun s : Σ v, Fin (edgeDeg ends F v / 2) => s.1 ∈ ({v} : Finset α)) :=
      Finset.filter_congr (fun s _ => (Finset.mem_singleton).symm)
    rw [hcongr]
    exact h
  have htail_count : ∀ v, (F.filter fun e => tail e = v).card
      = edgeDeg ends F v / 2 := by
    intro v
    rw [← htail_card_fiber v]
    apply Finset.card_bij (fun e he => f ⟨e, (Finset.mem_filter.mp he).1⟩)
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← htail_eq e he.1]
      exact he.2
    · intro e₁ he₁ e₂ he₂ hEq
      have h := hf_inj hEq
      exact congrArg Subtype.val h
    · intro sl hsl
      rw [Finset.mem_filter] at hsl
      obtain ⟨⟨e₀, he₀⟩, rfl⟩ := hsurj sl
      refine ⟨e₀, ?_, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨he₀, ?_⟩
      rw [htail_eq e₀ he₀]
      exact hsl.2
  have hhead_char : ∀ e ∈ F, ∀ v, head e = v ↔ v ∈ ends e ∧ tail e ≠ v := by
    intro e he v
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rw [← h]
        exact hhead_mem e he
      · intro ht
        exact hne_th e he (ht.trans h.symm)
    · rintro ⟨hv, htne⟩
      rw [hhead_eq e he]
      rw [hab e, Sym2.mem_iff] at hv
      rcases htail_or e he with ht | ht
      · rw [if_pos ht]
        rcases hv with rfl | rfl
        · exact absurd ht htne
        · rfl
      · have hna : tail e ≠ a e := by
          rw [ht]
          exact fun h => habne e h.symm
        rw [if_neg hna]
        rcases hv with rfl | rfl
        · rfl
        · exact absurd ht htne
  have hhead_count : ∀ v, (F.filter fun e => head e = v).card
      = edgeDeg ends F v / 2 := by
    intro v
    set s0 : Finset ι := F.filter fun e => v ∈ ends e with hs0
    have hhead_filter : F.filter (fun e => head e = v)
        = s0.filter (fun e => ¬ tail e = v) := by
      ext e
      simp only [Finset.mem_filter, hs0]
      constructor
      · rintro ⟨heF, hh⟩
        exact ⟨⟨heF, ((hhead_char e heF v).mp hh).1⟩, ((hhead_char e heF v).mp hh).2⟩
      · rintro ⟨⟨heF, hv⟩, htne⟩
        exact ⟨heF, (hhead_char e heF v).mpr ⟨hv, htne⟩⟩
    have htail_filter : F.filter (fun e => tail e = v)
        = s0.filter (fun e => tail e = v) := by
      ext e
      simp only [Finset.mem_filter, hs0]
      constructor
      · rintro ⟨heF, ht⟩
        refine ⟨⟨heF, ?_⟩, ht⟩
        rw [← ht]
        exact htail_mem e heF
      · rintro ⟨⟨heF, _⟩, ht⟩
        exact ⟨heF, ht⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := s0)
      (p := fun e => tail e = v)
    rw [← htail_filter, htail_count v] at hpart
    have hev : 2 * (edgeDeg ends F v / 2) = edgeDeg ends F v := by
      obtain ⟨k, hk⟩ := heven v
      omega
    have hcard0 : s0.card = edgeDeg ends F v := rfl
    rw [hhead_filter]
    omega
  refine ⟨tail, head, ?_, ?_⟩
  · intro e he
    exact ⟨hsymm e he, htail_mem e he, hhead_mem e he, hne_th e he⟩
  · intro v
    exact ⟨htail_count v, hhead_count v⟩

/-- Specialisation to the `8`-regular case needed by `Petersen8`:
at every vertex exactly four `F`-edges leave and four enter. -/
theorem balanced_orientation_eight {α ι : Type} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (ends : ι → Sym2 α)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (F : Finset ι)
    (hdeg : ∀ v, edgeDeg ends F v = 8) :
    ∃ tail head : ι → α,
      (∀ e ∈ F, s(tail e, head e) = ends e ∧ tail e ∈ ends e ∧ head e ∈ ends e
        ∧ tail e ≠ head e) ∧
      ∀ v, (F.filter fun e => tail e = v).card = 4 ∧
            (F.filter fun e => head e = v).card = 4 := by
  obtain ⟨tail, head, hsymm, hcount⟩ := balanced_orientation ends hloop F (fun v => by
    rw [hdeg v]
    exact ⟨4, rfl⟩)
  refine ⟨tail, head, hsymm, fun v => ?_⟩
  obtain ⟨ht, hh⟩ := hcount v
  rw [hdeg v] at ht hh
  exact ⟨ht, hh⟩


section HallTwoFactorSection

/- Ported from workers7/hall.lean (HallTwoFactor), local edgeDeg dropped. -/
variable {α ι : Type}

/-- Out-degree toward `tail`: edges of `F` leaving `v`. -/
def outDeg [DecidableEq α] (tail : ι → α) (F : Finset ι) (v : α) : ℕ :=
  (F.filter fun e => tail e = v).card

/-- In-degree toward `head`: edges of `F` entering `v`. -/
def inDeg [DecidableEq α] (head : ι → α) (F : Finset ι) (v : α) : ℕ :=
  (F.filter fun e => head e = v).card


/-- Neighbourhood of `v` in the bipartite double cover: heads of the
`F`-edges with tail `v`. Left copy of `v` is joined to right copy of
`head e` for each `e ∈ F` with `tail e = v` (with multiplicity in `F`,
collapsed to a set here). -/
def nbrs [DecidableEq α] (tail head : ι → α) (F : Finset ι) (v : α) : Finset α :=
  (F.filter fun e => tail e = v).image head

/-- Hall condition for a `d`-regular bipartite double cover, by counting
edges with multiplicity. Assumptions read on the double cover: every
left vertex has out-degree `d` and every right vertex has in-degree `d`.
For `s` on the left, the `F`-edges leaving `s` number `d * |s|`; they all
land in `N(s)`, and each `w ∈ N(s)` receives at most `d` of them (its
total in-degree). Hence `d * |s| ≤ d * |N(s)|`, and `d > 0` cancels. -/
theorem hall_condition_of_regular [DecidableEq α] (tail head : ι → α) (F : Finset ι) (d : ℕ)
    (hd : 0 < d)
    (hout : ∀ v, outDeg tail F v = d) (hin : ∀ v, inDeg head F v = d) :
    ∀ s : Finset α, s.card ≤ (s.biUnion (nbrs tail head F)).card := by
  intro s
  set N : Finset α := s.biUnion (nbrs tail head F) with hN
  set E : Finset ι := F.filter (fun e => tail e ∈ s) with hE
  have hEcard : E.card = d * s.card := by
    have hmaps : Set.MapsTo tail ↑E ↑s := by
      intro e he
      rw [Finset.mem_coe, hE, Finset.mem_filter] at he
      exact Finset.mem_coe.mpr he.2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ v ∈ s, (E.filter fun e => tail e = v).card = d := by
      intro v hv
      have hset : E.filter (fun e => tail e = v) = F.filter (fun e => tail e = v) := by
        ext e
        simp only [hE, Finset.mem_filter]
        constructor
        · rintro ⟨⟨heF, -⟩, ht⟩
          exact ⟨heF, ht⟩
        · rintro ⟨heF, ht⟩
          exact ⟨⟨heF, ht.symm ▸ hv⟩, ht⟩
      rw [hset]
      exact hout v
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hEle : E.card ≤ d * N.card := by
    have hmaps : Set.MapsTo head ↑E ↑N := by
      intro e he
      rw [Finset.mem_coe, hE, Finset.mem_filter] at he
      rw [Finset.mem_coe, hN, Finset.mem_biUnion]
      refine ⟨tail e, he.2, ?_⟩
      rw [nbrs, Finset.mem_image]
      exact ⟨e, Finset.mem_filter.mpr ⟨he.1, rfl⟩, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hle : ∀ w ∈ N, (E.filter fun e => head e = w).card ≤ inDeg head F w := by
      intro w _
      unfold inDeg
      apply Finset.card_le_card
      intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨(Finset.mem_filter.mp he.1).1, he.2⟩
    calc (∑ w ∈ N, (E.filter fun e => head e = w).card)
        ≤ ∑ w ∈ N, inDeg head F w := Finset.sum_le_sum hle
      _ = d * N.card := by
          rw [Finset.sum_congr rfl (fun w _ => hin w), Finset.sum_const, smul_eq_mul,
            mul_comm]
  have hmul : d * s.card ≤ d * N.card := hEcard.ge.trans hEle
  exact Nat.le_of_mul_le_mul_left hmul hd

/-- Abstract matching extraction (no Hall needed): an injective map `φ`
with a chosen `F`-edge `e v` from `v` to `φ v` for every `v` yields a
spanning edge set `F2` with exactly one outgoing and one incoming edge
at every vertex. The incoming count uses surjectivity of `φ`, which for
an injective self-map of a finite type is `Finite.injective_iff_surjective`. -/
theorem exists_two_factor_of_matching [Fintype α] [DecidableEq α] [DecidableEq ι]
    (tail head : ι → α) (F : Finset ι)
    (φ : α → α) (hφinj : Function.Injective φ)
    (hφ : ∀ v, ∃ e ∈ F, tail e = v ∧ head e = φ v) :
    ∃ F2 : Finset ι, F2 ⊆ F ∧
      (∀ v, (F2.filter fun e => tail e = v).card = 1) ∧
      (∀ v, (F2.filter fun e => head e = v).card = 1) := by
  choose e heF htail hhead using hφ
  have hsurj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφinj
  refine ⟨Finset.univ.image e, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, -, rfl⟩ := hx
    exact heF v
  · intro v
    have hset : (Finset.univ.image e).filter (fun x => tail x = v) = {e v} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨u, rfl⟩, ht⟩
        have huv : u = v := by rw [← htail u]; exact ht
        rw [huv]
      · intro hx
        rw [hx]
        exact ⟨⟨v, rfl⟩, htail v⟩
    rw [hset, Finset.card_singleton]
  · intro v
    obtain ⟨u₀, hu₀⟩ := hsurj v
    have hset : (Finset.univ.image e).filter (fun x => head x = v) = {e u₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨u, rfl⟩, hh⟩
        have hφeq : φ u = φ u₀ := by rw [← hhead u, hh, hu₀]
        have hu : u = u₀ := hφinj hφeq
        rw [hu]
      · intro hx
        rw [hx]
        exact ⟨⟨u₀, rfl⟩, by rw [hhead u₀, hu₀]⟩
    rw [hset, Finset.card_singleton]

/-- Conditional wrapper, with the matching existence stated explicitly:
if there is an injective `φ : α → α` matched into `F` by `tail`/`head`,
then the extracted `F2` is `1`-regular on both sides. -/
theorem exists_two_factor_of_matching_existence [Fintype α] [DecidableEq α] [DecidableEq ι]
    (tail head : ι → α) (F : Finset ι)
    (hmatch : ∃ φ : α → α, Function.Injective φ ∧
      ∀ v, ∃ e ∈ F, tail e = v ∧ head e = φ v) :
    ∃ F2 : Finset ι, F2 ⊆ F ∧
      (∀ v, (F2.filter fun e => tail e = v).card = 1) ∧
      (∀ v, (F2.filter fun e => head e = v).card = 1) := by
  obtain ⟨φ, hφinj, hφ⟩ := hmatch
  exact exists_two_factor_of_matching tail head F φ hφinj hφ

/-- Under an orientation `Sym2.mk (tail e) (head e) = ends e` of a
loopless multigraph, the undirected degree splits as in-degree plus
out-degree (the two endpoint cases are disjoint because `tail e ≠ head e`). -/
theorem edgeDeg_eq_indeg_add_outdeg [DecidableEq α] [DecidableEq ι]
    (ends : ι → Sym2 α) (tail head : ι → α)
    (F S : Finset ι) (hSF : S ⊆ F)
    (hends : ∀ e ∈ F, Sym2.mk (tail e) (head e) = ends e)
    (hloop : ∀ e ∈ F, ¬ (ends e).IsDiag) (v : α) :
    edgeDeg ends S v = inDeg head S v + outDeg tail S v := by
  have hne : ∀ e ∈ S, tail e ≠ head e := by
    intro e he hteq
    apply hloop e (hSF he)
    rw [← hends e (hSF he), hteq]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have hfiltereq : S.filter (fun e => v ∈ ends e)
      = (S.filter fun e => head e = v) ∪ (S.filter fun e => tail e = v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · intro he
      have heS : e ∈ S := he.1
      have hvmem : v ∈ ends e := he.2
      rw [← hends e (hSF heS), Sym2.mem_iff] at hvmem
      rcases hvmem with h | h
      · exact Or.inr ⟨heS, h.symm⟩
      · exact Or.inl ⟨heS, h.symm⟩
    · rintro (⟨heS, hh⟩ | ⟨heS, ht⟩)
      · refine ⟨heS, ?_⟩
        rw [← hends e (hSF heS), Sym2.mem_iff]
        exact Or.inr hh.symm
      · refine ⟨heS, ?_⟩
        rw [← hends e (hSF heS), Sym2.mem_iff]
        exact Or.inl ht.symm
  have hdisj : Disjoint (S.filter fun e => head e = v) (S.filter fun e => tail e = v) := by
    rw [Finset.disjoint_left]
    rintro e he1 he2
    rw [Finset.mem_filter] at he1 he2
    exact hne e he1.1 (by rw [he2.2, he1.2])
  unfold edgeDeg inDeg outDeg
  rw [hfiltereq, Finset.card_union_of_disjoint hdisj]

/-- Main conditional extraction: a balanced orientation of a
`2d`-regular (in the oriented sense: out-degree `d` everywhere and
in-degree equal to out-degree everywhere, `d > 0`) loopless multigraph
contains a spanning `2`-regular edge set `F2 ⊆ F`, namely one outgoing
and one incoming matched edge at every vertex. The bipartite double
cover is `d`-regular, Hall applies by `hall_condition_of_regular`, and
the matching is turned into edges by `exists_two_factor_of_matching`. -/
theorem exists_two_factor_of_balanced [Fintype α] [DecidableEq α] [DecidableEq ι]
    (ends : ι → Sym2 α) (tail head : ι → α)
    (F : Finset ι) (d : ℕ) (hd : 0 < d)
    (hends : ∀ e ∈ F, Sym2.mk (tail e) (head e) = ends e)
    (hloop : ∀ e ∈ F, ¬ (ends e).IsDiag)
    (hout : ∀ v, outDeg tail F v = d)
    (hbal : ∀ v, inDeg head F v = outDeg tail F v) :
    ∃ F2 : Finset ι, F2 ⊆ F ∧
      (∀ v, (F2.filter fun e => tail e = v).card = 1) ∧
      (∀ v, (F2.filter fun e => head e = v).card = 1) ∧
      (∀ v, edgeDeg ends F2 v = 2) ∧
      (∀ v, edgeDeg ends F v = 2 * d) := by
  have hin : ∀ v, inDeg head F v = d := fun v => by rw [hbal v, hout v]
  have hhall := hall_condition_of_regular tail head F d hd hout hin
  obtain ⟨φ, hφinj, hφmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (nbrs tail head F)).mp hhall
  have hφ : ∀ v, ∃ e ∈ F, tail e = v ∧ head e = φ v := by
    intro v
    have hv := hφmem v
    rw [nbrs, Finset.mem_image] at hv
    obtain ⟨e, he, hhe⟩ := hv
    rw [Finset.mem_filter] at he
    exact ⟨e, he.1, he.2, hhe⟩
  obtain ⟨F2, hF2sub, htailF2, hheadF2⟩ :=
    exists_two_factor_of_matching tail head F φ hφinj hφ
  refine ⟨F2, hF2sub, htailF2, hheadF2, ?_, ?_⟩
  · intro v
    rw [edgeDeg_eq_indeg_add_outdeg ends tail head F F2 hF2sub hends hloop v]
    unfold inDeg outDeg
    rw [hheadF2 v, htailF2 v]
  · intro v
    rw [edgeDeg_eq_indeg_add_outdeg ends tail head F F (Finset.Subset.refl F) hends hloop v,
      hin v, hout v]
    ring

end HallTwoFactorSection

/-- One 2-factor extraction at even degree `2 * d`: orient the edges of `F`
balancedly (Hall on slots) and extract one outgoing and one incoming edge
at every vertex (Hall on the bipartite double cover). The remainder
`F \ F2` has degree `2 * (d - 1)` everywhere. -/
theorem exists_two_factor_of_even {α ι : Type} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (ends : ι → Sym2 α)
    (hloop : ∀ e, ¬ (ends e).IsDiag) (F : Finset ι) (d : ℕ) (hd : 0 < d)
    (hdeg : ∀ v, edgeDeg ends F v = 2 * d) :
    ∃ F2 : Finset ι, F2 ⊆ F ∧ (∀ v, edgeDeg ends F2 v = 2) ∧
      ∀ v, edgeDeg ends (F \ F2) v = 2 * (d - 1) := by
  have heven : ∀ v, Even (edgeDeg ends F v) := fun v => ⟨d, by rw [hdeg v]; ring⟩
  obtain ⟨tail, head, hends1, hcounts⟩ := balanced_orientation ends hloop F heven
  have hdiv : ∀ v, edgeDeg ends F v / 2 = d := fun v => by rw [hdeg v]; omega
  obtain ⟨F2, hF2sub, -, -, hF2deg, -⟩ := exists_two_factor_of_balanced ends tail head F d hd
    (fun e he => (hends1 e he).1)
    (fun e _ => hloop e)
    (fun v => by unfold outDeg; rw [(hcounts v).1, hdiv v])
    (fun v => by unfold inDeg outDeg; rw [(hcounts v).2, (hcounts v).1])
  refine ⟨F2, hF2sub, hF2deg, fun v => ?_⟩
  have hfilter : ((F \ F2).filter fun e => v ∈ ends e) =
      (F.filter fun e => v ∈ ends e) \ (F2.filter fun e => v ∈ ends e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h3⟩, fun h => h2 h.1⟩
    · rintro ⟨⟨h1, h3⟩, h4⟩
      exact ⟨⟨h1, fun h2F2 => h4 ⟨h2F2, h3⟩⟩, h3⟩
  have hsub' : (F2.filter fun e => v ∈ ends e) ⊆ (F.filter fun e => v ∈ ends e) := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨hF2sub he.1, he.2⟩
  unfold edgeDeg
  rw [hfilter, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub']
  have h1 : (F.filter fun e => v ∈ ends e).card = 2 * d := hdeg v
  have h2 : (F2.filter fun e => v ∈ ends e).card = 2 := hF2deg v
  rw [h1, h2]
  omega

/-- `Petersen8` proved: iterate the 2-factor extraction at `d = 4, 3, 2`
on `F`, `F \ F2₀`, `F \ F2₀ \ F2₁`; the last remainder is the fourth
2-factor. Colour by the first factor containing the edge. -/
theorem petersen8_proof : Petersen8 := by
  intro α ι _ _ _ ends hloop F hdeg8
  classical
  obtain ⟨F0, hF0sub, hF0deg, hF0rem⟩ := exists_two_factor_of_even ends hloop F 4
    (by norm_num) (fun v => by rw [hdeg8 v])
  obtain ⟨F1, hF1sub, hF1deg, hF1rem⟩ := exists_two_factor_of_even ends hloop (F \ F0) 3
    (by norm_num) (fun v => by rw [hF0rem v])
  obtain ⟨F2, hF2sub, hF2deg, hF2rem⟩ := exists_two_factor_of_even ends hloop ((F \ F0) \ F1) 2
    (by norm_num) (fun v => by rw [hF1rem v])
  set F3 := ((F \ F0) \ F1) \ F2 with hF3def
  have hF3deg : ∀ v, edgeDeg ends F3 v = 2 := fun v => by rw [hF2rem v]
  have hF1subF : F1 ⊆ F := fun e he => (Finset.mem_sdiff.mp (hF1sub he)).1
  have hF2subF : F2 ⊆ F := fun e he =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hF2sub he)).1).1
  have hF3subF : F3 ⊆ F := fun e he =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1).1
  have hdisj01 : ∀ e ∈ F1, e ∉ F0 := fun e he h0 => (Finset.mem_sdiff.mp (hF1sub he)).2 h0
  have hdisj02 : ∀ e ∈ F2, e ∉ F0 := fun e he h0 =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hF2sub he)).1).2 h0
  have hdisj12 : ∀ e ∈ F2, e ∉ F1 := fun e he h1 => (Finset.mem_sdiff.mp (hF2sub he)).2 h1
  have hdisj03 : ∀ e ∈ F3, e ∉ F0 := fun e he h0 =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1).2 h0
  have hdisj13 : ∀ e ∈ F3, e ∉ F1 := fun e he h1 =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).2 h1
  have hdisj23 : ∀ e ∈ F3, e ∉ F2 := fun e he h2 => (Finset.mem_sdiff.mp he).2 h2
  refine ⟨fun e => if e ∈ F0 then 0 else if e ∈ F1 then 1 else if e ∈ F2 then 2 else 3, ?_⟩
  intro v k
  have hc : ∀ e, ((if e ∈ F0 then (0 : Fin 4) else if e ∈ F1 then 1 else if e ∈ F2 then 2 else 3)).val =
      if e ∈ F0 then 0 else if e ∈ F1 then 1 else if e ∈ F2 then 2 else 3 := by
    intro e
    by_cases h0 : e ∈ F0 <;> by_cases h1 : e ∈ F1 <;> by_cases h2 : e ∈ F2 <;>
      simp only [h0, h1, h2, if_true, if_false] <;> rfl
  obtain ⟨k, hk⟩ := k
  interval_cases k
  · have hfeq : (F.filter fun e => (if e ∈ F0 then (0 : Fin 4) else if e ∈ F1 then 1 else if e ∈ F2 then 2 else 3) = ⟨0, by omega⟩ ∧ v ∈ ends e) =
        (F0.filter fun e => v ∈ ends e) := by
      ext e
      simp only [Finset.mem_filter, Fin.ext_iff, hc]
      by_cases h0 : e ∈ F0
      · have heF : e ∈ F := hF0sub h0
        simp [h0, heF]
      · by_cases h1 : e ∈ F1
        · simp [h0, h1]
        · by_cases h2 : e ∈ F2 <;> simp [h0, h1, h2]
    rw [hfeq]
    exact hF0deg v
  · have hfeq : (F.filter fun e => (if e ∈ F0 then (0 : Fin 4) else if e ∈ F1 then 1 else if e ∈ F2 then 2 else 3) = ⟨1, by omega⟩ ∧ v ∈ ends e) =
        (F1.filter fun e => v ∈ ends e) := by
      ext e
      simp only [Finset.mem_filter, Fin.ext_iff, hc]
      by_cases h0 : e ∈ F0
      · have h1 : e ∉ F1 := fun h1 => hdisj01 e h1 h0
        simp [h0, h1]
      · by_cases h1 : e ∈ F1
        · have heF : e ∈ F := hF1subF h1
          simp [h0, h1, heF]
        · by_cases h2 : e ∈ F2 <;> simp [h0, h1, h2]
    rw [hfeq]
    exact hF1deg v
  · have hfeq : (F.filter fun e => (if e ∈ F0 then (0 : Fin 4) else if e ∈ F1 then 1 else if e ∈ F2 then 2 else 3) = ⟨2, by omega⟩ ∧ v ∈ ends e) =
        (F2.filter fun e => v ∈ ends e) := by
      ext e
      simp only [Finset.mem_filter, Fin.ext_iff, hc]
      by_cases h0 : e ∈ F0
      · have h2 : e ∉ F2 := fun h2 => hdisj02 e h2 h0
        simp [h0, h2]
      · by_cases h1 : e ∈ F1
        · have h2 : e ∉ F2 := fun h2 => hdisj12 e h2 h1
          simp [h0, h1, h2]
        · by_cases h2 : e ∈ F2
          · have heF : e ∈ F := hF2subF h2
            simp [h0, h1, h2, heF]
          · simp [h0, h1, h2]
    rw [hfeq]
    exact hF2deg v
  · have hfeq : (F.filter fun e => (if e ∈ F0 then (0 : Fin 4) else if e ∈ F1 then 1 else if e ∈ F2 then 2 else 3) = ⟨3, by omega⟩ ∧ v ∈ ends e) =
        (F3.filter fun e => v ∈ ends e) := by
      ext e
      simp only [Finset.mem_filter, Fin.ext_iff, hc, hF3def, Finset.mem_sdiff]
      by_cases h0 : e ∈ F0
      · simp [h0]
      · by_cases h1 : e ∈ F1
        · simp [h0, h1]
        · by_cases h2 : e ∈ F2 <;> simp [h0, h1, h2]
    rw [hfeq]
    exact hF3deg v

/-! ## HD4: sharp refined Davenport bound for `(ZMod 8)^r` by digit equations
over `ZMod 2` plus Chevalley–Warning (`warning`, `exists_ne_zero_eval_eq_zero`
above, copied from `workers7/cw.lean`). -/

lemma choose4_step4 (n : ℕ) : ((n + 4).choose 4) % 2 = (n.choose 4 + 1) % 2 := by
  have e41 : (n + 1).choose 4 = n.choose 3 + n.choose 4 := by
    simpa using Nat.choose_succ_succ n 3
  have e42 : (n + 2).choose 4 = (n + 1).choose 3 + (n + 1).choose 4 := by
    simpa using Nat.choose_succ_succ (n + 1) 3
  have e43 : (n + 3).choose 4 = (n + 2).choose 3 + (n + 2).choose 4 := by
    simpa using Nat.choose_succ_succ (n + 2) 3
  have e44 : (n + 4).choose 4 = (n + 3).choose 3 + (n + 3).choose 4 := by
    simpa using Nat.choose_succ_succ (n + 3) 3
  have e31 : (n + 1).choose 3 = n.choose 2 + n.choose 3 := by
    simpa using Nat.choose_succ_succ n 2
  have e32 : (n + 2).choose 3 = (n + 1).choose 2 + (n + 1).choose 3 := by
    simpa using Nat.choose_succ_succ (n + 1) 2
  have e33 : (n + 3).choose 3 = (n + 2).choose 2 + (n + 2).choose 3 := by
    simpa using Nat.choose_succ_succ (n + 2) 2
  have e21 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := by
    simpa using Nat.choose_succ_succ n 1
  have e22 : (n + 2).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 := by
    simpa using Nat.choose_succ_succ (n + 1) 1
  have e11 : (n + 1).choose 1 = n.choose 0 + n.choose 1 := by
    simpa using Nat.choose_succ_succ n 0
  have e00 : n.choose 0 = 1 := Nat.choose_zero_right n
  omega

lemma choose2_step2 (n : ℕ) : ((n + 2).choose 2) % 2 = (n.choose 2 + 1) % 2 := by
  have e21 : (n + 1).choose 2 = n.choose 1 + n.choose 2 := by
    simpa using Nat.choose_succ_succ n 1
  have e22 : (n + 2).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 := by
    simpa using Nat.choose_succ_succ (n + 1) 1
  have e11 : (n + 1).choose 1 = n.choose 0 + n.choose 1 := by
    simpa using Nat.choose_succ_succ n 0
  have e00 : n.choose 0 = 1 := Nat.choose_zero_right n
  omega

lemma choose4_mod2_aux (q : ℕ) :
    ∀ r : ℕ, r < 4 → ((4 * q + r).choose 4) % 2 = ((4 * q + r) / 4) % 2 := by
  induction q with
  | zero =>
    intro r hr
    simp [Nat.choose_eq_zero_of_lt hr, Nat.div_eq_of_lt hr]
  | succ q ih =>
    intro r hr
    have hdiv : ((4 * q + r) + 4) / 4 = (4 * q + r) / 4 + 1 := by omega
    have heq : 4 * (q + 1) + r = (4 * q + r) + 4 := by ring
    rw [heq, choose4_step4, hdiv]
    have hih := ih r hr
    omega

lemma choose4_mod2 (n : ℕ) : (n.choose 4) % 2 = (n / 4) % 2 := by
  have h := choose4_mod2_aux (n / 4) (n % 4) (Nat.mod_lt n (by norm_num))
  have hn : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  rwa [hn] at h

lemma choose2_mod2_aux (q : ℕ) :
    ∀ r : ℕ, r < 2 → ((2 * q + r).choose 2) % 2 = ((2 * q + r) / 2) % 2 := by
  induction q with
  | zero =>
    intro r hr
    simp [Nat.choose_eq_zero_of_lt hr, Nat.div_eq_of_lt hr]
  | succ q ih =>
    intro r hr
    have hdiv : ((2 * q + r) + 2) / 2 = (2 * q + r) / 2 + 1 := by omega
    have heq : 2 * (q + 1) + r = (2 * q + r) + 2 := by ring
    rw [heq, choose2_step2, hdiv]
    have hih := ih r hr
    omega

lemma choose2_mod2 (n : ℕ) : (n.choose 2) % 2 = (n / 2) % 2 := by
  have h := choose2_mod2_aux (n / 2) (n % 2) (Nat.mod_lt n (by norm_num))
  have hn : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  rwa [hn] at h

lemma choose2_cast_zmod2 (n : ℕ) :
    ((n.choose 2 : ℕ) : ZMod 2) = ((n / 2 : ℕ) : ZMod 2) :=
  (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (choose2_mod2 n)

lemma choose4_cast_zmod2 (n : ℕ) :
    ((n.choose 4 : ℕ) : ZMod 2) = ((n / 4 : ℕ) : ZMod 2) :=
  (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (choose4_mod2 n)

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 from by decide) a
  exact h

noncomputable def linPoly {N : ℕ} (c : Fin N → ZMod 2) : MvPolynomial (Fin N) (ZMod 2) :=
  ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i

noncomputable def powPoly {N : ℕ} (k : ℕ) (c : Fin N → ZMod 2) :
    MvPolynomial (Fin N) (ZMod 2) :=
  ∑ s ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ s, (MvPolynomial.C (c i) * MvPolynomial.X i)

lemma totalDegree_C_mul_X_le {N : ℕ} (a : ZMod 2) (i : Fin N) :
    (MvPolynomial.C a * MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)).totalDegree ≤ 1 := by
  calc (MvPolynomial.C a * MvPolynomial.X i : MvPolynomial (Fin N) (ZMod 2)).totalDegree
      ≤ (MvPolynomial.C a).totalDegree + (MvPolynomial.X i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

lemma linPoly_degree_le {N : ℕ} (c : Fin N → ZMod 2) : (linPoly c).totalDegree ≤ 1 := by
  unfold linPoly
  exact MvPolynomial.totalDegree_finsetSum_le fun i _ => totalDegree_C_mul_X_le (c i) i

lemma powPoly_degree_le {N : ℕ} (k : ℕ) (c : Fin N → ZMod 2) :
    (powPoly k c).totalDegree ≤ k := by
  unfold powPoly
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [Finset.mem_powersetCard] at hs
  calc (∏ i ∈ s, (MvPolynomial.C (c i) * MvPolynomial.X i :
        MvPolynomial (Fin N) (ZMod 2))).totalDegree
      ≤ ∑ i ∈ s, (MvPolynomial.C (c i) * MvPolynomial.X i :
          MvPolynomial (Fin N) (ZMod 2)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd s _
    _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i _ => totalDegree_C_mul_X_le (c i) i
    _ = k := by simp [hs.2]

lemma eval_C_mul_X {N : ℕ} (c x : Fin N → ZMod 2) (i : Fin N) :
    MvPolynomial.eval x (MvPolynomial.C (c i) * MvPolynomial.X i) = c i * x i := by simp

lemma eval_linPoly {N : ℕ} (c x : Fin N → ZMod 2) (hc : ∀ i, c i = 0 ∨ c i = 1) :
    MvPolynomial.eval x (linPoly c)
      = (((Finset.univ.filter fun i => c i ≠ 0 ∧ x i ≠ 0).card : ℕ) : ZMod 2) := by
  have hterm : ∀ i, MvPolynomial.eval x (MvPolynomial.C (c i) * MvPolynomial.X i)
      = if (c i ≠ 0 ∧ x i ≠ 0) then 1 else 0 := by
    intro i
    rw [eval_C_mul_X]
    rcases hc i with h | h <;> rcases zmod2_cases (x i) with h' | h' <;> simp [h, h']
  unfold linPoly
  rw [MvPolynomial.eval_sum]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [← Finset.sum_filter]
  simp

lemma eval_powPoly {N : ℕ} (k : ℕ) (c x : Fin N → ZMod 2) (hc : ∀ i, c i = 0 ∨ c i = 1) :
    MvPolynomial.eval x (powPoly k c)
      = ((((Finset.univ.filter fun i => c i ≠ 0 ∧ x i ≠ 0).card).choose k : ℕ) : ZMod 2) := by
  have hfac : ∀ i, MvPolynomial.eval x (MvPolynomial.C (c i) * MvPolynomial.X i)
      = if (c i ≠ 0 ∧ x i ≠ 0) then 1 else 0 := by
    intro i
    rw [eval_C_mul_X]
    rcases hc i with h | h <;> rcases zmod2_cases (x i) with h' | h' <;> simp [h, h']
  have hterm : ∀ s ∈ Finset.powersetCard k Finset.univ,
      MvPolynomial.eval x (∏ i ∈ s, (MvPolynomial.C (c i) * MvPolynomial.X i))
        = if (s ⊆ Finset.univ.filter fun i => c i ≠ 0 ∧ x i ≠ 0) then 1 else 0 := by
    intro s _
    rw [MvPolynomial.eval_prod, Finset.prod_congr rfl (fun i _ => hfac i)]
    by_cases hsub : s ⊆ Finset.univ.filter fun i => c i ≠ 0 ∧ x i ≠ 0
    · rw [if_pos hsub]
      refine Finset.prod_eq_one fun i hi => ?_
      have hiA := hsub hi
      rw [Finset.mem_filter] at hiA
      exact if_pos hiA.2
    · rw [if_neg hsub]
      obtain ⟨i, hi, hiA⟩ := Finset.not_subset.mp hsub
      refine Finset.prod_eq_zero hi ?_
      rw [if_neg]
      intro hcond
      exact hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcond⟩)
  have hfilter : (Finset.powersetCard k Finset.univ).filter
        (fun s => s ⊆ Finset.univ.filter fun i => c i ≠ 0 ∧ x i ≠ 0)
      = Finset.powersetCard k (Finset.univ.filter fun i => c i ≠ 0 ∧ x i ≠ 0) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Finset.subset_univ s, h.2⟩, h.1⟩⟩
  unfold powPoly
  rw [MvPolynomial.eval_sum, Finset.sum_congr rfl (fun s hs => hterm s hs), ← Finset.sum_filter,
    hfilter]
  simp [Finset.card_powersetCard]

lemma eval_zero_linPoly {N : ℕ} (c : Fin N → ZMod 2) :
    MvPolynomial.eval 0 (linPoly c) = 0 := by
  unfold linPoly
  rw [MvPolynomial.eval_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp

lemma eval_zero_powPoly {N : ℕ} {k : ℕ} (hk : 0 < k) (c : Fin N → ZMod 2) :
    MvPolynomial.eval 0 (powPoly k c) = 0 := by
  unfold powPoly
  rw [MvPolynomial.eval_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_powersetCard] at hs
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (hs.2 ▸ hk)
  rw [MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

lemma sum_bit_eq_card_filter {N : ℕ} (x : Fin N → ZMod 2) (c : Fin N → ZMod 2)
    (b : Fin N → ℕ) (hc : ∀ i, c i ≠ 0 ↔ b i = 1) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    (∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), b i)
      = (Finset.univ.filter fun i => c i ≠ 0 ∧ x i ≠ 0).card := by
  have hfilter : (Finset.univ.filter (fun i => x i ≠ 0)).filter (fun i => b i = 1)
      = Finset.univ.filter (fun i => c i ≠ 0 ∧ x i ≠ 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hc i]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  calc (∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), b i)
      = ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), (if b i = 1 then 1 else 0) :=
        Finset.sum_congr rfl fun i _ => by rcases hb i with h | h <;> simp [h]
    _ = ((Finset.univ.filter (fun i => x i ≠ 0)).filter (fun i => b i = 1)).card := by
        rw [← Finset.sum_filter]
        simp
    _ = (Finset.univ.filter fun i => c i ≠ 0 ∧ x i ≠ 0).card := by rw [hfilter]

def bit0 (a : ZMod 8) : ℕ := a.val % 2
def bit1 (a : ZMod 8) : ℕ := (a.val / 2) % 2
def bit2 (a : ZMod 8) : ℕ := (a.val / 4) % 2

lemma bit0_cases (a : ZMod 8) : bit0 a = 0 ∨ bit0 a = 1 := Nat.mod_two_eq_zero_or_one _
lemma bit1_cases (a : ZMod 8) : bit1 a = 0 ∨ bit1 a = 1 := Nat.mod_two_eq_zero_or_one _
lemma bit2_cases (a : ZMod 8) : bit2 a = 0 ∨ bit2 a = 1 := Nat.mod_two_eq_zero_or_one _

lemma val_decomp (a : ZMod 8) : a.val = bit0 a + 2 * bit1 a + 4 * bit2 a := by
  have h := ZMod.val_lt a
  unfold bit0 bit1 bit2
  omega

noncomputable def bc0 {N r : ℕ} (s : Fin N → Fin r → ZMod 8) (j : Fin r) : Fin N → ZMod 2 :=
  fun i => ((bit0 (s i j) : ℕ) : ZMod 2)
noncomputable def bc1 {N r : ℕ} (s : Fin N → Fin r → ZMod 8) (j : Fin r) : Fin N → ZMod 2 :=
  fun i => ((bit1 (s i j) : ℕ) : ZMod 2)
noncomputable def bc2 {N r : ℕ} (s : Fin N → Fin r → ZMod 8) (j : Fin r) : Fin N → ZMod 2 :=
  fun i => ((bit2 (s i j) : ℕ) : ZMod 2)

lemma bc0_cases {N r : ℕ} (s : Fin N → Fin r → ZMod 8) (j : Fin r) (i : Fin N) :
    bc0 s j i = 0 ∨ bc0 s j i = 1 := by
  unfold bc0
  rcases bit0_cases (s i j) with h | h <;> simp [h]
lemma bc1_cases {N r : ℕ} (s : Fin N → Fin r → ZMod 8) (j : Fin r) (i : Fin N) :
    bc1 s j i = 0 ∨ bc1 s j i = 1 := by
  unfold bc1
  rcases bit1_cases (s i j) with h | h <;> simp [h]
lemma bc2_cases {N r : ℕ} (s : Fin N → Fin r → ZMod 8) (j : Fin r) (i : Fin N) :
    bc2 s j i = 0 ∨ bc2 s j i = 1 := by
  unfold bc2
  rcases bit2_cases (s i j) with h | h <;> simp [h]

lemma bc0_ne_zero_iff {N r : ℕ} (s : Fin N → Fin r → ZMod 8) (j : Fin r) (i : Fin N) :
    bc0 s j i ≠ 0 ↔ bit0 (s i j) = 1 := by
  unfold bc0
  rcases bit0_cases (s i j) with h | h <;> simp [h]
lemma bc1_ne_zero_iff {N r : ℕ} (s : Fin N → Fin r → ZMod 8) (j : Fin r) (i : Fin N) :
    bc1 s j i ≠ 0 ↔ bit1 (s i j) = 1 := by
  unfold bc1
  rcases bit1_cases (s i j) with h | h <;> simp [h]
lemma bc2_ne_zero_iff {N r : ℕ} (s : Fin N → Fin r → ZMod 8) (j : Fin r) (i : Fin N) :
    bc2 s j i ≠ 0 ↔ bit2 (s i j) = 1 := by
  unfold bc2
  rcases bit2_cases (s i j) with h | h <;> simp [h]

noncomputable def eqDeg {r : ℕ} : (Fin r ⊕ Fin r ⊕ Fin r) ⊕ Bool → ℕ
  | Sum.inl (Sum.inl _) => 1
  | Sum.inl (Sum.inr (Sum.inl _)) => 2
  | Sum.inl (Sum.inr (Sum.inr _)) => 4
  | Sum.inr true => 1
  | Sum.inr false => 2

noncomputable def eqPoly {N r : ℕ} (s : Fin N → Fin r → ZMod 8) :
    (Fin r ⊕ Fin r ⊕ Fin r) ⊕ Bool → MvPolynomial (Fin N) (ZMod 2)
  | Sum.inl (Sum.inl j) => linPoly (bc0 s j)
  | Sum.inl (Sum.inr (Sum.inl j)) => powPoly 2 (bc0 s j) + linPoly (bc1 s j)
  | Sum.inl (Sum.inr (Sum.inr j)) => powPoly 4 (bc0 s j) + powPoly 2 (bc1 s j)
      + powPoly 2 (bc0 s j) * linPoly (bc1 s j) + linPoly (bc2 s j)
  | Sum.inr true => linPoly (fun _ => 1)
  | Sum.inr false => powPoly 2 (fun _ => 1)

lemma eqPoly_degree_le {N r : ℕ} (s : Fin N → Fin r → ZMod 8)
    (k : (Fin r ⊕ Fin r ⊕ Fin r) ⊕ Bool) :
    (eqPoly s k).totalDegree ≤ eqDeg k := by
  rcases k with (j | (j | j)) | b
  · show (linPoly (bc0 s j)).totalDegree ≤ 1
    exact linPoly_degree_le _
  · show (powPoly 2 (bc0 s j) + linPoly (bc1 s j)).totalDegree ≤ 2
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    have h1 := powPoly_degree_le 2 (bc0 s j)
    have h2 := linPoly_degree_le (bc1 s j)
    omega
  · show (powPoly 4 (bc0 s j) + powPoly 2 (bc1 s j)
        + powPoly 2 (bc0 s j) * linPoly (bc1 s j) + linPoly (bc2 s j)).totalDegree ≤ 4
    have hmul : (powPoly 2 (bc0 s j) * linPoly (bc1 s j)).totalDegree ≤ 4 := by
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have ha := powPoly_degree_le 2 (bc0 s j)
      have hb := linPoly_degree_le (bc1 s j)
      omega
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    refine max_le_iff.mpr ⟨?_, le_trans (linPoly_degree_le _) (by norm_num)⟩
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    refine max_le_iff.mpr ⟨?_, hmul⟩
    refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
    exact max_le_iff.mpr ⟨powPoly_degree_le 4 _,
      le_trans (powPoly_degree_le 2 _) (by norm_num)⟩
  · cases b
    · show (powPoly 2 (fun _ => 1)).totalDegree ≤ 2
      exact powPoly_degree_le 2 _
    · show (linPoly (fun _ => 1)).totalDegree ≤ (1 : ℕ)
      exact linPoly_degree_le _

lemma eqPoly_eval_zero {N r : ℕ} (s : Fin N → Fin r → ZMod 8)
    (k : (Fin r ⊕ Fin r ⊕ Fin r) ⊕ Bool) :
    MvPolynomial.eval 0 (eqPoly s k) = 0 := by
  have hz2 : ∀ c : Fin N → ZMod 2, MvPolynomial.eval 0 (powPoly 2 c) = 0 :=
    fun c => eval_zero_powPoly (by norm_num) c
  have hz4 : ∀ c : Fin N → ZMod 2, MvPolynomial.eval 0 (powPoly 4 c) = 0 :=
    fun c => eval_zero_powPoly (by norm_num) c
  rcases k with (j | (j | j)) | b
  · show MvPolynomial.eval 0 (linPoly (bc0 s j)) = 0
    exact eval_zero_linPoly _
  · show MvPolynomial.eval 0 (powPoly 2 (bc0 s j) + linPoly (bc1 s j)) = 0
    rw [MvPolynomial.eval_add, hz2, eval_zero_linPoly, add_zero]
  · show MvPolynomial.eval 0 (powPoly 4 (bc0 s j) + powPoly 2 (bc1 s j)
        + powPoly 2 (bc0 s j) * linPoly (bc1 s j) + linPoly (bc2 s j)) = 0
    rw [MvPolynomial.eval_add, MvPolynomial.eval_add, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, hz4, hz2, hz2, eval_zero_linPoly, eval_zero_linPoly]
    simp
  · cases b
    · show MvPolynomial.eval 0 (powPoly 2 (fun _ => 1)) = 0
      exact hz2 _
    · show MvPolynomial.eval 0 (linPoly (fun _ => 1)) = 0
      exact eval_zero_linPoly _

lemma eqDeg_sum {r : ℕ} : (∑ k : (Fin r ⊕ Fin r ⊕ Fin r) ⊕ Bool, eqDeg k) = 7 * r + 3 := by
  simp [Fintype.sum_sum_type, eqDeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

theorem HD4 (r : ℕ) (s : Fin (7 * r + 4) → (Fin r → ZMod 8)) :
    ∃ T : Finset (Fin (7 * r + 4)), T.Nonempty ∧ (∑ i ∈ T, s i) = 0 ∧ 4 ∣ T.card := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_eval_eq_zero (eqPoly s) eqDeg
    (fun k => eqPoly_degree_le s k)
    (by rw [eqDeg_sum]; simp only [Fintype.card_fin]; omega)
    (fun k => eqPoly_eval_zero s k)
  set T : Finset (Fin (7 * r + 4)) := Finset.univ.filter (fun i => x i ≠ 0) with hT
  have hTne : T.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hx0
    funext i
    by_contra he
    have hmem : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩
    rw [hne] at hmem
    simp at hmem
  have hE1 : ∀ j : Fin r, MvPolynomial.eval x (linPoly (bc0 s j)) = 0 :=
    fun j => hx (Sum.inl (Sum.inl j))
  have hE2 : ∀ j : Fin r,
      MvPolynomial.eval x (powPoly 2 (bc0 s j) + linPoly (bc1 s j)) = 0 :=
    fun j => hx (Sum.inl (Sum.inr (Sum.inl j)))
  have hE3 : ∀ j : Fin r, MvPolynomial.eval x (powPoly 4 (bc0 s j) + powPoly 2 (bc1 s j)
      + powPoly 2 (bc0 s j) * linPoly (bc1 s j) + linPoly (bc2 s j)) = 0 :=
    fun j => hx (Sum.inl (Sum.inr (Sum.inr j)))
  have hsz1 : MvPolynomial.eval x (linPoly (fun _ => 1)) = 0 := hx (Sum.inr true)
  have hsz2 : MvPolynomial.eval x (powPoly 2 (fun _ => 1)) = 0 := hx (Sum.inr false)
  have hcoord8 : ∀ j : Fin r, 8 ∣ (∑ i ∈ T, (s i j).val) := by
    intro j
    set S0 := (Finset.univ.filter fun i => bc0 s j i ≠ 0 ∧ x i ≠ 0).card with hS0def
    set S1 := (Finset.univ.filter fun i => bc1 s j i ≠ 0 ∧ x i ≠ 0).card with hS1def
    set S2 := (Finset.univ.filter fun i => bc2 s j i ≠ 0 ∧ x i ≠ 0).card with hS2def
    have e1 := hE1 j
    rw [eval_linPoly _ _ (fun i => bc0_cases s j i), ← hS0def] at e1
    have hdvd0 : 2 ∣ S0 := (ZMod.natCast_eq_zero_iff _ _).mp e1
    have e2 := hE2 j
    rw [MvPolynomial.eval_add, eval_powPoly _ _ _ (fun i => bc0_cases s j i),
      eval_linPoly _ _ (fun i => bc1_cases s j i), ← hS0def, ← hS1def,
      choose2_cast_zmod2] at e2
    have hdvd1 : 2 ∣ (S0 / 2 + S1) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      exact e2
    obtain ⟨q0, hq0⟩ := hdvd0
    obtain ⟨q1, hq1⟩ := hdvd1
    have hhalf : S0 / 2 = q0 := by omega
    rw [hhalf] at hq1
    have hS04 : S0 / 4 = q0 / 2 := by omega
    have e3 := hE3 j
    rw [MvPolynomial.eval_add, MvPolynomial.eval_add, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, eval_powPoly _ _ _ (fun i => bc0_cases s j i),
      eval_powPoly _ _ _ (fun i => bc1_cases s j i),
      eval_powPoly _ _ _ (fun i => bc0_cases s j i),
      eval_linPoly _ _ (fun i => bc1_cases s j i),
      eval_linPoly _ _ (fun i => bc2_cases s j i), ← hS0def, ← hS1def, ← hS2def,
      choose4_cast_zmod2, choose2_cast_zmod2 S1, choose2_cast_zmod2 S0] at e3
    have hdvd3 : 2 ∣ (S0 / 4 + S1 / 2 + (S0 / 2) * S1 + S2) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      exact e3
    rw [hhalf, hS04] at hdvd3
    have hpar : S1 % 2 = q0 % 2 := by omega
    have hprod : (q0 * S1) % 2 = q0 % 2 := by
      calc (q0 * S1) % 2 = (q0 % 2) * (S1 % 2) % 2 := Nat.mul_mod _ _ _
        _ = q0 % 2 := by
            rw [hpar]
            rcases Nat.mod_two_eq_zero_or_one q0 with hb | hb <;> simp [hb]
    have hdvdq : 2 ∣ (q1 + S2) := by omega
    obtain ⟨q2, hq2⟩ := hdvdq
    have hsum0 : (∑ i ∈ T, bit0 (s i j)) = S0 := by
      rw [hS0def, hT]
      exact sum_bit_eq_card_filter x (bc0 s j) (fun i => bit0 (s i j))
        (fun i => bc0_ne_zero_iff s j i) (fun i => bit0_cases _)
    have hsum1 : (∑ i ∈ T, bit1 (s i j)) = S1 := by
      rw [hS1def, hT]
      exact sum_bit_eq_card_filter x (bc1 s j) (fun i => bit1 (s i j))
        (fun i => bc1_ne_zero_iff s j i) (fun i => bit1_cases _)
    have hsum2 : (∑ i ∈ T, bit2 (s i j)) = S2 := by
      rw [hS2def, hT]
      exact sum_bit_eq_card_filter x (bc2 s j) (fun i => bit2 (s i j))
        (fun i => bc2_ne_zero_iff s j i) (fun i => bit2_cases _)
    have hvalsum : (∑ i ∈ T, (s i j).val) = S0 + 2 * S1 + 4 * S2 := by
      calc (∑ i ∈ T, (s i j).val)
          = ∑ i ∈ T, (bit0 (s i j) + 2 * bit1 (s i j) + 4 * bit2 (s i j)) :=
            Finset.sum_congr rfl fun i _ => val_decomp _
        _ = (∑ i ∈ T, bit0 (s i j)) + 2 * (∑ i ∈ T, bit1 (s i j))
            + 4 * (∑ i ∈ T, bit2 (s i j)) := by
            simp [Finset.sum_add_distrib, Finset.mul_sum]
        _ = S0 + 2 * S1 + 4 * S2 := by rw [hsum0, hsum1, hsum2]
    rw [hvalsum]
    exact ⟨q2, by omega⟩
  have hf1 : (Finset.univ.filter fun i => (fun _ => (1 : ZMod 2)) i ≠ 0 ∧ x i ≠ 0)
      = Finset.univ.filter (fun i => x i ≠ 0) := by
    apply Finset.filter_congr
    intro i _
    simp
  rw [eval_linPoly _ _ (fun i => Or.inr rfl), hf1] at hsz1
  have hdvdcard : 2 ∣ T.card := by
    rw [hT]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hsz1
  rw [eval_powPoly _ _ _ (fun i => Or.inr rfl), hf1, choose2_cast_zmod2] at hsz2
  have hdvdcard2 : 2 ∣ T.card / 2 := by
    rw [← hT] at hsz2
    exact (ZMod.natCast_eq_zero_iff _ _).mp hsz2
  have h4dvd : 4 ∣ T.card := by
    obtain ⟨q, hq⟩ := hdvdcard
    obtain ⟨w, hw⟩ := hdvdcard2
    refine ⟨w, ?_⟩
    omega
  have hcoord : ∀ j : Fin r, (∑ i ∈ T, s i j) = 0 := by
    intro j
    calc (∑ i ∈ T, s i j) = ∑ i ∈ T, (((s i j).val : ℕ) : ZMod 8) :=
          Finset.sum_congr rfl fun i _ => (ZMod.natCast_zmod_val (s i j)).symm
      _ = (((∑ i ∈ T, (s i j).val) : ℕ) : ZMod 8) := by rw [Nat.cast_sum]
      _ = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (hcoord8 j)
  refine ⟨T, hTne, ?_, h4dvd⟩
  funext j
  rw [Finset.sum_apply]
  exact hcoord j

/-- Sharp conditional reduction (sorry-free): ASSUMING the refined
Davenport bound `HD4` — every sequence of length `7r+4` in `(ZMod 8)^r`
has a nonempty zero-sum subsequence whose cardinality is divisible by
`4` — core (A) `eight_div_subgraph` follows at the sharp threshold
`7n-4 < m`. Proof: project the incidence vectors to the first `n-1`
coordinates (length `7(n-1)+4 = 7n-3 ≤ m`), take the zero-sum block
`T` there with `4 ∣ |T|`; the last degree is then forced:
`deg_last = 2|T| - ∑_{v<n-1} deg_v ≡ 0 (mod 8)`.
Plain Davenport `davenport 8 r = 7r+1` does NOT suffice for the `-4`:
it yields only the `AFKMulti` threshold `7n < m` (platform
`thm4_i_ii` at `k=8`); the size condition `4 ∣ |T|` is exactly the
extra content. At `r=1`, `HD4` is brute-force true with sharp constant
`11` (see `davenport.md`); for general `r` it is open here. -/
theorem eight_div_subgraph_of_davenport4
    (HD4 : ∀ r : ℕ, ∀ s : Fin (7 * r + 4) → (Fin r → ZMod 8),
      ∃ T : Finset (Fin (7 * r + 4)), T.Nonempty ∧ ∑ i ∈ T, s i = 0 ∧ 4 ∣ T.card) :
    ∀ n m : ℕ, 3 ≤ n → 7 * n - 4 < m → ∀ G : LMG n m, G.HasDivSubgraph 8 := by
  intro n m hn hm G
  classical
  have hmD : 7 * (n - 1) + 4 ≤ m := by omega
  let sedge : Fin m → (Fin n → ZMod 8) := fun e v => if v ∈ G.ends e then 1 else 0
  let sedge' : Fin m → (Fin (n - 1) → ZMod 8) :=
    fun e j => sedge e ⟨j.val, by have hj := j.isLt; omega⟩
  obtain ⟨T0, hT0ne, hT0sum, hT0card⟩ := HD4 (n - 1) (sedge' ∘ Fin.castLE hmD)
  set T : Finset (Fin m) := T0.map ⟨Fin.castLE hmD, Fin.castLE_injective hmD⟩ with hT
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hT0ne
    exact ⟨Fin.castLE hmD x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have hTcard : T.card = T0.card := by rw [hT, Finset.card_map]
  have hTsum' : ∑ i ∈ T, sedge' i = 0 := by
    rw [hT, Finset.sum_map]
    exact hT0sum
  have hcast : ∀ v : Fin n, ((G.deg T v : ℕ) : ZMod 8) = ∑ i ∈ T, sedge i v := by
    intro v
    have hcard : ((G.deg T v : ℕ) : ZMod 8)
        = ∑ i ∈ T.filter (fun e => v ∈ G.ends e), (1 : ZMod 8) := by simp [LMG.deg]
    rw [hcard, ← Finset.sum_filter]
  have hdeg_lt : ∀ v : Fin n, (v : ℕ) < n - 1 → 8 ∣ G.deg T v := by
    intro v hv
    have h1 : (∑ i ∈ T, sedge' i) ⟨v.val, hv⟩ = 0 := by rw [hTsum']; rfl
    rw [Finset.sum_apply] at h1
    have h2 : (∑ i ∈ T, sedge' i ⟨v.val, hv⟩) = ((G.deg T v : ℕ) : ZMod 8) := by
      rw [hcast v]
    rw [h2] at h1
    exact (ZMod.natCast_eq_zero_iff _ 8).mp h1
  have hlast : 8 ∣ G.deg T ⟨n - 1, by omega⟩ := by
    have htot : ∑ v : Fin n, ((G.deg T v : ℕ) : ZMod 8) = ((2 * T.card : ℕ) : ZMod 8) := by
      rw [Finset.sum_congr rfl (fun v _ => hcast v), Finset.sum_comm]
      have h2 : ∀ i ∈ T, ∑ v : Fin n, sedge i v = 2 := by
        intro i _
        obtain ⟨a, b, hab⟩ := Sym2.exists.mp ⟨G.ends i, rfl⟩
        have hne : a ≠ b := by
          intro h
          apply G.loopless i
          rw [hab, h]
          exact Sym2.mk_isDiag_iff.mpr rfl
        show (∑ v : Fin n, if v ∈ G.ends i then (1 : ZMod 8) else 0) = 2
        rw [hab, ← Finset.sum_filter]
        have hfilter : Finset.univ.filter (fun v => v ∈ s(a, b)) = {a, b} := by
          ext v
          simp [Sym2.mem_iff]
        rw [hfilter, Finset.sum_const, Finset.card_pair hne]
        simp
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun v => ((G.deg T v : ℕ) : ZMod 8)) (Finset.mem_univ ⟨n - 1, by omega⟩)
    have herase0 : ∑ v ∈ Finset.univ.erase ⟨n - 1, by omega⟩,
        ((G.deg T v : ℕ) : ZMod 8) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      rw [Finset.mem_erase] at hv
      have hvlt : (v : ℕ) < n - 1 := by
        have h2 : (v : ℕ) ≠ n - 1 := by
          intro hv2
          apply hv.1
          apply Fin.ext
          show (v : ℕ) = n - 1
          exact hv2
        have := v.isLt
        omega
      exact (ZMod.natCast_eq_zero_iff _ 8).mpr (hdeg_lt v hvlt)
    have h2card : ((2 * T.card : ℕ) : ZMod 8) = 0 := by
      obtain ⟨t, ht⟩ := hT0card
      have hcard4 : T.card = 4 * t := by rw [hTcard]; exact ht
      have heq : 2 * T.card = 8 * t := by rw [hcard4]; ring
      rw [heq]
      exact (ZMod.natCast_eq_zero_iff _ 8).mpr ⟨t, rfl⟩
    rw [htot, h2card, herase0, add_zero] at hsplit
    exact (ZMod.natCast_eq_zero_iff _ 8).mp hsplit
  refine ⟨T, hTne, fun v => ?_⟩
  by_cases hv : (v : ℕ) < n - 1
  · exact hdeg_lt v hv
  · have hveq : v = ⟨n - 1, by omega⟩ := by
      apply Fin.ext
      show (v : ℕ) = n - 1
      have := v.isLt
      omega
    rw [hveq]
    exact hlast

/-- OPEN CORE (A): the prime-power formula `f(n,8) = 7n-4`
(Alon-Friedland-Kalai; invoked in Ning §4). Not in Mathlib. -/
theorem eight_div_subgraph : ∀ n m : ℕ, 3 ≤ n → 7 * n - 4 < m →
    ∀ G : LMG n m, G.HasDivSubgraph 8 :=
  eight_div_subgraph_of_davenport4 HD4

/-- OPEN CORE (B): Petersen 2-factorisation for 8-regular loopless
multigraphs (see `Petersen8` in Lemmas.Petersen). Not in Mathlib. -/
theorem petersen8_proved : Petersen8 :=
  petersen8_proof

/-- Component 2, proved assuming (A) and (B): from an 8-divisible
`F`, take the three colour classes `1,2,3`; at each vertex of
`F`-degree `8ℓ` each class has `2ℓ` edges, giving degree `6ℓ`. -/
private lemma second_component_aux
    (hA : ∀ n m : ℕ, 3 ≤ n → 7 * n - 4 < m → ∀ G : LMG n m, G.HasDivSubgraph 8)
    (hB : ∀ {n m : ℕ} (G : LMG n m) (F : Finset (Fin m)),
      (∀ v, 8 ∣ G.deg F v) →
      ∃ c : Fin m → Fin 4, ∀ v k,
        4 * (F.filter (fun e => c e = k ∧ v ∈ G.ends e)).card = G.deg F v) :
    ∀ n m : ℕ, 3 ≤ n → 7 * n - 4 < m → ∀ G : LMG n m, G.HasDivSubgraph 6 := by
  intro n m hn hm G
  obtain ⟨F, hFne, hF8⟩ := hA n m hn hm G
  obtain ⟨c, hc⟩ := hB G F hF8
  refine ⟨F.filter (fun e => c e ≠ 0), ?_, ?_⟩
  · obtain ⟨e0, he0⟩ := hFne
    obtain ⟨a, b, hab⟩ := Sym2.exists.mp
      (⟨G.ends e0, rfl⟩ : ∃ z : Sym2 (Fin n), z = G.ends e0)
    have ha0 : a ∈ G.ends e0 := by
      rw [← hab]; exact Sym2.mem_mk_left a b
    have hdegpos : 0 < G.deg F a :=
      Finset.card_pos.mpr ⟨e0, Finset.mem_filter.mpr ⟨he0, ha0⟩⟩
    obtain ⟨ℓ, hℓ⟩ := hF8 a
    have h1 := hc a 1
    have hpos2 : 0 < (F.filter (fun e => c e = 1 ∧ a ∈ G.ends e)).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos2
    rw [Finset.mem_filter] at he
    exact ⟨e, Finset.mem_filter.mpr ⟨he.1, by rw [he.2.1]; norm_num⟩⟩
  · intro v
    obtain ⟨ℓ, hℓ⟩ := hF8 v
    have h0 := hc v 0
    have hdegF : G.deg F v = (F.filter (fun e => v ∈ G.ends e)).card := rfl
    rw [hdegF] at hℓ h0
    have hpart := Finset.card_filter_add_card_filter_not
      (s := F.filter (fun e => v ∈ G.ends e)) (p := fun e => c e = 0)
    rw [Finset.filter_filter, Finset.filter_filter] at hpart
    have e1 : (F.filter (fun e => v ∈ G.ends e ∧ c e = 0)) =
        (F.filter (fun e => c e = 0 ∧ v ∈ G.ends e)) :=
      Finset.filter_congr (fun e _ => and_comm)
    have e2 : (F.filter (fun e => v ∈ G.ends e ∧ ¬c e = 0)) =
        (F.filter (fun e => c e ≠ 0 ∧ v ∈ G.ends e)) :=
      Finset.filter_congr (fun e _ => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
    rw [e1, e2] at hpart
    refine ⟨ℓ, ?_⟩
    unfold LMG.deg
    simp only [Finset.filter_filter]
    omega

theorem f6_bounds_proved :
    (∀ n : ℕ, 45 ≤ n → ∃ G : LMG n (5 * n + (n - 1) / 44 - 5), ¬ G.HasDivSubgraph 6) ∧
      ∀ n m : ℕ, 3 ≤ n → 7 * n - 4 < m → ∀ G : LMG n m, G.HasDivSubgraph 6 :=
  ⟨first_component,
   second_component_aux eight_div_subgraph
     (fun G F hF => balanced_of_petersen petersen8_proved G F hF)⟩


-- petersen8_proved wired to petersen8_proof (Petersen.lean); eight_div_subgraph remains the sole open core.

theorem f6_bounds :
    (∀ n : ℕ, 45 ≤ n → ∃ G : LMG n (5 * n + (n - 1) / 44 - 5), ¬ G.HasDivSubgraph 6) ∧
      ∀ n m : ℕ, 3 ≤ n → 7 * n - 4 < m → ∀ G : LMG n m, G.HasDivSubgraph 6 :=
  f6_bounds_proved


end Ning2026AFK

theorem solution :
    (∀ n : ℕ, 45 ≤ n → ∃ G : LMG n (5 * n + (n - 1) / 44 - 5), ¬ G.HasDivSubgraph 6) ∧
      ∀ n m : ℕ, 3 ≤ n → 7 * n - 4 < m → ∀ G : LMG n m, G.HasDivSubgraph 6 :=
  Ning2026AFK.f6_bounds_proved
