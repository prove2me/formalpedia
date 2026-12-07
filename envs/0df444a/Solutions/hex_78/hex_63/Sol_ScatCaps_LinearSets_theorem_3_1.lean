-- Prove2me | solution 1 for ScatCaps.LinearSets.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T12:21:46.100543+00:00
-- url     : https://prove2.me/submissions/23d85cc3-041a-444c-868b-9bcb0f1f0481

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model

set_option autoImplicit false

namespace SC31
open ScatCaps.LinearSets

theorem main (K V : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Fq : Subfield K) (q t r m : ℕ)
    (hq : Nat.card Fq = q) (hK : Fintype.card K = q ^ t)
    (hr : Module.finrank K V = r) (hm : 0 < m)
    (Vi : Fin m → Submodule K V) (hV : DirectSum.IsInternal Vi)
    (s : Fin m → ℕ)
    (hs : ∀ i, Module.finrank K (Vi i) = s i ∧ 2 ≤ s i)
    (Ui : Fin m → Set V)
    (hUi : ∀ i, Ui i ⊆ (Vi i : Set V) ∧
      IsFqSubspace Fq (Ui i) ∧ IsScattered Fq (⊤ : Subfield K) (Ui i)) :
    (IsFqSubspace Fq (directSumSet m Ui) ∧
      IsScattered Fq (⊤ : Subfield K) (directSumSet m Ui)) ∧
    (2 ≤ t →
      ((Nat.card (directSumSet m Ui)) ^ 2 = q ^ (r * t) ↔
        ∀ i, (Nat.card (Ui i)) ^ 2 = q ^ (s i * t))) := by
  classical
  have hind := hV.submodule_iSupIndep
  have huniq : ∀ a b : Fin m → V, (∀ i, a i ∈ Vi i) → (∀ i, b i ∈ Vi i) →
      ∑ i, a i = ∑ i, b i → a = b := by
    intro a b ha hb hab
    have := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero Vi).1 hind Finset.univ
      (fun i => a i - b i) (fun i _ => Submodule.sub_mem _ (ha i) (hb i))
      (by rw [Finset.sum_sub_distrib, hab, sub_self])
    funext i
    exact sub_eq_zero.1 (this i (Finset.mem_univ i))
  have hsub : ∀ i, ∀ u ∈ Ui i, u ∈ Vi i := fun i u hu => (hUi i).1 hu
  have hzero : ∀ i, (0 : V) ∈ Ui i := fun i => (hUi i).2.1.1
  have hadd : ∀ i, ∀ u v : V, u ∈ Ui i → v ∈ Ui i → u + v ∈ Ui i := fun i => (hUi i).2.1.2.1
  have hsmul : ∀ i, ∀ (a : Fq) (u : V), u ∈ Ui i → ((a : K) • u) ∈ Ui i :=
    fun i => (hUi i).2.1.2.2
  have hneg : ∀ i, ∀ u ∈ Ui i, -u ∈ Ui i := fun i u hu => by
    have := hsmul i (-1) u hu
    simpa using this
  refine ⟨⟨⟨⟨0, fun i => hzero i, by simp⟩, ?_, ?_⟩, ?_⟩, ?_⟩
  · rintro _ _ ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩
    exact ⟨u + u', fun i => hadd i _ _ (hu i) (hu' i), by rw [← Finset.sum_add_distrib]; rfl⟩
  · rintro a _ ⟨u, hu, rfl⟩
    exact ⟨fun i => (a : K) • u i, fun i => hsmul i a _ (hu i), by rw [Finset.smul_sum]⟩
  · rintro _ ⟨u, hu, rfl⟩ hne c ⟨u', hu', heq⟩
    rw [Finset.smul_sum] at heq
    have hcomp := huniq (fun i => (c : K) • u i) u'
      (fun i => Submodule.smul_mem _ _ (hsub i _ (hu i))) (fun i => hsub i _ (hu' i)) heq
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hne
      simp [hc]
    have hci : (c : K) • u i ∈ Ui i := by
      rw [show (c : K) • u i = u' i from congrFun hcomp i]
      exact hu' i
    exact (hUi i).2.2 (u i) (hu i) hi c hci
  · intro ht
    haveI : Finite V := Module.finite_of_finite K
    have hq2 : 2 ≤ q := by
      rw [← hq]
      haveI : Fintype Fq := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have hVcard : Nat.card V = q ^ (r * t) := by
      rw [Module.natCard_eq_pow_finrank (K := K), hr, Nat.card_eq_fintype_card, hK, ← pow_mul,
        mul_comm]
    have hVi : ∀ i, Nat.card (Vi i) = q ^ (s i * t) := by
      intro i
      rw [Module.natCard_eq_pow_finrank (K := K), (hs i).1, Nat.card_eq_fintype_card, hK,
        ← pow_mul, mul_comm]
    have hprodV : Nat.card V = ∏ i, Nat.card (Vi i) := by
      rw [← Nat.card_eq_of_bijective _ hV,
        show Nat.card (DirectSum (Fin m) fun i => ↥(Vi i)) = Nat.card ((i : Fin m) → ↥(Vi i)) from
          Nat.card_congr DFinsupp.equivFunOnFintype, Nat.card_pi]
    -- cardinality of the direct sum set
    let g : ((i : Fin m) → ↥(Ui i)) → V := fun u => ∑ i, (u i : V)
    have hg : Function.Injective g := by
      intro u u' h
      have := huniq (fun i => (u i : V)) (fun i => (u' i : V)) (fun i => hsub i _ (u i).2)
        (fun i => hsub i _ (u' i).2) h
      funext i
      exact Subtype.ext (congrFun this i)
    have hrange : Set.range g = directSumSet m Ui := by
      ext w
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨fun i => (u i : V), fun i => (u i).2, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨fun i => ⟨u i, hu i⟩, rfl⟩
    have hUcard : Nat.card (directSumSet m Ui) = ∏ i, Nat.card (Ui i) := by
      rw [← hrange, Nat.card_range_of_injective hg, Nat.card_pi]
    -- the scattered bound
    obtain ⟨lam, hlam⟩ : ∃ lam : K, lam ∉ Fq := by
      by_contra hc
      push_neg at hc
      have h1 : Nat.card K ≤ Nat.card Fq :=
        Nat.card_le_card_of_injective (fun x : K => (⟨x, hc x⟩ : Fq))
          (fun x y h => congrArg Subtype.val h)
      rw [Nat.card_eq_fintype_card, hK, hq] at h1
      have : q ^ 2 ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht
      nlinarith
    have hbound : ∀ i, Nat.card (Ui i) ^ 2 ≤ Nat.card (Vi i) := by
      intro i
      let φ : ↥(Ui i) × ↥(Ui i) → ↥(Vi i) := fun ab =>
        ⟨(ab.1 : V) + lam • (ab.2 : V),
          Submodule.add_mem _ (hsub i _ ab.1.2) (Submodule.smul_mem _ _ (hsub i _ ab.2.2))⟩
      have hφ : Function.Injective φ := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ h
        have h1 : (a : V) + lam • (b : V) = (a' : V) + lam • (b' : V) := congrArg Subtype.val h
        have hbb : (b : V) = b' := by
          by_contra hne
          have hne' : (b' : V) - b ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
          have hmem : (b' : V) - b ∈ Ui i := by
            rw [sub_eq_add_neg]; exact hadd i _ _ b'.2 (hneg i _ b.2)
          have hl : ((⟨lam, Subfield.mem_top lam⟩ : (⊤ : Subfield K)) : K) • ((b' : V) - b) ∈ Ui i := by
            have : lam • ((b' : V) - b) = (a : V) + -(a' : V) := by
              have h2 : lam • (b' : V) = (a : V) + lam • (b : V) - a' := by rw [h1]; abel
              rw [smul_sub, h2]; abel
            show lam • ((b' : V) - b) ∈ Ui i
            rw [this]; exact hadd i _ _ a.2 (hneg i _ a'.2)
          exact hlam ((hUi i).2.2 _ hmem hne' _ hl)
        have haa : (a : V) = a' := by rw [hbb] at h1; exact add_right_cancel h1
        exact Prod.ext (Subtype.ext haa) (Subtype.ext hbb)
      have := Nat.card_le_card_of_injective φ hφ
      rw [Nat.card_prod] at this
      rw [sq]; exact this
    have hpos : ∀ i, 0 < Nat.card (Ui i) ^ 2 := by
      intro i
      haveI : Finite (Ui i) := Set.toFinite _
      have : 0 < Nat.card (Ui i) := Nat.card_pos_iff.2 ⟨⟨0, hzero i⟩, inferInstance⟩
      positivity
    rw [hUcard, ← Finset.prod_pow, ← hVcard, hprodV]
    constructor
    · intro hEq i
      rw [← hVi i]
      by_contra hne
      have hlt : ∏ j, Nat.card (Ui j) ^ 2 < ∏ j, Nat.card (Vi j) :=
        Finset.prod_lt_prod (fun j _ => hpos j) (fun j _ => hbound j)
          ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hbound i) hne⟩
      omega
    · intro hall
      exact Finset.prod_congr rfl (fun i _ => by rw [hall i, hVi i])

end SC31

open ScatCaps.LinearSets in
theorem solution (K V : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Fq : Subfield K) (q t r m : ℕ)
    (hq : Nat.card Fq = q) (hK : Fintype.card K = q ^ t)
    (hr : Module.finrank K V = r) (hm : 0 < m)
    (Vi : Fin m → Submodule K V) (hV : DirectSum.IsInternal Vi)
    (s : Fin m → ℕ)
    (hs : ∀ i, Module.finrank K (Vi i) = s i ∧ 2 ≤ s i)
    (Ui : Fin m → Set V)
    (hUi : ∀ i, Ui i ⊆ (Vi i : Set V) ∧
      IsFqSubspace Fq (Ui i) ∧ IsScattered Fq (⊤ : Subfield K) (Ui i)) :
    (IsFqSubspace Fq (directSumSet m Ui) ∧
      IsScattered Fq (⊤ : Subfield K) (directSumSet m Ui)) ∧
    (2 ≤ t →
      ((Nat.card (directSumSet m Ui)) ^ 2 = q ^ (r * t) ↔
        ∀ i, (Nat.card (Ui i)) ^ 2 = q ^ (s i * t))) :=
  SC31.main K V Fq q t r m hq hK hr hm Vi hV s hs Ui hUi

#print axioms solution
