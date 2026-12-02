-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_diff
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:20:14.134259+00:00
-- url     : https://prove2.me/submissions/6b6ea3c7-24ca-42a4-a08f-fa3f7fbf1c2d

import Definitions.hex_23.hex_42.Def_HodgeComputerFPT_GysinBindAlg_Core
import Theorems.hex_cd.hex_d8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_ext5_alg

set_option autoImplicit false

noncomputable section

namespace FptGysinBindAlg

open HodgeComputer.CechDeRham FptCech

universe u v

private lemma eps5_of_not_injective {y : Fin 5 → Fin 5} (hy : ¬ Function.Injective y) :
    eps5 y = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_of_not_injective hy

private lemma eps5_eq_zero_of_eq {y : Fin 5 → Fin 5} {a b : Fin 5} (hab : a ≠ b) (hy : y a = y b) :
    eps5 y = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_eq_zero_of_eq hab hy

private lemma eps5_comp_perm (y : Fin 5 → Fin 5) (σ : Equiv.Perm (Fin 5)) :
    eps5 (y ∘ σ) = (Equiv.Perm.sign σ : ℤ) * eps5 y :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_comp_perm y σ

private lemma eps5_swap (y : Fin 5 → Fin 5) {a b : Fin 5} (hab : a ≠ b) :
    eps5 (y ∘ Equiv.swap a b) = -eps5 y :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_swap y hab

private lemma eps5_plucker6 {A : Type v} [CommRing A] (u : Fin 5 → A) (a : Fin 6 → Fin 5) :
    ∑ k : Fin 6, (-1 : ℤ) ^ (k : ℕ) • (u (a k) * (eps5 (a ∘ k.succAbove) : A)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, v}.eps5_plucker6 u a

private lemma sumTriplesVal_smul {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (a : A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    a • sumTriplesVal (K := K) c ω = sumTriplesVal (fun p q r => a * c p q r) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumTriplesVal_smul a c ω

private lemma sumTriplesVal_sub {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriplesVal (K := K) c₁ ω - sumTriplesVal c₂ ω =
      sumTriplesVal (fun p q r => c₁ p q r - c₂ p q r) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumTriplesVal_sub c₁ c₂ ω

private lemma sumQuadsVal_smul {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (a : A) (C : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    a • sumQuadsVal (K := K) C ω = sumQuadsVal (fun p q r s => a * C p q r s) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumQuadsVal_smul a C ω

private lemma sumQuadsVal_sub {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (C₁ C₂ : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumQuadsVal (K := K) C₁ ω - sumQuadsVal C₂ ω =
      sumQuadsVal (fun p q r s => C₁ p q r s - C₂ p q r s) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumQuadsVal_sub C₁ C₂ ω

private lemma oneForm_mul_sumPairsVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (u : Fin 5 → A) (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumPairsVal (K := K) c ω =
      sumTriplesVal (fun p q r => u p * c q r - u q * c p r + u r * c p q) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_sumPairsVal u c ω

private lemma oneForm_mul_sumTriplesVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (u : Fin 5 → A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumTriplesVal (K := K) c ω =
      sumQuadsVal (fun p q r s =>
        u p * c q r s - u q * c p r s + u r * c p q s - u s * c p q r) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_sumTriplesVal u c ω

private lemma oneForm_mul_thetaFormVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v u : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvu : ∑ m : Fin 5, v m * u m = 0) (i j : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j =
      u j • phiFormVal v ω i - u i • phiFormVal v ω j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_thetaFormVal hvu i j

private lemma G_smul_phiFormVal_eq {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j : Fin 5) :
    G i • phiFormVal (K := K) v ω j = G j • phiFormVal v ω i :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.G_smul_phiFormVal_eq hvG hGω i j

private lemma G_smul_oneForm_mul_thetaFormVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j r : Fin 5) :
    G r • ((∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j) =
      (G i * c j - G j * c i) • phiFormVal v ω r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.G_smul_oneForm_mul_thetaFormVal hvG hvc hGω i j r

private lemma oneForm_mul_omegaFormVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j r : Fin 5) (R gi gj gr : A)
    (hgi : gi * G i = 1) (hgj : gj * G j = 1) (hgr : gr * G r = 1) :
    (∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) *
        ((-(R * gi * gj)) • thetaFormVal (K := K) v ω i j) =
      (R * c i * gi - R * c j * gj) • (gr • phiFormVal v ω r) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_omegaFormVal hvG hvc hGω i j r R gi gj gr hgi hgj hgr

private lemma oneForm_mul_phiFormVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (v u : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * phiFormVal (K := K) v ω r =
      u r • vol4EVal v ω - (∑ m : Fin 5, v m * u m) • vol4RVal ω r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_phiFormVal v u ω r

private lemma vol4EVal_eq_zero_of_unit {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) :
    vol4EVal (K := K) v ω = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.vol4EVal_eq_zero_of_unit hvG hGω r gr hgr

private lemma oneForm_mul_phiFormVal_eq_zero {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) (s : Fin 5) :
    (∑ m : Fin 5, c m • ExteriorAlgebra.ι A (ω m)) * phiFormVal (K := K) v ω s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_phiFormVal_eq_zero hvG hvc hGω r gr hgr s

private lemma twoForm_mul_thetaFormVal_eq_zero {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G c₁ c₂ : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc₁ : ∑ m : Fin 5, v m * c₁ m = 0)
    (hvc₂ : ∑ m : Fin 5, v m * c₂ m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) (i j : Fin 5) :
    (∑ m : Fin 5, c₁ m • ExteriorAlgebra.ι A (ω m)) *
      (∑ m : Fin 5, c₂ m • ExteriorAlgebra.ι A (ω m)) *
      thetaFormVal (K := K) v ω i j = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.twoForm_mul_thetaFormVal_eq_zero hvG hvc₁ hvc₂ hGω r gr hgr i j

section Ext5DiffProof

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

theorem totDiff_phiFormVal (wt : Fin 5 → ℕ) (z : Fin 5 → A) (r : Fin 5) :
    deRhamTotalDiff K A (phiFormVal (fun m => (wt m : A) * z m)
        (fun s => KaehlerDifferential.D K A (z s)) r) =
      -((∑ m : Fin 5, (wt m : A)) - (wt r : A)) •
        vol4RVal (fun s => KaehlerDifferential.D K A (z s)) r := by
  unfold phiFormVal sumTriplesVal
  rw [map_sum]
  have hterm : ∀ p q s : Fin 5,
      deRhamTotalDiff K A (if p < q ∧ q < s then
          (∑ m : Fin 5, (wt m : A) * z m * (eps5 ![m, r, p, q, s] : A)) •
            (dA (K := K) (z p) * dA (z q) * dA (z s)) else 0) =
      if p < q ∧ q < s then
        (∑ m : Fin 5, ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) • dA (K := K) (z m)) *
          (dA (z p) * dA (z q) * dA (z s)) else 0 := by
    intro p q s
    split_ifs with h
    · rw [deRhamTotalDiff_smul]
      have hdz : deRhamTotalDiff K A (dA (K := K) (z p) * dA (z q) * dA (z s)) = 0 := by
        rw [mul_assoc, dA, deRhamTotalDiff_ι_mul, dA, deRhamTotalDiff_ι_mul,
          ← dA, deRhamTotalDiff_dA, ← dA, deRhamTotalDiff_dA, deRhamTotalDiff_dA]
        simp
      rw [hdz, smul_zero, add_zero]
      congr 1
      have hdsum : ∀ (S : Finset (Fin 5)) (g : Fin 5 → A),
          dA (K := K) (∑ m ∈ S, g m) = ∑ m ∈ S, dA (g m) := fun S g => by
        unfold dA; rw [map_sum, map_sum]
      rw [hdsum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc : dA (K := K) ((wt m : A) * z m * (eps5 ![m, r, p, q, s] : A)) =
          ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) • dA (z m) := by
        have : (wt m : A) * z m * (eps5 ![m, r, p, q, s] : A) =
            algebraMap K A ((wt m : K) * (eps5 ![m, r, p, q, s] : K)) * z m := by
          simp only [map_mul, map_natCast, map_intCast]; ring
        rw [this, dA_mul, dA_algebraMap, smul_zero, add_zero]
        simp only [map_mul, map_natCast, map_intCast]
      exact hc
    · rw [map_zero]
  simp only [map_sum]
  have hrewrite :
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        deRhamTotalDiff K A (if p < q ∧ q < s then
          (∑ m : Fin 5, (wt m : A) * z m * (eps5 ![m, r, p, q, s] : A)) •
            (ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z p)) *
              ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z q)) *
              ExteriorAlgebra.ι A (KaehlerDifferential.D K A (z s))) else 0)) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5,
        if p < q ∧ q < s then
          (∑ m : Fin 5, ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) • dA (K := K) (z m)) *
            (dA (z p) * dA (z q) * dA (z s)) else 0 :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun s _ => hterm p q s
  rw [hrewrite]
  -- Now compare coefficient-by-coefficient on each ordered 4-tuple (a < b < c < d):
  have hcoeff : ∀ (a b c d : Fin 5), a < b → b < c → c < d →
      (wt a : A) * (eps5 ![a, r, b, c, d] : A) -
      (wt b : A) * (eps5 ![b, r, a, c, d] : A) +
      (wt c : A) * (eps5 ![c, r, a, b, d] : A) -
      (wt d : A) * (eps5 ![d, r, a, b, c] : A) =
      -((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * (eps5 ![r, a, b, c, d] : A) := by
    intro a b c d hab hbc hcd
    have h1 : eps5 ![a, r, b, c, d] = -eps5 ![r, a, b, c, d] := by
      have : ![a, r, b, c, d] = ![r, a, b, c, d] ∘ Equiv.swap 0 1 := by
        funext k; fin_cases k <;> rfl
      rw [this, eps5_swap _ (by decide)]
    have h2 : eps5 ![b, r, a, c, d] = eps5 ![r, a, b, c, d] := by
      have : ![b, r, a, c, d] = (![r, a, b, c, d] ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 2 := by
        funext k; fin_cases k <;> rfl
      rw [this, eps5_swap _ (by decide), eps5_swap _ (by decide), neg_neg]
    have h3 : eps5 ![c, r, a, b, d] = -eps5 ![r, a, b, c, d] := by
      have : ![c, r, a, b, d] =
          ((![r, a, b, c, d] ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 3 := by
        funext k; fin_cases k <;> rfl
      rw [this, eps5_swap _ (by decide), eps5_swap _ (by decide), eps5_swap _ (by decide), neg_neg]
    have h4 : eps5 ![d, r, a, b, c] = eps5 ![r, a, b, c, d] := by
      have : ![d, r, a, b, c] =
          (((![r, a, b, c, d] ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 3) ∘
            Equiv.swap 0 4 := by
        funext k; fin_cases k <;> rfl
      rw [this, eps5_swap _ (by decide), eps5_swap _ (by decide),
        eps5_swap _ (by decide), eps5_swap _ (by decide), neg_neg, neg_neg]
    rw [h1, h2, h3, h4]
    by_cases hr : r = a ∨ r = b ∨ r = c ∨ r = d
    · have hzero : eps5 ![r, a, b, c, d] = 0 := by
        rcases hr with rfl | rfl | rfl | rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 1) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl
        · exact eps5_eq_zero_of_eq (a := 0) (b := 4) (by decide) rfl
      simp [hzero]
    · push Not at hr
      rcases hr with ⟨hra, hrb, hrc, hrd⟩
      have hc_not : c ∉ ({d} : Finset (Fin 5)) := by simp [ne_of_lt hcd]
      have hb_not : b ∉ ({c, d} : Finset (Fin 5)) := by
        simp [ne_of_lt hbc, ne_of_lt (lt_trans hbc hcd)]
      have ha_not : a ∉ ({b, c, d} : Finset (Fin 5)) := by
        simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc),
          ne_of_lt (lt_trans (lt_trans hab hbc) hcd)]
      have hr_not : r ∉ ({a, b, c, d} : Finset (Fin 5)) := by simp [hra, hrb, hrc, hrd]
      have huniv : ({r, a, b, c, d} : Finset (Fin 5)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem hr_not, Finset.card_insert_of_notMem ha_not,
          Finset.card_insert_of_notMem hb_not, Finset.card_insert_of_notMem hc_not,
          Finset.card_singleton]
        decide
      have hsum_wt : ∑ m : Fin 5, (wt m : A) =
          (wt r : A) + (wt a : A) + (wt b : A) + (wt c : A) + (wt d : A) := by
        rw [← huniv, Finset.sum_insert hr_not, Finset.sum_insert ha_not,
          Finset.sum_insert hb_not, Finset.sum_insert hc_not, Finset.sum_singleton]
        ring
      rw [hsum_wt]; simp only [Int.cast_neg]; ring
  -- Expand the sum over (p,q,s) and m into the 4-tuple sum (same 4-way reindexing as oneForm_mul_sumTriplesVal):
  have hexp : ∀ p q s : Fin 5,
      (if p < q ∧ q < s then
        (∑ m : Fin 5, ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) • dA (K := K) (z m)) *
          (dA (z p) * dA (z q) * dA (z s)) else 0) =
      ∑ m : Fin 5,
        ((if m < p ∧ p < q ∧ q < s then
            ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) • (dA (K := K) (z m) * dA (z p) * dA (z q) * dA (z s)) else 0) +
        (if p < m ∧ m < q ∧ q < s then
            (-((wt m : A) * (eps5 ![m, r, p, q, s] : A))) • (dA (K := K) (z p) * dA (z m) * dA (z q) * dA (z s)) else 0) +
        (if p < q ∧ q < m ∧ m < s then
            ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) • (dA (K := K) (z p) * dA (z q) * dA (z m) * dA (z s)) else 0) +
        (if p < q ∧ q < s ∧ s < m then
            (-((wt m : A) * (eps5 ![m, r, p, q, s] : A))) • (dA (K := K) (z p) * dA (z q) * dA (z s) * dA (z m)) else 0)) := by
    intro p q s
    by_cases hpqs : p < q ∧ q < s
    · rcases hpqs with ⟨hpq, hqs⟩
      rw [ite_eq_left_iff.mpr (fun h => (h ⟨hpq, hqs⟩).elim), Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_mul_assoc, ← mul_assoc, ← mul_assoc]
      rcases lt_trichotomy m p with hmp | rfl | hpm
      · have h0 : m < p ∧ p < q ∧ q < s := ⟨hmp, hpq, hqs⟩
        have h1 : ¬ (p < m ∧ m < q ∧ q < s) := fun h => lt_asymm hmp h.1
        have h2 : ¬ (p < q ∧ q < m ∧ m < s) := fun h => lt_asymm (lt_trans hmp hpq) h.2.1
        have h3 : ¬ (p < q ∧ q < s ∧ s < m) := fun h =>
          lt_asymm (lt_trans (lt_trans hmp hpq) hqs) h.2.2
        rw [if_pos h0, if_neg h1,
          if_neg h2, if_neg h3,
          add_zero, add_zero, add_zero]
      · have h0 : ¬ (m < m ∧ m < q ∧ q < s) := fun h => lt_irrefl _ h.1
        have h2 : ¬ (m < q ∧ q < m ∧ m < s) := fun h => lt_asymm hpq h.2.1
        have h3 : ¬ (m < q ∧ q < s ∧ s < m) := fun h => lt_asymm (lt_trans hpq hqs) h.2.2
        rw [if_neg h0, if_neg h0,
          if_neg h2, if_neg h3,
          add_zero, add_zero, add_zero, dA_sq, zero_mul, zero_mul, smul_zero]
      · rcases lt_trichotomy m q with hmq | rfl | hqm
        · have h0 : ¬ (m < p ∧ p < q ∧ q < s) := fun h => lt_asymm hpm h.1
          have h1 : p < m ∧ m < q ∧ q < s := ⟨hpm, hmq, hqs⟩
          have h2 : ¬ (p < q ∧ q < m ∧ m < s) := fun h => lt_asymm hmq h.2.1
          have h3 : ¬ (p < q ∧ q < s ∧ s < m) := fun h => lt_asymm (lt_trans hmq hqs) h.2.2
          rw [if_neg h0, if_pos h1,
            if_neg h2, if_neg h3,
            zero_add, add_zero, add_zero,
            dA_anticomm (z m) (z p), neg_mul, neg_mul, smul_neg, neg_smul]
        · have h0 : ¬ (m < p ∧ p < m ∧ m < s) := fun h => lt_asymm hpm h.1
          have h1 : ¬ (p < m ∧ m < m ∧ m < s) := fun h => lt_irrefl _ h.2.1
          have h3 : ¬ (p < m ∧ m < s ∧ s < m) := fun h => lt_asymm hqs h.2.2
          rw [if_neg h0, if_neg h1,
            if_neg h1, if_neg h3,
            add_zero, add_zero, add_zero,
            dA_anticomm (z m) (z p), neg_mul, mul_assoc (dA (K := K) (z p)),
            dA_sq, mul_zero, neg_zero, zero_mul, smul_zero]
        · rcases lt_trichotomy m s with hms | rfl | hsm
          · have h0 : ¬ (m < p ∧ p < q ∧ q < s) := fun h => lt_asymm hpm h.1
            have h1 : ¬ (p < m ∧ m < q ∧ q < s) := fun h => lt_asymm hqm h.2.1
            have h2 : p < q ∧ q < m ∧ m < s := ⟨hpq, hqm, hms⟩
            have h3 : ¬ (p < q ∧ q < s ∧ s < m) := fun h => lt_asymm hms h.2.2
            rw [if_neg h0, if_neg h1,
              if_pos h2, if_neg h3,
              zero_add, zero_add, add_zero,
              dA_anticomm (z m) (z p), neg_mul, mul_assoc (dA (K := K) (z p)),
              dA_anticomm (z m) (z q), mul_neg, neg_neg, ← mul_assoc]
          · have h0 : ¬ (m < p ∧ p < q ∧ q < m) := fun h => lt_asymm hpm h.1
            have h1 : ¬ (p < m ∧ m < q ∧ q < m) := fun h => lt_asymm hqm h.2.1
            have h2 : ¬ (p < q ∧ q < m ∧ m < m) := fun h => lt_irrefl _ h.2.2
            rw [if_neg h0, if_neg h1,
              if_neg h2, if_neg h2,
              add_zero, add_zero, add_zero,
              dA_anticomm (z m) (z p), neg_mul, mul_assoc (dA (K := K) (z p)),
              dA_anticomm (z m) (z q), mul_neg, neg_neg, ← mul_assoc,
              mul_assoc (dA (K := K) (z p) * dA (z q)), dA_sq, mul_zero, smul_zero]
          · have h0 : ¬ (m < p ∧ p < q ∧ q < s) := fun h => lt_asymm hpm h.1
            have h1 : ¬ (p < m ∧ m < q ∧ q < s) := fun h => lt_asymm hqm h.2.1
            have h2 : ¬ (p < q ∧ q < m ∧ m < s) := fun h => lt_asymm hsm h.2.2
            have h3 : p < q ∧ q < s ∧ s < m := ⟨hpq, hqs, hsm⟩
            rw [ite_eq_right_iff.mpr (fun h => (h0 h).elim),
              ite_eq_right_iff.mpr (fun h => (h1 h).elim),
              ite_eq_right_iff.mpr (fun h => (h2 h).elim),
              ite_eq_left_iff.mpr (fun h => (h h3).elim),
              zero_add, zero_add, zero_add,
              dA_anticomm (z m) (z p), neg_mul, mul_assoc (dA (K := K) (z p)),
              dA_anticomm (z m) (z q), mul_neg, neg_neg, ← mul_assoc,
              mul_assoc (dA (K := K) (z p) * dA (z q)),
              dA_anticomm (z m) (z s), mul_neg, ← mul_assoc, smul_neg, neg_smul]
    · rw [ite_eq_right_iff.mpr (fun h => (hpqs h).elim)]
      symm; refine Finset.sum_eq_zero fun m _ => ?_
      have h0 : ¬ (m < p ∧ p < q ∧ q < s) := fun h => hpqs ⟨h.2.1, h.2.2⟩
      have h1 : ¬ (p < m ∧ m < q ∧ q < s) := fun h => hpqs ⟨lt_trans h.1 h.2.1, h.2.2⟩
      have h2 : ¬ (p < q ∧ q < m ∧ m < s) := fun h => hpqs ⟨h.1, lt_trans h.2.1 h.2.2⟩
      have h3 : ¬ (p < q ∧ q < s ∧ s < m) := fun h => hpqs ⟨h.1, h.2.1⟩
      simp [h0, h1, h2, h3]
  simp_rw [hexp, Finset.sum_add_distrib]
  -- Move `m` out to its sorted position in each of the 4 sums:
  have hM1 : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, ∑ m : Fin 5,
        if m < p ∧ p < q ∧ q < s then
          ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) •
            (dA (K := K) (z m) * dA (z p) * dA (z q) * dA (z s)) else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        if a < b ∧ b < c ∧ c < d then
          ((wt a : A) * (eps5 ![a, r, b, c, d] : A)) •
            (dA (K := K) (z a) * dA (z b) * dA (z c) * dA (z d)) else 0 := by
    calc _ = ∑ p : Fin 5, ∑ q : Fin 5, ∑ m : Fin 5, ∑ s : Fin 5, _ :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ p : Fin 5, ∑ m : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, _ :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hM2 : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, ∑ m : Fin 5,
        if p < m ∧ m < q ∧ q < s then
          (-((wt m : A) * (eps5 ![m, r, p, q, s] : A))) •
            (dA (K := K) (z p) * dA (z m) * dA (z q) * dA (z s)) else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        if a < b ∧ b < c ∧ c < d then
          (-((wt b : A) * (eps5 ![b, r, a, c, d] : A))) •
            (dA (K := K) (z a) * dA (z b) * dA (z c) * dA (z d)) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    calc _ = ∑ q : Fin 5, ∑ m : Fin 5, ∑ s : Fin 5, _ :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hM3 : (∑ p : Fin 5, ∑ q : Fin 5, ∑ s : Fin 5, ∑ m : Fin 5,
        if p < q ∧ q < m ∧ m < s then
          ((wt m : A) * (eps5 ![m, r, p, q, s] : A)) •
            (dA (K := K) (z p) * dA (z q) * dA (z m) * dA (z s)) else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        if a < b ∧ b < c ∧ c < d then
          ((wt c : A) * (eps5 ![c, r, a, b, d] : A)) •
            (dA (K := K) (z a) * dA (z b) * dA (z c) * dA (z d)) else 0 := by
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [hM1, hM2, hM3, vol4RVal, sumQuadsVal_smul, sumQuadsVal]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs with h
  · rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
    simpa only [sub_eq_add_neg] using hcoeff a b c d h.1 h.2.1 h.2.2
  · simp

/-- **Closedness of Weight-0 Top Forms (`d(dt ∧ (f g_r) • Φ_r) = 0`):**
For ANY weight-0 function `f` (`df = ft • dt + ∑ fz_s dz_s`, `∑ wt_m z_m fz_m = 0`),
the 4-form `dt ∧ (f * g_r) • Φ_r` is strictly `deRhamTotalDiff`-closed! -/
theorem totDiff_dt_smul_gr_phiFormVal (wt : Fin 5 → ℕ) (z G dGr fz : Fin 5 → A)
    (t f ft gr : A) (r : Fin 5)
    (hvG : ∑ m : Fin 5, (wt m : A) * z m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (hgr : gr * G r = 1)
    (hDGr : KaehlerDifferential.D K A (G r) =
      ∑ s : Fin 5, dGr s • KaehlerDifferential.D K A (z s))
    (heuler_Gr : ∑ m : Fin 5, (wt m : A) * z m * dGr m =
      ((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r)
    (hDf : KaehlerDifferential.D K A f =
      ft • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz s • KaehlerDifferential.D K A (z s))
    (heuler_f : ∑ m : Fin 5, (wt m : A) * z m * fz m = 0) :
    deRhamTotalDiff K A
      (dA (K := K) t *
        ((f * gr) • phiFormVal (fun m => (wt m : A) * z m)
          (fun s => KaehlerDifferential.D K A (z s)) r)) = 0 := by
  let v : Fin 5 → A := fun m => (wt m : A) * z m
  let Dz : Fin 5 → KaehlerDifferential K A := fun s => KaehlerDifferential.D K A (z s)
  let Φ : DeRhamAlg K A := phiFormVal v Dz r
  change deRhamTotalDiff K A (dA (K := K) t * ((f * gr) • Φ)) = 0
  rw [dA, deRhamTotalDiff_ι_mul, deRhamTotalDiff_smul]
  have hdgr : dA (K := K) gr = -(gr ^ 2) • ∑ s : Fin 5, dGr s • dA (K := K) (z s) := by
    have hprod := congrArg (dA (K := K)) hgr
    rw [dA_mul, dA_one] at hprod
    have hDGrA : dA (K := K) (G r) = ∑ s : Fin 5, dGr s • dA (K := K) (z s) := by
      unfold dA; rw [hDGr, map_sum]; exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
    rw [hDGrA] at hprod
    have h1 : G r • dA (K := K) gr = -(gr • ∑ s : Fin 5, dGr s • dA (K := K) (z s)) :=
      eq_neg_of_add_eq_zero_right hprod
    have h2 := congrArg (fun x => gr • x) h1
    rw [smul_smul, hgr, one_smul, smul_neg, smul_smul, ← sq, ← neg_smul] at h2
    exact h2
  have hdfA : dA (K := K) f = ft • dA (K := K) t + ∑ s : Fin 5, fz s • dA (K := K) (z s) := by
    unfold dA; rw [hDf, map_add, map_smul, map_sum]
    congr 1; exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  have hvolE : vol4EVal (K := K) v Dz = 0 := vol4EVal_eq_zero_of_unit hvG hGdz r gr hgr
  have hfzΦ : (∑ s : Fin 5, fz s • dA (K := K) (z s)) * Φ = 0 := by
    change (∑ s : Fin 5, fz s • ExteriorAlgebra.ι A (Dz s)) * phiFormVal v Dz r = 0
    rw [oneForm_mul_phiFormVal, hvolE, heuler_f, smul_zero, zero_smul, sub_zero]
  have hdGrΦ : (∑ s : Fin 5, dGr s • dA (K := K) (z s)) * Φ =
      -(((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r) • vol4RVal Dz r := by
    change (∑ s : Fin 5, dGr s • ExteriorAlgebra.ι A (Dz s)) * phiFormVal v Dz r = _
    rw [oneForm_mul_phiFormVal, hvolE, smul_zero, zero_sub, heuler_Gr, neg_smul]
  have hdΦ : deRhamTotalDiff K A Φ =
      -((∑ m : Fin 5, (wt m : A)) - (wt r : A)) • vol4RVal Dz r :=
    totDiff_phiFormVal wt z r
  have hinner : dA (K := K) (f * gr) * Φ + (f * gr) • deRhamTotalDiff K A Φ =
      (gr * ft) • (dA (K := K) t * Φ) := by
    rw [dA_mul, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hdfA, add_mul,
      hfzΦ, add_zero, Algebra.smul_mul_assoc, smul_smul, hdgr, Algebra.smul_mul_assoc,
      hdGrΦ, hdΦ, smul_smul, smul_smul, smul_smul]
    have hcancel :
        (f * -(gr ^ 2) * -(((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r)) • vol4RVal Dz r +
        (f * gr * -((∑ m : Fin 5, (wt m : A)) - (wt r : A))) • vol4RVal Dz r = 0 := by
      rw [← add_smul]
      have hcoef :
          f * -(gr ^ 2) * -(((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r) +
          f * gr * -((∑ m : Fin 5, (wt m : A)) - (wt r : A)) = 0 := by
        linear_combination f * gr * ((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * hgr
      rw [hcoef, zero_smul]
    calc (f * -(gr ^ 2) * -(((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r)) • vol4RVal Dz r +
          (gr * ft) • (dA (K := K) t * Φ) +
          (f * gr * -((∑ m : Fin 5, (wt m : A)) - (wt r : A))) • vol4RVal Dz r
        = (gr * ft) • (dA (K := K) t * Φ) +
          ((f * -(gr ^ 2) * -(((∑ m : Fin 5, (wt m : A)) - (wt r : A)) * G r)) • vol4RVal Dz r +
            (f * gr * -((∑ m : Fin 5, (wt m : A)) - (wt r : A))) • vol4RVal Dz r) := by abel
      _ = (gr * ft) • (dA (K := K) t * Φ) := by rw [hcancel, add_zero]
  rw [hinner, ← dA, deRhamTotalDiff_dA, zero_mul, zero_sub, Algebra.mul_smul_comm,
    ← mul_assoc, dA_sq, zero_mul, smul_zero, neg_zero]

end Ext5DiffProof

end FptGysinBindAlg

end

universe u v

theorem solution : FptGysinBindAlg.GysinBindAlgExt5DiffBundle.{u, v} where
  totDiff_phiFormVal := FptGysinBindAlg.totDiff_phiFormVal
  totDiff_dt_smul_gr_phiFormVal := FptGysinBindAlg.totDiff_dt_smul_gr_phiFormVal
