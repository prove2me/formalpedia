-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityThreefold_dehom
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:54:25.719907+00:00
-- url     : https://prove2.me/submissions/a5b16316-2cc0-46a2-9a2f-567c56d86ff7

import Definitions.hex_c9.hex_8a.Def_HodgeComputerFPT_PurityThreefold_RamBaseAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section DehomProof

variable {K : Type u} [Field K]

def homog (k : Fin 4) (d : ℕ) (p : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 4) K :=
  ∑ m ∈ p.support,
    MvPolynomial.monomial
      (Finsupp.single k (d - m.sum fun _ e => e) + m.mapDomain k.succAbove)
      (p.coeff m)

lemma fins_sum_mapDomain_succAbove (k : Fin 4) (m : Fin 3 →₀ ℕ) :
    (m.mapDomain k.succAbove).sum (fun _ e => e) = m.sum (fun _ e => e) := by
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

private lemma mapDomain_succAbove_apply (k : Fin 4) (m : Fin 3 →₀ ℕ) (j : Fin 3) :
    m.mapDomain k.succAbove (k.succAbove j) = m j :=
  Finsupp.mapDomain_apply' Set.univ m (fun _ _ => trivial) Fin.succAbove_right_injective.injOn trivial

lemma exp_split_succAbove (k : Fin 4) (n : Fin 4 →₀ ℕ) :
    Finsupp.single k (n k) + (n.comapDomain k.succAbove (Fin.succAbove_right_injective.injOn)).mapDomain
      k.succAbove = n := by
  ext i
  rw [Finsupp.add_apply, Finsupp.single_apply]
  refine Fin.succAboveCases k ?_ (fun j => ?_) i
  · simp only [↓reduceIte]
    rw [Finsupp.mapDomain_of_notMem_range _ k
      (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne k j hj), add_zero]
  · simp only [(Fin.succAbove_ne k j).symm, ↓reduceIte, zero_add,
      mapDomain_succAbove_apply, Finsupp.comapDomain_apply]

lemma fins_sum_eq_add_succAbove (k : Fin 4) (n : Fin 4 →₀ ℕ) :
    n.sum (fun _ e => e) = n k + ∑ j : Fin 3, n (k.succAbove j) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succAbove _ k]

lemma homog_isHomogeneous (k : Fin 4) {d : ℕ} {p : MvPolynomial (Fin 3) K}
    (hd : p.totalDegree ≤ d) : (homog k d p).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  intro n hn
  rw [MvPolynomial.coeff_monomial] at hn
  split_ifs at hn with hnm
  · subst hnm
    have hle : m.sum (fun _ e => e) ≤ d :=
      (Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t.sum fun _ e => e) hm).trans hd
    rw [Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    omega
  · exact (hn rfl).elim

lemma dehomog_monomial_succAbove (k : Fin 4) (e : ℕ) (m : Fin 3 →₀ ℕ) (c : K) :
    dehomog k (MvPolynomial.monomial (Finsupp.single k e + m.mapDomain k.succAbove) c) =
      MvPolynomial.monomial m c := by
  let f : Fin 4 → MvPolynomial (Fin 3) K :=
    Fin.insertNth k (1 : MvPolynomial (Fin 3) K) (fun j : Fin 3 => MvPolynomial.X j)
  rw [dehomog, MvPolynomial.aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  have h1 : (Finsupp.single k e).prod (fun x n => f x ^ n) = 1 := by
    rw [Finsupp.prod_single_index (h := fun x n => f x ^ n) (pow_zero (f k))]
    dsimp only [f]
    rw [Fin.insertNth_apply_same, one_pow]
  have h2 : (m.mapDomain k.succAbove).prod (fun x n => f x ^ n) =
      m.prod (fun j n => (MvPolynomial.X j : MvPolynomial (Fin 3) K) ^ n) := by
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [f]
    rw [Fin.insertNth_apply_succAbove]
  change (MvPolynomial.C c) * ((Finsupp.single k e).prod (fun x n => f x ^ n) *
    (m.mapDomain k.succAbove).prod (fun x n => f x ^ n)) = _
  rw [h1, one_mul, h2, MvPolynomial.monomial_eq]

lemma dehomog_homog (k : Fin 4) {d : ℕ} {p : MvPolynomial (Fin 3) K} :
    dehomog k (homog k d p) = p := by
  classical
  unfold homog
  rw [map_sum]
  have hterm : ∀ m ∈ p.support,
      dehomog k (MvPolynomial.monomial (Finsupp.single k (d - m.sum fun _ e => e) +
        m.mapDomain k.succAbove) (p.coeff m)) = MvPolynomial.monomial m (p.coeff m) :=
    fun m _ => dehomog_monomial_succAbove k _ m (p.coeff m)
  rw [Finset.sum_congr rfl hterm]
  exact p.as_sum.symm

lemma homog_dehomog_of_isHomogeneous (k : Fin 4) {d : ℕ} {F : MvPolynomial (Fin 4) K}
    (hF : F.IsHomogeneous d) : homog k d (dehomog k F) = F := by
  classical
  have hde : ∀ n ∈ F.support,
      dehomog k (MvPolynomial.monomial n (F.coeff n)) =
        MvPolynomial.monomial (n.comapDomain k.succAbove Fin.succAbove_right_injective.injOn)
          (F.coeff n) := fun n _ => by
    have hsplit := exp_split_succAbove k n
    have h0 := dehomog_monomial_succAbove (K := K) k (n k)
      (n.comapDomain k.succAbove Fin.succAbove_right_injective.injOn) (F.coeff n)
    rwa [hsplit] at h0
  have hdeF : dehomog k F =
      ∑ n ∈ F.support, MvPolynomial.monomial
        (n.comapDomain k.succAbove Fin.succAbove_right_injective.injOn) (F.coeff n) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl hde
  have hcoeff : ∀ m : Fin 3 →₀ ℕ,
      (dehomog k F).coeff m =
        if m.sum (fun _ e => e) ≤ d then
          F.coeff (Finsupp.single k (d - m.sum fun _ e => e) + m.mapDomain k.succAbove)
        else 0 := fun m => by
    rw [hdeF, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hle : m.sum (fun _ e => e) ≤ d
    · simp only [hle, ↓reduceIte]
      let n₀ : Fin 4 →₀ ℕ := Finsupp.single k (d - m.sum fun _ e => e) + m.mapDomain k.succAbove
      have huniq : ∀ n ∈ F.support,
          n.comapDomain k.succAbove Fin.succAbove_right_injective.injOn = m ↔ n = n₀ := fun n hn => by
        constructor
        · intro hcom
          have hdeg := hF (MvPolynomial.mem_support_iff.mp hn)
          rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
          have hsum_n : n.sum (fun _ e => e) = d := by
            rw [Finsupp.sum]; exact hdeg
          have hnk : n k = d - m.sum (fun _ e => e) := by
            have h1 := fins_sum_eq_add_succAbove k n
            have h2 : ∑ j : Fin 3, n (k.succAbove j) = m.sum (fun _ e => e) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
              refine Finset.sum_congr rfl fun j _ => ?_
              have := DFunLike.congr_fun hcom j
              simpa [Finsupp.comapDomain_apply] using this
            omega
          rw [← exp_split_succAbove k n, hcom, hnk]
        · rintro rfl
          ext j
          rw [Finsupp.comapDomain_apply]
          simp only [n₀, Finsupp.add_apply, Finsupp.single_eq_of_ne (Fin.succAbove_ne k j),
            zero_add, mapDomain_succAbove_apply]
      rw [Finset.sum_congr rfl fun n hn => by rw [if_congr (huniq n hn) rfl rfl]]
      rw [Finset.sum_ite_eq' F.support n₀]
      by_cases hn₀ : n₀ ∈ F.support
      · simp only [hn₀, ↓reduceIte]; rfl
      · simp only [hn₀, ↓reduceIte]; exact (MvPolynomial.notMem_support_iff.mp hn₀).symm
    · simp only [hle, ↓reduceIte]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hne : n.comapDomain k.succAbove Fin.succAbove_right_injective.injOn ≠ m := by
        intro hcom
        have hdeg := hF (MvPolynomial.mem_support_iff.mp hn)
        rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        have hsum_n : n.sum (fun _ e => e) = d := by rw [Finsupp.sum]; exact hdeg
        have h1 := fins_sum_eq_add_succAbove k n
        have h2 : ∑ j : Fin 3, n (k.succAbove j) = m.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have := DFunLike.congr_fun hcom j
          simpa [Finsupp.comapDomain_apply] using this
        omega
      simp only [hne, ↓reduceIte]
  ext n
  unfold homog
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  let m₀ : Fin 3 →₀ ℕ := n.comapDomain k.succAbove Fin.succAbove_right_injective.injOn
  by_cases hn : n ∈ F.support
  · have hdeg := hF (MvPolynomial.mem_support_iff.mp hn)
    rw [Finsupp.weight_apply, Finsupp.sum] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hsum_n : n.sum (fun _ e => e) = d := by rw [Finsupp.sum]; exact hdeg
    have hm₀_sum : m₀.sum (fun _ e => e) = ∑ j : Fin 3, n (k.succAbove j) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      rfl
    have h1 := fins_sum_eq_add_succAbove k n
    have hm₀_le : m₀.sum (fun _ e => e) ≤ d := by omega
    have hnk : d - m₀.sum (fun _ e => e) = n k := by omega
    have hm₀_eq : Finsupp.single k (d - m₀.sum fun _ e => e) + m₀.mapDomain k.succAbove = n := by
      rw [hnk]; exact exp_split_succAbove k n
    have hm₀_coeff : (dehomog k F).coeff m₀ = F.coeff n := by
      rw [hcoeff m₀]; simp only [hm₀_le, ↓reduceIte, hm₀_eq]
    have hm₀_supp : m₀ ∈ (dehomog k F).support := by
      rw [MvPolynomial.mem_support_iff, hm₀_coeff]
      exact MvPolynomial.mem_support_iff.mp hn
    have huniq : ∀ m ∈ (dehomog k F).support,
        Finsupp.single k (d - m.sum fun _ e => e) + m.mapDomain k.succAbove = n ↔ m = m₀ := fun m _ => by
      constructor
      · intro heq
        ext j
        have := DFunLike.congr_fun heq (k.succAbove j)
        simp only [Finsupp.add_apply, Finsupp.single_apply, (Fin.succAbove_ne k j).symm,
          ↓reduceIte, zero_add, mapDomain_succAbove_apply] at this
        exact this
      · rintro rfl; exact hm₀_eq
    rw [Finset.sum_congr rfl fun m hm => by rw [if_congr (huniq m hm) rfl rfl]]
    rw [Finset.sum_ite_eq' (dehomog k F).support m₀]
    simp only [hm₀_supp, ↓reduceIte, hm₀_coeff]
  · have hF0 : F.coeff n = 0 := MvPolynomial.notMem_support_iff.mp hn
    rw [hF0]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : Finsupp.single k (d - m.sum fun _ e => e) + m.mapDomain k.succAbove ≠ n := by
      intro heq
      have hm_ne : (dehomog k F).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      rw [hcoeff m] at hm_ne
      split_ifs at hm_ne with hle
      · rw [heq, hF0] at hm_ne; exact hm_ne rfl
      · exact hm_ne rfl
    simp only [hne, ↓reduceIte]

lemma prime_mvX (k : Fin 4) : Prime (MvPolynomial.X k : MvPolynomial (Fin 4) K) := by
  refine ⟨MvPolynomial.X_ne_zero k, ?_, fun a b hab => ?_⟩
  · intro hu
    have h0 := hu.map (MvPolynomial.eval (fun _ : Fin 4 => (0 : K)))
    simp at h0
  · let π : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
      MvPolynomial.aeval (fun i => if i = k then 0 else MvPolynomial.X i)
    have hker : ∀ p : MvPolynomial (Fin 4) K, π p = 0 ↔ MvPolynomial.X k ∣ p := fun p => by
      constructor
      · intro hp0
        have hmk : ∀ m ∈ p.support, m k ≠ 0 := fun m hm hk0 => by
          have hcoeff_π : ∀ n : Fin 4 →₀ ℕ,
              (π p).coeff n = if n k = 0 then p.coeff n else 0 := fun n => by
            conv_lhs => rw [p.as_sum]
            rw [map_sum, MvPolynomial.coeff_sum]
            have hmon : ∀ s : Fin 4 →₀ ℕ,
                π (MvPolynomial.monomial s (p.coeff s)) =
                  if s k = 0 then MvPolynomial.monomial s (p.coeff s) else 0 := fun s => by
              dsimp only [π]
              rw [MvPolynomial.aeval_monomial]
              by_cases hsk : s k = 0
              · simp only [hsk, ↓reduceIte]
                have hprod : s.prod (fun i e => (if i = k then (0 : MvPolynomial (Fin 4) K) else MvPolynomial.X i) ^ e) =
                    s.prod (fun i e => (MvPolynomial.X i : MvPolynomial (Fin 4) K) ^ e) := by
                  refine Finset.prod_congr rfl fun i hi => ?_
                  have hik : i ≠ k := fun h => by subst h; exact Finsupp.mem_support_iff.mp hi hsk
                  simp [hik]
                rw [hprod, MvPolynomial.monomial_eq, Algebra.algebraMap_eq_smul_one, MvPolynomial.C_eq_smul_one]
              · simp only [hsk, ↓reduceIte]
                have hmem : k ∈ s.support := Finsupp.mem_support_iff.mpr hsk
                have hprod0 : s.prod (fun i e => (if i = k then (0 : MvPolynomial (Fin 4) K) else MvPolynomial.X i) ^ e) = 0 := by
                  rw [Finsupp.prod, Finset.prod_eq_zero hmem]
                  simp [zero_pow hsk]
                rw [hprod0, mul_zero]
            simp_rw [hmon]
            by_cases hnk : n k = 0
            · simp only [hnk, ↓reduceIte]
              have hterm : ∀ s ∈ p.support,
                  (if s k = 0 then MvPolynomial.monomial s (p.coeff s) else 0).coeff n =
                    if s = n then p.coeff n else 0 := fun s _ => by
                by_cases hsn : s = n
                · subst hsn; simp [hnk, MvPolynomial.coeff_monomial]
                · by_cases hsk : s k = 0 <;> simp [hsn, hsk, MvPolynomial.coeff_monomial]
              rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' p.support n]
              by_cases hns : n ∈ p.support
              · simp [hns]
              · simp [hns, MvPolynomial.notMem_support_iff.mp hns]
            · simp only [hnk, ↓reduceIte]
              refine Finset.sum_eq_zero fun s _ => ?_
              by_cases hsk : s k = 0
              · simp only [hsk, ↓reduceIte, MvPolynomial.coeff_monomial]
                have hsn : s ≠ n := by rintro rfl; exact hnk hsk
                simp only [hsn, ↓reduceIte]
              · simp [hsk]
          have h1 := hcoeff_π m
          rw [hp0] at h1
          simp only [hk0, ↓reduceIte] at h1
          have h0 : (0 : MvPolynomial (Fin 4) K).coeff m = 0 := by simp
          rw [h0] at h1
          exact MvPolynomial.mem_support_iff.mp hm h1.symm
        refine ⟨∑ m ∈ p.support, MvPolynomial.monomial (m - Finsupp.single k 1) (p.coeff m), ?_⟩
        rw [Finset.mul_sum]
        conv_lhs => rw [p.as_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hpos : m k ≠ 0 := hmk m hm
        have hadd : Finsupp.single k 1 + (m - Finsupp.single k 1) = m := by
          ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hik : k = i
          · subst hik; simp only [↓reduceIte]; omega
          · simp [hik]
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hadd]
      · rintro ⟨q, rfl⟩
        rw [map_mul]; simp [π]
    have hab0 : π a * π b = 0 := by rw [← map_mul]; exact (hker _).mpr hab
    rcases mul_eq_zero.mp hab0 with ha | hb
    · exact Or.inl ((hker a).mp ha)
    · exact Or.inr ((hker b).mp hb)

lemma not_X_dvd_homog_totalDegree (k : Fin 4) {p : MvPolynomial (Fin 3) K} (hp : p ≠ 0) :
    ¬(MvPolynomial.X k ∣ homog k p.totalDegree p) := by
  classical
  rintro ⟨q, hq⟩
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (fun t : Fin 3 →₀ ℕ => t.sum fun _ e => e) hne
  have hm_deg : m.sum (fun _ e => e) = p.totalDegree := by
    refine le_antisymm (Finset.le_sup (f := fun t : Fin 3 →₀ ℕ => t.sum fun _ e => e) hm) ?_
    exact Finset.sup_le fun t ht => hmax t ht
  let n : Fin 4 →₀ ℕ := m.mapDomain k.succAbove
  have hnk : n k = 0 :=
    Finsupp.mapDomain_of_notMem_range m k (by rintro ⟨j, hj⟩; exact Fin.succAbove_ne k j hj)
  have hq_coeff : (MvPolynomial.X k * q).coeff n = 0 := by
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
    have hnot : ¬(Finsupp.single k 1 ≤ n) := by
      intro hle; have h1 := hle k; simp [hnk] at h1
    simp only [hnot, ↓reduceIte]
  have hhom_coeff : (homog k p.totalDegree p).coeff n = p.coeff m := by
    unfold homog
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    have huniq : ∀ t ∈ p.support,
        Finsupp.single k (p.totalDegree - t.sum fun _ e => e) + t.mapDomain k.succAbove = n ↔ t = m :=
      fun t _ => by
      constructor
      · intro heq
        ext j
        have := DFunLike.congr_fun heq (k.succAbove j)
        simp only [n, Finsupp.add_apply, Finsupp.single_apply, (Fin.succAbove_ne k j).symm,
          ↓reduceIte, zero_add, mapDomain_succAbove_apply] at this
        exact this
      · rintro rfl; simp [n, hm_deg]
    rw [Finset.sum_congr rfl fun t ht => by rw [if_congr (huniq t ht) rfl rfl]]
    rw [Finset.sum_ite_eq' p.support m]; simp only [hm, ↓reduceIte]
  rw [hq, hq_coeff] at hhom_coeff
  exact MvPolynomial.mem_support_iff.mp hm hhom_coeff.symm

/-- **Dehomogenization preserves relative primality** for homogeneous polynomials `F, G`. -/
theorem isRelPrime_dehomog {F G : MvPolynomial (Fin 4) K} {dF dG : ℕ}
    (hF : F.IsHomogeneous dF) (hG : G.IsHomogeneous dG) (hFG : IsRelPrime F G) (k : Fin 4) :
    IsRelPrime (dehomog k F) (dehomog k G) := by
  intro d hdF hdG
  by_cases hd0 : d = 0
  · subst hd0
    have hF0 : F = 0 := by
      rw [← homog_dehomog_of_isHomogeneous k hF, zero_dvd_iff.mp hdF]
      simp [homog]
    have hG0 : G = 0 := by
      rw [← homog_dehomog_of_isHomogeneous k hG, zero_dvd_iff.mp hdG]
      simp [homog]
    rw [hF0, hG0] at hFG
    simpa using (hFG dvd_rfl dvd_rfl).map (dehomog k).toRingHom
  obtain ⟨q₁, hq₁⟩ := hdF
  obtain ⟨q₂, hq₂⟩ := hdG
  let e := d.totalDegree
  let e₁ := q₁.totalDegree
  let e₂ := q₂.totalDegree
  have hrelF : MvPolynomial.X k ^ (e + e₁) * F =
      MvPolynomial.X k ^ dF * (homog k e d * homog k e₁ q₁) := by
    have hL : (MvPolynomial.X k ^ (e + e₁) * F).IsHomogeneous (e + e₁ + dF) := by
      simpa using ((MvPolynomial.isHomogeneous_X K k).pow (e + e₁)).mul hF
    have hR : (MvPolynomial.X k ^ dF * (homog k e d * homog k e₁ q₁)).IsHomogeneous (e + e₁ + dF) := by
      have h : (MvPolynomial.X k ^ dF * (homog k e d * homog k e₁ q₁)).IsHomogeneous
          (1 * dF + (e + e₁)) :=
        ((MvPolynomial.isHomogeneous_X K k).pow dF).mul
          ((homog_isHomogeneous (p := d) k le_rfl).mul (homog_isHomogeneous (p := q₁) k le_rfl))
      rwa [one_mul, add_comm dF (e + e₁)] at h
    rw [← homog_dehomog_of_isHomogeneous k hL, ← homog_dehomog_of_isHomogeneous k hR]
    congr 1
    simp only [map_mul, map_pow, dehomog_X_self, one_pow, one_mul, dehomog_homog, hq₁]
  have hrelG : MvPolynomial.X k ^ (e + e₂) * G =
      MvPolynomial.X k ^ dG * (homog k e d * homog k e₂ q₂) := by
    have hL : (MvPolynomial.X k ^ (e + e₂) * G).IsHomogeneous (e + e₂ + dG) := by
      simpa using ((MvPolynomial.isHomogeneous_X K k).pow (e + e₂)).mul hG
    have hR : (MvPolynomial.X k ^ dG * (homog k e d * homog k e₂ q₂)).IsHomogeneous (e + e₂ + dG) := by
      have h : (MvPolynomial.X k ^ dG * (homog k e d * homog k e₂ q₂)).IsHomogeneous
          (1 * dG + (e + e₂)) :=
        ((MvPolynomial.isHomogeneous_X K k).pow dG).mul
          ((homog_isHomogeneous (p := d) k le_rfl).mul (homog_isHomogeneous (p := q₂) k le_rfl))
      rwa [one_mul, add_comm dG (e + e₂)] at h
    rw [← homog_dehomog_of_isHomogeneous k hL, ← homog_dehomog_of_isHomogeneous k hR]
    congr 1
    simp only [map_mul, map_pow, dehomog_X_self, one_pow, one_mul, dehomog_homog, hq₂]
  have hrel_Xk : IsRelPrime (homog k e d) (MvPolynomial.X k) :=
    (isRelPrime_of_prime_not_dvd (prime_mvX k) (not_X_dvd_homog_totalDegree k hd0)).symm
  have hdvdF : homog k e d ∣ F :=
    (hrel_Xk.pow_right (n := e + e₁)).dvd_of_dvd_mul_left
      ⟨MvPolynomial.X k ^ dF * homog k e₁ q₁, by rw [hrelF]; ring⟩
  have hdvdG : homog k e d ∣ G :=
    (hrel_Xk.pow_right (n := e + e₂)).dvd_of_dvd_mul_left
      ⟨MvPolynomial.X k ^ dG * homog k e₂ q₂, by rw [hrelG]; ring⟩
  have hu := (hFG hdvdF hdvdG).map (dehomog k).toRingHom
  rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dehomog_homog] at hu

/-- Euler's homogeneous function identity: `∑ i, X i * ∂_i P = d • P`. -/
lemma euler_homog {n d : ℕ} {P : MvPolynomial (Fin n) K} (hP : P.IsHomogeneous d) :
    ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i P = d • P := by
  classical
  conv_lhs => arg 2; ext i; rw [P.as_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [P.as_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg := hP (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  simp_rw [MvPolynomial.X_mul_pderiv_monomial]
  rw [← Finset.sum_smul, hdeg]

/-- Partial derivatives commute with dehomogenization on the non-`k` variables. -/
lemma pderiv_dehomog (k : Fin 4) (j : Fin 3) (P : MvPolynomial (Fin 4) K) :
    MvPolynomial.pderiv j (dehomog k P) = dehomog k (MvPolynomial.pderiv (k.succAbove j) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.pderiv_mul, map_add, hp]
    refine Fin.succAboveCases k ?_ (fun l => ?_) i
    · simp [(Fin.succAbove_ne k j).symm]
    · simp only [dehomog_X_succAbove, MvPolynomial.pderiv_X, Pi.single_apply,
        Fin.succAbove_right_injective.eq_iff]
      split_ifs <;> simp

/-- Smoothness of a homogeneous sextic `H` implies `1 ∈ (u, ∂₀ H_k, ∂₁ H_k, ∂₂ H_k)` in the
`k`-th affine chart `CyclicAffine3 K (mvPoly3Equiv K (dehomog k H))`. -/
lemma smooth_dehomog_cyclicAffine3 {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) (k : Fin 4) :
    let Hk := dehomog k H
    (1 : CyclicAffine3 K (mvPoly3Equiv K Hk)) ∈
      Ideal.span (Set.range
        ![CyclicAffine3.uGen (K := K) (h := mvPoly3Equiv K Hk),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 0 Hk)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 1 Hk)),
          CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 2 Hk))]) := by
  dsimp only
  let Hk := dehomog k H
  let C := CyclicAffine3 K (mvPoly3Equiv K Hk)
  let I : Ideal C := Ideal.span (Set.range
    ![CyclicAffine3.uGen (K := K) (h := mvPoly3Equiv K Hk),
      CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 0 Hk)),
      CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 1 Hk)),
      CyclicAffine3.ofBase (mvPoly3Equiv K (MvPolynomial.pderiv 2 Hk))])
  obtain ⟨N, hN⟩ := hSmooth k
  rw [Ideal.mem_span_range_iff_exists_fun] at hN
  obtain ⟨A, hA⟩ := hN
  have h1_de : ∑ i : Fin 4, dehomog k (A i) * dehomog k (MvPolynomial.pderiv i H) = 1 := by
    have h0 := congrArg (dehomog k) hA
    simpa only [map_sum, map_mul, map_pow, dehomog_X_self, one_pow] using h0
  have heuler_de : dehomog k (MvPolynomial.pderiv k H) =
      (6 : ℕ) • Hk - ∑ j : Fin 3, MvPolynomial.X j * MvPolynomial.pderiv j Hk := by
    have h0 := congrArg (dehomog k) (euler_homog hH)
    rw [Fin.sum_univ_succAbove _ k, map_add, map_mul, dehomog_X_self, one_mul, map_sum, map_nsmul] at h0
    have hsum : ∑ j : Fin 3, dehomog k (MvPolynomial.X (k.succAbove j) *
          MvPolynomial.pderiv (k.succAbove j) H) =
        ∑ j : Fin 3, MvPolynomial.X j * MvPolynomial.pderiv j Hk := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, dehomog_X_succAbove, ← pderiv_dehomog]
    rw [hsum] at h0
    exact eq_sub_of_add_eq h0
  let φ : MvPolynomial (Fin 3) K →ₐ[K] C := CyclicAffine3.ofBase.comp (mvPoly3Equiv K).toAlgHom
  have hHk_mem : φ Hk ∈ I := by
    have hcube : φ Hk = -(CyclicAffine3.uGen (K := K) (h := mvPoly3Equiv K Hk)) ^ 3 := by
      change CyclicAffine3.ofBase (mvPoly3Equiv K Hk) = _
      rw [CyclicAffine3.uGen_cube, neg_neg]
    rw [hcube]
    exact I.neg_mem (I.pow_mem_of_mem (Ideal.subset_span ⟨0, rfl⟩) 3 (by norm_num))
  have hpj_mem : ∀ j : Fin 3, φ (MvPolynomial.pderiv j Hk) ∈ I := fun j => by
    fin_cases j
    · exact Ideal.subset_span ⟨1, rfl⟩
    · exact Ideal.subset_span ⟨2, rfl⟩
    · exact Ideal.subset_span ⟨3, rfl⟩
  have hpk_mem : φ (dehomog k (MvPolynomial.pderiv k H)) ∈ I := by
    rw [heuler_de, map_sub, map_nsmul, map_sum]
    exact I.sub_mem (I.nsmul_mem hHk_mem 6)
      (I.sum_mem fun j _ => by rw [map_mul]; exact I.mul_mem_left _ (hpj_mem j))
  have h1_C : (1 : C) = ∑ i : Fin 4, φ (dehomog k (A i)) * φ (dehomog k (MvPolynomial.pderiv i H)) := by
    have h0 := congrArg φ h1_de
    simpa only [map_sum, map_mul, map_one] using h0.symm
  rw [h1_C, Fin.sum_univ_succAbove _ k]
  exact I.add_mem (I.mul_mem_left _ hpk_mem)
    (I.sum_mem fun j _ => I.mul_mem_left _ (by rw [← pderiv_dehomog]; exact hpj_mem j))

end DehomProof

end FptCech

end

universe u

theorem solution : FptCech.PurityThreefoldDehomBundle.{u} where
  isRelPrime_dehomog := FptCech.isRelPrime_dehomog
  smooth_dehomog_cyclicAffine3 := FptCech.smooth_dehomog_cyclicAffine3
