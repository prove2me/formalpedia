-- Prove2me | solution 1 for QAdviceGoodCodes.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:33:23.513656+00:00
-- url     : https://prove2.me/submissions/d532019d-767b-42e2-a79a-b23e1b39607b

import Mathlib
import Definitions.hex_96.hex_1f.Def_QAdviceGoodCodes_Codes

set_option autoImplicit false

open Polynomial

open QAdviceGoodCodes

namespace P2M_9a1f61fd

/-- Truncated Taylor expansion: `(X - r)^m` divides `p - ∑_{k<m} p^{(k)}(r) (X - r)^k`. -/
theorem taylor_trunc_dvd {F : Type} [Field F] (p : F[X]) (r : F) (m : ℕ) :
    (X - C r) ^ m ∣ p - ∑ k ∈ Finset.range m, C ((hasseDeriv k p).eval r) * (X - C r) ^ k := by
  have hD : X ^ m ∣ taylor r p - ∑ k ∈ Finset.range m, C ((taylor r p).coeff k) * X ^ k := by
    rw [X_pow_dvd_iff]
    intro d hd
    simp [hd]
  obtain ⟨c, hc⟩ := hD
  refine ⟨taylor (-r) c, ?_⟩
  have h3 := congrArg (taylor (-r)) hc
  simp only [map_sub, map_sum, taylor_mul, taylor_pow, taylor_X, taylor_C, taylor_taylor,
    neg_add_cancel, taylor_zero, taylor_coeff] at h3
  simpa [sub_eq_add_neg] using h3

theorem hermMu_natDegree_le {F : Type} [Field F] {n : ℕ} (s : ℕ) (α : Fin n → F) (i : Fin n) :
    (hermMu s α i).natDegree ≤ (n - 1) * s := by
  unfold hermMu
  calc (∏ i' ∈ Finset.univ.erase i, (X - C (α i')) ^ s).natDegree
      ≤ ∑ i' ∈ Finset.univ.erase i, ((X - C (α i')) ^ s).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ i' ∈ Finset.univ.erase i, s := by
        apply Finset.sum_le_sum
        intro i' _
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    _ = (n - 1) * s := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]

theorem hermA_natDegree_le {F : Type} [Field F] {n : ℕ} (s : ℕ) (α : Fin n → F)
    (η : Fin n → F[X]) (i : Fin n) (j : ℕ) (hj : j < s) :
    (hermA s α η i j).natDegree ≤ s * n - 1 := by
  unfold hermA
  have h1 := hermMu_natDegree_le s α i
  have h2 : ((X - C (α i)) ^ j).natDegree ≤ j := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have h3 : (∑ t ∈ Finset.range (s - j),
      C ((hasseDeriv t (η i)).eval (α i)) * (X - C (α i)) ^ t).natDegree ≤ s - j - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro t ht
    rw [Finset.mem_range] at ht
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    omega
  refine natDegree_mul_le.trans ((add_le_add (natDegree_mul_le.trans (add_le_add h1 h2)) h3).trans ?_)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have e : s * (m + 1) = m * s + s := by ring
  rw [e, Nat.add_sub_cancel]
  omega

theorem hermA_mul_C_mem {F : Type} [Field F] {n : ℕ} (s : ℕ) (α : Fin n → F)
    (η : Fin n → F[X]) (i : Fin n) (j : ℕ) (hj : j < s) (a : F) :
    hermA s α η i j * C a ∈ degreeLT F (s * n) := by
  rw [mem_degreeLT]
  have h := (natDegree_mul_C_le (hermA s α η i j) a).trans (hermA_natDegree_le s α η i j hj)
  have hpos : 0 < s * n := Nat.mul_pos (by omega) (by have := i.isLt; omega)
  refine (degree_le_natDegree).trans_lt ?_
  exact_mod_cast (show natDegree (hermA s α η i j * C a) < s * n by omega)

theorem dvd_hermA_of_ne {F : Type} [Field F] {n : ℕ} (s : ℕ) (α : Fin n → F)
    (η : Fin n → F[X]) {i i' : Fin n} (h : i' ≠ i) (j : ℕ) :
    (X - C (α i)) ^ s ∣ hermA s α η i' j := by
  unfold hermA
  apply Dvd.dvd.mul_right
  apply Dvd.dvd.mul_right
  unfold hermMu
  exact Finset.dvd_prod_of_mem (fun i'' => (X - C (α i'')) ^ s)
    (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩)

theorem dvd_local_term {F : Type} [Field F] {n : ℕ} (s : ℕ) (α : Fin n → F)
    (η : Fin n → F[X]) (i : Fin n) (j : ℕ) (hj : j < s) (a : F) :
    (X - C (α i)) ^ s ∣
      hermMu s α i * η i * (C a * (X - C (α i)) ^ j) - hermA s α η i j * C a := by
  have ht := taylor_trunc_dvd (η i) (α i) (s - j)
  have hYs : (X - C (α i)) ^ s = (X - C (α i)) ^ j * (X - C (α i)) ^ (s - j) := by
    rw [← pow_add]; congr 1; omega
  have e : hermMu s α i * η i * (C a * (X - C (α i)) ^ j) - hermA s α η i j * C a
      = (hermMu s α i * C a) * ((X - C (α i)) ^ j * (η i - ∑ t ∈ Finset.range (s - j),
          C ((hasseDeriv t (η i)).eval (α i)) * (X - C (α i)) ^ t)) := by
    unfold hermA; ring
  rw [e, hYs]
  exact Dvd.dvd.mul_left (mul_dvd_mul_left _ ht) _

end P2M_9a1f61fd

open P2M_9a1f61fd in
theorem solution (F : Type) [Field F] (s : ℕ) (hs : 1 ≤ s) (n : ℕ) (α : Fin n → F)
    (hα : Function.Injective α) (η : Fin n → F[X])
    (hη : ∀ i, (X - C (α i)) ^ s ∣ hermMu s α i * η i - 1) (f : F[X])
    (hf : f ∈ degreeLT F (s * n)) :
    f = ∑ i, ∑ j : Fin s, hermA s α η i j * C ((hasseDeriv (j : ℕ) f).eval (α i)) := by
  have hgdeg : (∑ i, ∑ j : Fin s, hermA s α η i j * C ((hasseDeriv (j : ℕ) f).eval (α i)))
      ∈ degreeLT F (s * n) := by
    refine Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ => ?_))
    exact hermA_mul_C_mem s α η i j j.isLt _
  obtain ⟨g, hg⟩ : ∃ g : F[X],
      g = ∑ i, ∑ j : Fin s, hermA s α η i j * C ((hasseDeriv (j : ℕ) f).eval (α i)) := ⟨_, rfl⟩
  rw [← hg] at hgdeg ⊢
  have hdiv : ∀ i, (X - C (α i)) ^ s ∣ f - g := by
    intro i
    obtain ⟨T, hT⟩ : ∃ T : F[X], T = ∑ j : Fin s,
        C ((hasseDeriv (j : ℕ) f).eval (α i)) * (X - C (α i)) ^ (j : ℕ) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H : F[X], H = ∑ j : Fin s,
        hermA s α η i j * C ((hasseDeriv (j : ℕ) f).eval (α i)) := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : F[X], E = ∑ i' ∈ Finset.univ.erase i, ∑ j : Fin s,
        hermA s α η i' j * C ((hasseDeriv (j : ℕ) f).eval (α i')) := ⟨_, rfl⟩
    have hgHE : g = H + E := by
      rw [hg, hH, hE]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have e1 : (X - C (α i)) ^ s ∣ f - T := by
      have := taylor_trunc_dvd f (α i) s
      rw [← Fin.sum_univ_eq_sum_range] at this
      rw [hT]
      exact this
    have e2 : (X - C (α i)) ^ s ∣ (hermMu s α i * η i - 1) * T := Dvd.dvd.mul_right (hη i) T
    have e3 : (X - C (α i)) ^ s ∣ hermMu s α i * η i * T - H := by
      rw [hT, hH, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum (fun j _ => dvd_local_term s α η i j j.isLt _)
    have e4 : (X - C (α i)) ^ s ∣ E := by
      rw [hE]
      exact Finset.dvd_sum (fun i' hi' => Finset.dvd_sum (fun j _ =>
        Dvd.dvd.mul_right (dvd_hermA_of_ne s α η (Finset.ne_of_mem_erase hi') j) _))
    have key : f - g = (f - T) - (hermMu s α i * η i - 1) * T
        + (hermMu s α i * η i * T - H) - E := by
      rw [hgHE]; ring
    rw [key]
    exact dvd_sub (dvd_add (dvd_sub e1 e2) e3) e4
  have hprod : (∏ i, (X - C (α i)) ^ s) ∣ f - g :=
    Fintype.prod_dvd_of_coprime (fun a b hab =>
      (show IsCoprime (X - C (α a)) (X - C (α b)) from pairwise_coprime_X_sub_C hα hab).pow) hdiv
  have hmonic : (∏ i, (X - C (α i)) ^ s).Monic :=
    monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (α i)).pow s)
  have hdeg_prod : (∏ i, (X - C (α i)) ^ s).degree = ((s * n : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hmonic.ne_zero,
      natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (α i)).pow s)]
    simp [natDegree_pow, mul_comm]
  have hfg : f - g ∈ degreeLT F (s * n) := Submodule.sub_mem _ hf hgdeg
  rw [mem_degreeLT] at hfg
  have h0 := eq_zero_of_dvd_of_degree_lt hprod (by rw [hdeg_prod]; exact hfg)
  exact sub_eq_zero.mp h0
