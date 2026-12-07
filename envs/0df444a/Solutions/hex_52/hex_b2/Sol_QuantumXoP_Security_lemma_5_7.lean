-- Prove2me | solution 1 for QuantumXoP.Security.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:11:40.183154+00:00
-- url     : https://prove2.me/submissions/42320b12-72ba-41d9-a7ee-2cfedcd4bfaf

import Mathlib
import Definitions.hex_44.hex_34.Def_QuantumXoP_Security_Fourier

open QAlgorithms QuantumXoP.Security
open scoped ComplexConjugate

lemma qxop57_conj_chi {n : ℕ} (γ f : Fn n) : conj (chi γ f) = chi γ f := by
  unfold chi
  rw [map_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  unfold chiStr; split_ifs <;> simp

lemma qxop57_permLaw {n : ℕ} (f : Fn n) :
    permLaw n f = PMF.map (fun p : Equiv.Perm (Qubits n) => (p : Qubits n → Qubits n))
      (PMF.uniformOfFintype _) f := by
  unfold permLaw
  show PMF.map id (PMF.bind _ (fun a => PMF.pure _)) f = _
  rw [PMF.map_id]
  rfl

lemma qxop57_coeff {n : ℕ} (γ : Fn n) :
    QuantumXoP.Security.fourierCoeff (density (permLaw n)) γ =
      ((Fintype.card (Equiv.Perm (Qubits n)) : ℂ))⁻¹ *
        ∑ σ : Equiv.Perm (Qubits n), chi γ σ := by
  have hF : ((Fintype.card (Fn n) : ℂ)) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∀ f : Fn n, conj (chi γ f) * density (permLaw n) f =
      (Fintype.card (Fn n) : ℂ) * ∑ σ : Equiv.Perm (Qubits n),
        if f = (σ : Qubits n → Qubits n) then
          chi γ σ * ((Fintype.card (Equiv.Perm (Qubits n)) : ℂ))⁻¹ else 0 := by
    intro f
    rw [density, qxop57_permLaw, qxop57_conj_chi, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (by
      intro a _; split_ifs <;> simp)]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · subst h
      simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
      ring
    · simp
  unfold QuantumXoP.Security.fourierCoeff innerF
  rw [Finset.sum_congr rfl fun f _ => key f]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hF, one_mul, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => by ring

lemma qxop57_dot_add_left {n : ℕ} (a b x : Qubits n) :
    dotBits (a + b) x = dotBits a x + dotBits b x := by
  unfold dotBits
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply]
  cases a k <;> cases b k <;> cases x k <;> decide

lemma qxop57_dot_add_right {n : ℕ} (a x y : Qubits n) :
    dotBits a (x + y) = dotBits a x + dotBits a y := by
  unfold dotBits
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply]
  cases a k <;> cases x k <;> cases y k <;> decide

lemma qxop57_chiStr_add {n : ℕ} (a b x : Qubits n) :
    chiStr (a + b) x = chiStr a x * chiStr b x := by
  unfold chiStr
  rw [qxop57_dot_add_left]
  cases dotBits a x <;> cases dotBits b x <;> simp +decide

lemma qxop57_chiStr_zero {n : ℕ} (x : Qubits n) : chiStr 0 x = 1 := by
  have : dotBits (0 : Qubits n) x = false := by
    unfold dotBits; exact Finset.sum_eq_zero fun k _ => by simp
  simp [chiStr, this]

lemma qxop57_sum_chiStr {n : ℕ} (a : Qubits n) (ha : a ≠ 0) :
    ∑ z : Qubits n, chiStr a z = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, a k = true := by
    by_contra h; push Not at h
    exact ha (funext fun k => by have := h k; simp at this; exact this)
  have hflip : ∀ z, chiStr a (z + Pi.single k true) = - chiStr a z := by
    intro z
    have : dotBits a (Pi.single k true) = true := by
      unfold dotBits
      rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hj; simp [hj]
      · simp
    unfold chiStr
    rw [qxop57_dot_add_right, this]
    cases dotBits a z <;> simp
  have h := Fintype.sum_equiv (Equiv.addRight (Pi.single k true : Qubits n))
    (fun z => chiStr a (z + Pi.single k true)) (fun z => chiStr a z) (fun z => rfl)
  simp_rw [hflip, Finset.sum_neg_distrib] at h
  linear_combination -h / 2

lemma qxop57_chi_add {n : ℕ} (γ₁ γ₂ f : Fn n) : chi (γ₁ + γ₂) f = chi γ₁ f * chi γ₂ f := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ => qxop57_chiStr_add _ _ _

lemma qxop57_chi_single {n : ℕ} (z a : Qubits n) (f : Fn n) :
    chi (Pi.single z a) f = chiStr a (f z) := by
  unfold chi
  rw [Finset.prod_eq_single z]
  · simp
  · intro x _ hx; simp [hx, qxop57_chiStr_zero]
  · simp

lemma qxop57_S_swap {n : ℕ} (γ : Fn n) (τ : Equiv.Perm (Qubits n)) :
    ∑ σ : Equiv.Perm (Qubits n), chi (γ ∘ τ) σ = ∑ σ : Equiv.Perm (Qubits n), chi γ σ := by
  have h1 : ∀ σ : Equiv.Perm (Qubits n), chi (γ ∘ τ) σ = chi γ ⇑(σ * τ⁻¹) := by
    intro σ
    unfold chi
    exact Fintype.prod_equiv τ _ _ (fun x => by simp)
  simp_rw [h1]
  exact Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ (fun σ => rfl)

lemma qxop57_sum_equiv {α : Type*} {d : ℕ} (s : Finset α) (e : Fin d ≃ s) (F : α → ℂ) :
    ∑ x ∈ s, F x = ∑ i : Fin d, F (e i) := by
  rw [← Finset.sum_coe_sort]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

theorem solution {n d : ℕ} (hd : 2 ≤ d) (hdN : d ≤ 2 ^ n) (γ : Fn n) (hγ : charDeg γ = d)
    (e : Fin d ≃ supp γ) :
    QuantumXoP.Security.fourierCoeff (density (permLaw n)) γ =
      -((((2 : ℝ) ^ n - d + 1 : ℝ) : ℂ))⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < d - 1),
          QuantumXoP.Security.fourierCoeff (density (permLaw n))
            (shiftChar γ (e i : Qubits n) (e ⟨d - 1, by omega⟩ : Qubits n)) := by
  classical
  set S : Fn n → ℂ := fun g => ∑ σ : Equiv.Perm (Qubits n), chi g σ with hS
  set xd : Qubits n := (e ⟨d - 1, by omega⟩ : Qubits n) with hxd
  have hxd_supp : xd ∈ supp γ := (e ⟨d - 1, by omega⟩).2
  have hyd : γ xd ≠ 0 := by simpa [supp] using hxd_supp
  set γ0 : Fn n := Function.update γ xd 0 with hγ0
  -- the zero-sum identity
  have hzero : ∑ z : Qubits n, S (γ0 + Pi.single z (γ xd)) = 0 := by
    simp only [hS]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun σ _ => ?_
    simp_rw [qxop57_chi_add, qxop57_chi_single, ← Finset.mul_sum]
    rw [Fintype.sum_equiv σ (fun z => chiStr (γ xd) (σ z)) (fun z => chiStr (γ xd) z)
      (fun _ => rfl), qxop57_sum_chiStr _ hyd, mul_zero]
  have hcompl : ∀ x ∈ (supp γ)ᶜ, S (γ0 + Pi.single x (γ xd)) = S γ := by
    intro x hx
    have hx0 : γ x = 0 := by simpa [supp] using hx
    have hxne : x ≠ xd := fun h => by rw [h] at hx; exact (Finset.mem_compl.mp hx) hxd_supp
    have : γ0 + Pi.single x (γ xd) = γ ∘ Equiv.swap x xd := by
      funext y
      simp only [hγ0, Pi.add_apply, Function.update_apply, Pi.single_apply, Function.comp_apply]
      by_cases hy : y = x
      · subst hy; simp [hxne, Equiv.swap_apply_left, hx0]
      · by_cases hy' : y = xd
        · subst hy'; simp [hy, Equiv.swap_apply_right, hx0]
        · simp [hy, hy', Equiv.swap_apply_of_ne_of_ne hy hy']
    rw [this]
    exact qxop57_S_swap γ _
  clear_value S
  have hlast : S (γ0 + Pi.single xd (γ xd)) = S γ := by
    congr 1
    funext y
    simp only [hγ0, Pi.add_apply, Function.update_apply, Pi.single_apply]
    by_cases hy : y = xd <;> simp [hy]
  have hshift : ∀ i : Fin d, (i : ℕ) < d - 1 →
      S (γ0 + Pi.single (e i : Qubits n) (γ xd)) = S (shiftChar γ (e i : Qubits n) xd) := by
    intro i hi
    have hne : (e i : Qubits n) ≠ xd := by
      intro h
      have := e.injective (Subtype.ext h)
      rw [this] at hi; simp at hi
    congr 1
    funext y
    simp only [hγ0, shiftChar, Pi.add_apply, Function.update_apply, Pi.single_apply]
    by_cases hy : y = (e i : Qubits n)
    · subst hy; simp [hne]
    · by_cases hy' : y = xd
      · subst hy'; simp [hne.symm]
      · simp [hy, hy']
  have hsupp : ∑ x ∈ supp γ, S (γ0 + Pi.single x (γ xd)) =
      ∑ i : Fin d, S (γ0 + Pi.single (e i : Qubits n) (γ xd)) := by
    exact qxop57_sum_equiv _ e _
  have hsplit : ∑ i : Fin d, S (γ0 + Pi.single (e i : Qubits n) (γ xd)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < d - 1),
        S (shiftChar γ (e i : Qubits n) xd) + S γ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => (i : ℕ) < d - 1)]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i hi => hshift i (by simpa using hi)
    · have : Finset.univ.filter (fun i : Fin d => ¬ (i : ℕ) < d - 1) = {⟨d - 1, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; ext; simp; omega
        · intro h; subst h; simp
      rw [this, Finset.sum_singleton]
      exact hlast
  have hcard : ((supp γ)ᶜ).card = 2 ^ n - d := by
    rw [Finset.card_compl, ← hγ, charDeg]; simp
  have hrel : S γ + ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < d - 1),
        S (shiftChar γ (e i : Qubits n) xd) + ((2 : ℂ) ^ n - d) * S γ = 0 := by
    rw [← hzero, ← Finset.sum_add_sum_compl (supp γ), hsupp, hsplit,
      Finset.sum_congr rfl hcompl, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast [Nat.cast_sub hdN]
    ring
  subst hS
  rw [qxop57_coeff]
  simp_rw [qxop57_coeff, ← Finset.mul_sum]
  have hN : (((2 : ℝ) ^ n - d + 1 : ℝ) : ℂ) ≠ 0 := by
    have : (d : ℝ) ≤ 2 ^ n := by exact_mod_cast hdN
    exact_mod_cast (by linarith : (2 : ℝ) ^ n - d + 1 ≠ 0)
  have hP : (Fintype.card (Equiv.Perm (Qubits n)) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  push_cast at hN ⊢
  linear_combination hrel
