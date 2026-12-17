-- Prove2me | solution 1 for ManyBodyChirality.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:53:57.70321+00:00
-- url     : https://prove2.me/submissions/852450ee-e52e-4060-82cb-350dea5f3484

import Mathlib
import Definitions.hex_aa.hex_d3.Def_ManyBodyChirality_AnyonTheory

open Matrix

open ManyBodyChirality
/-- `ω_d ^ n` only depends on `n` modulo `d`. -/
private lemma mbc1_omega_zpow_congr (d : ℕ) (hd : 0 < d) (n n' : ℤ)
    (h : (n : ZMod d) = (n' : ZMod d)) : omega d ^ n = omega d ^ n' := by
  have hprim : IsPrimitiveRoot (omega d) d := by
    unfold omega
    exact Complex.isPrimitiveRoot_exp d hd.ne'
  have hne : omega d ≠ 0 := hprim.ne_zero hd.ne'
  have hdvd : (d : ℤ) ∣ n - n' := (ZMod.intCast_eq_intCast_iff_dvd_sub n' n d).mp h.symm
  have h1 : omega d ^ (n - n') = 1 := (hprim.zpow_eq_one_iff_dvd _).mpr hdvd
  calc omega d ^ n = omega d ^ (n - n' + n') := by ring_nf
    _ = omega d ^ (n - n') * omega d ^ n' := zpow_add₀ hne _ _
    _ = omega d ^ n' := by rw [h1, one_mul]

/-- `ω_q = ω_d ^ m` when `d = q m`. -/
private lemma mbc1_omega_pow (d q m : ℕ) (hqm : q * m = d) (hq : 0 < q) (hm : 0 < m) :
    omega q = omega d ^ m := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  congr 1
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← hqm]
  push_cast
  field_simp

private lemma mbc1_prod_zpow {ι : Type*} (s : Finset ι) (z : ℂ) (hz : z ≠ 0) (g : ι → ℤ) :
    ∏ i ∈ s, z ^ g i = z ^ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hz]

/-- **Lemma 1 (Factorization)** (arXiv:2606.20472v1, p. 19, eq. (47); proof p. 62). For every
`d ≥ 1` with prime-power factorization `d = ∏_j d_j`, `d_j = p_j^{m_j}`, `e_j = d / d_j`, and every
integer `k`: `A_d^{(k)} ≃ ⊠_j A_{d_j}^{(k e_j)}`. -/
theorem solution (d : ℕ) (hd : 0 < d) (k : ℤ) :
    (Zkd d k).Iso (AnyonTheory.piTensor fun p : d.primeFactors =>
      Zkd ((p : ℕ) ^ d.factorization p) (k * ((d / (p : ℕ) ^ d.factorization p : ℕ) : ℤ))) := by
  classical
  have hNZd : NeZero d := ⟨hd.ne'⟩
  set q : d.primeFactors → ℕ := fun p => (p : ℕ) ^ d.factorization p with hqdef
  set m : d.primeFactors → ℕ := fun p => d / q p with hmdef
  have hp : ∀ p : d.primeFactors, (p : ℕ).Prime := fun p => Nat.prime_of_mem_primeFactors p.2
  have hqpos : ∀ p, 0 < q p := fun p => pow_pos (hp p).pos _
  have hqd : ∀ p, q p ∣ d := fun p => Nat.ordProj_dvd d p
  have hqm : ∀ p, q p * m p = d := fun p => Nat.mul_div_cancel' (hqd p)
  have hmpos : ∀ p, 0 < m p := fun p => Nat.div_pos (Nat.le_of_dvd hd (hqd p)) (hqpos p)
  have hcopq : ∀ p p' : d.primeFactors, p ≠ p' → Nat.Coprime (q p) (q p') := by
    intro p p' hne
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes (hp p) (hp p')).mpr (fun h => hne (Subtype.ext h))
  have hmq : ∀ p, Nat.Coprime (m p) (q p) := by
    intro p
    have := Nat.coprime_ordCompl (hp p) hd.ne'
    exact (Nat.Coprime.pow_left _ this).symm
  have hdvdm : ∀ p p', p ≠ p' → q p ∣ m p' := by
    intro p p' hne
    have h1 : q p ∣ q p' * m p' := by rw [hqm]; exact hqd p
    exact (hcopq p p' hne).dvd_of_dvd_mul_left h1
  have hprod : ∏ p : d.primeFactors, q p = d := by
    have := Nat.prod_factorization_pow_eq_self hd.ne'
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact (Finset.prod_coe_sort d.primeFactors (fun p => p ^ d.factorization p)).trans this
  have hNZq : ∀ p, NeZero (q p) := fun p => ⟨(hqpos p).ne'⟩
  -- divisibility by `d` from divisibility by every prime power
  have hdvd_d : ∀ z : ℤ, (∀ p, (q p : ℤ) ∣ z) → (d : ℤ) ∣ z := by
    intro z hz
    have hcop' : Pairwise (Function.onFun IsCoprime fun p => (q p : ℤ)) := by
      intro p p' hne
      exact Nat.isCoprime_iff_coprime.mpr (hcopq p p' hne)
    have := Fintype.prod_dvd_of_coprime hcop' hz
    rw [← hprod]
    push_cast
    exact this
  -- the twisted Chinese remainder map
  let u : ∀ p, ZMod (q p) := fun p => ((m p : ℕ) : ZMod (q p))⁻¹
  have hu : ∀ p, ((m p : ℕ) : ZMod (q p)) * u p = 1 := fun p => ZMod.coe_mul_inv_eq_one _ (hmq p)
  let f : ZMod d →+ (∀ p : d.primeFactors, ZMod (q p)) :=
    { toFun := fun a p => u p * ZMod.castHom (hqd p) (ZMod (q p)) a
      map_zero' := by
        funext p
        show u p * ZMod.castHom (hqd p) (ZMod (q p)) 0 = 0
        rw [map_zero, mul_zero]
      map_add' := by
        intro a b
        funext p
        show u p * ZMod.castHom (hqd p) (ZMod (q p)) (a + b) =
          u p * ZMod.castHom (hqd p) (ZMod (q p)) a + u p * ZMod.castHom (hqd p) (ZMod (q p)) b
        rw [map_add, mul_add] }
  have hcast : ∀ (p : d.primeFactors) (a : ZMod d),
      ZMod.castHom (hqd p) (ZMod (q p)) a = ((a.val : ℕ) : ZMod (q p)) := by
    intro p a
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 : ∀ p, ((a.val : ℕ) : ZMod (q p)) = ((b.val : ℕ) : ZMod (q p)) := by
      intro p
      have h' := congrArg (fun x => ((m p : ℕ) : ZMod (q p)) * x) (congrFun hab p)
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← mul_assoc, hu p, one_mul,
        hcast] at h'
      exact h'
    have h2 : (d : ℤ) ∣ ((b.val : ℕ) : ℤ) - ((a.val : ℕ) : ℤ) := by
      apply hdvd_d
      intro p
      have := h1 p
      rw [← Int.cast_natCast, ← Int.cast_natCast (R := ZMod (q p)) b.val,
        ZMod.intCast_eq_intCast_iff_dvd_sub] at this
      exact this
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Int.cast_natCast,
      ← Int.cast_natCast (R := ZMod d) b.val, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact h2
  have hcard : Fintype.card (ZMod d) = Fintype.card (∀ p : d.primeFactors, ZMod (q p)) := by
    rw [ZMod.card, Fintype.card_pi]
    simp only [ZMod.card]
    exact hprod.symm
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  refine ⟨AddEquiv.ofBijective f hbij, fun a => ?_⟩
  show ∏ p : d.primeFactors, omega (q p) ^ ((k * ((m p : ℕ) : ℤ)) * (((f a) p).val : ℤ) ^ 2) =
    omega d ^ (k * ((a.val : ℕ) : ℤ) ^ 2)
  have hne : omega d ≠ 0 := by unfold omega; exact Complex.exp_ne_zero _
  rw [Finset.prod_congr rfl (fun p _ => by
    rw [mbc1_omega_pow d (q p) (m p) (hqm p) (hqpos p) (hmpos p), ← zpow_natCast, ← _root_.zpow_mul])]
  rw [mbc1_prod_zpow _ _ hne]
  apply mbc1_omega_zpow_congr d hd
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  apply hdvd_d
  intro p0
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [Finset.sum_eq_single p0]
  · have hv : (((f a) p0).val : ZMod (q p0)) = u p0 * ((a.val : ℕ) : ZMod (q p0)) := by
      rw [ZMod.natCast_zmod_val]
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hcast]
    rw [hv]
    linear_combination (-(k : ZMod (q p0)) * ((a.val : ℕ) : ZMod (q p0)) ^ 2 *
      (((m p0 : ℕ) : ZMod (q p0)) * u p0 + 1)) * hu p0
  · intro p _ hne'
    have : ((m p : ℕ) : ZMod (q p0)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hdvdm p0 p (Ne.symm hne'))
    rw [this]
    ring
  · intro h
    exact absurd (Finset.mem_univ p0) h

