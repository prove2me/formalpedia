-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.corollary_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:08:34.368751+00:00
-- url     : https://prove2.me/submissions/2f760c91-b027-4074-b52b-853034a38708

import Theorems.hex_54.hex_e7.Thm_CKKSPrecision_FourierUnits_lemma_4_1
import Theorems.hex_1a.hex_74.Thm_CKKSPrecision_FourierUnits_Aux_ell_eq
import Theorems.hex_9a.hex_99.Thm_CKKSPrecision_FourierUnits_Aux_slots_tau_zpow

set_option autoImplicit false

noncomputable section

namespace CKKSC21
open CKKSPrecision.FourierUnits

theorem powerAut_zeta_c21 (m : ℕ+) (a : ℕ) (h : Nat.Coprime a (m : ℕ)) :
    powerAut m a (zeta m) = zeta m ^ a := by
  unfold powerAut
  rw [dif_pos h]
  set σ := (IsCyclotomicExtension.autEquivPow (K m)
      (Polynomial.cyclotomic.irreducible_rat m.pos)).symm (ZMod.unitOfCoprime a h)
  have hσ : IsCyclotomicExtension.autEquivPow (K m)
      (Polynomial.cyclotomic.irreducible_rat m.pos) σ = ZMod.unitOfCoprime a h := MulEquiv.apply_symm_apply _ _
  have hs := (IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m)).autToPow_spec ℚ σ
  rw [IsCyclotomicExtension.autEquivPow_apply] at hσ
  have hv : ((IsPrimitiveRoot.autToPow ℚ (IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m)) σ : (ZMod (m:ℕ))ˣ) : ZMod (m:ℕ)) = (a : ZMod (m : ℕ)) := by
    rw [← ZMod.coe_unitOfCoprime a h, ← hσ]; rfl
  unfold zeta
  rw [← hs, hv, ZMod.val_natCast]
  exact (pow_eq_pow_mod a (IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m)).pow_eq_one).symm

theorem baseEmbedding_zeta_c21 (m : ℕ+) :
    baseEmbedding m (zeta m) = Complex.exp (2 * Real.pi * Complex.I / (m : ℕ)) := by
  unfold baseEmbedding zeta
  set e := (IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m)).embeddingsEquivPrimitiveRoots
    ℂ (Polynomial.cyclotomic.irreducible_rat m.pos)
  set x : primitiveRoots (m : ℕ) ℂ := ⟨Complex.exp (2 * Real.pi * Complex.I / (m : ℕ)),
        ((mem_primitiveRoots m.pos).mpr
          (Complex.isPrimitiveRoot_exp (m : ℕ) (Nat.ne_of_gt m.pos)))⟩
  have := IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe
    (IsCyclotomicExtension.zeta_spec (m : ℕ) ℚ (K m)) ℂ
    (Polynomial.cyclotomic.irreducible_rat m.pos) (e.symm x)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem slots_zeta_c21 (r : ℕ+) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (j : Fin (r : ℕ)) :
    slots r j (zeta (conductor r)) =
      Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) ^ (5 ^ j.val) := by
  obtain ⟨q, hq⟩ := hp
  have hc : Nat.Coprime (5 ^ j.val) ((conductor r : ℕ)) := by
    have : ((conductor r : ℕ)) = 2 ^ (q + 2) := by
      show 4 * (r : ℕ) = _; rw [hq]; ring
    rw [this]
    exact Nat.Coprime.pow _ _ (by norm_num)
  unfold slots embedding
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, powerAut_zeta_c21 _ _ hc, map_pow,
    baseEmbedding_zeta_c21]
  rfl

theorem norm_w_pow_c21 (n k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ k‖ = 1 := by
  rw [norm_pow]
  have : (2 * Real.pi * Complex.I / (n : ℂ)) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem one_sub_ne_c21 (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (i : ℕ) :
    1 - Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) ^ (5 ^ i) ≠ 0 := by
  obtain ⟨q, hq⟩ := hp
  have hpr := Complex.isPrimitiveRoot_exp (4 * (r : ℕ)) (by omega)
  have hc : Nat.Coprime (5 ^ i) (4 * (r : ℕ)) := by
    have : 4 * (r : ℕ) = 2 ^ (q + 2) := by rw [hq]; ring
    rw [this]
    exact Nat.Coprime.pow _ _ (by norm_num)
  have h2 := (hpr.pow_of_coprime _ hc).ne_one (by omega)
  intro h; exact h2 (sub_eq_zero.mp h).symm


/-- `F i = log ‖1 - w^(5^i)‖`. -/
def F (r : ℕ+) (i : ℕ) : ℝ :=
  Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) ^ (5 ^ i)‖

lemma five_pow_two_pow (q : ℕ) : ∃ c : ℕ, 5 ^ (2 ^ q) = 1 + 2 ^ (q + 2) * c := by
  induction q with
  | zero => exact ⟨1, by norm_num⟩
  | succ q ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + 2 ^ (q + 1) * c ^ 2, ?_⟩
    rw [pow_succ, pow_mul, hc]; ring

lemma w_period (r : ℕ+) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) :
    Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) ^ (5 ^ (r : ℕ)) =
      Complex.exp (2 * Real.pi * Complex.I / ((4 * (r : ℕ) : ℕ) : ℂ)) := by
  obtain ⟨q, hq⟩ := hp
  obtain ⟨c, hc⟩ := five_pow_two_pow q
  have hprim := Complex.isPrimitiveRoot_exp (4 * (r : ℕ)) (by have := r.pos; omega)
  have h5 : 5 ^ (r : ℕ) = 1 + (4 * (r : ℕ)) * c := by rw [hq, hc]; ring
  rw [h5, pow_add, pow_one, pow_mul, hprim.pow_eq_one, one_pow, mul_one]

lemma F_add_r (r : ℕ+) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (n : ℕ) : F r (n + r) = F r n := by
  unfold F
  rw [show (5 : ℕ) ^ (n + (r : ℕ)) = 5 ^ (r : ℕ) * 5 ^ n by rw [pow_add, mul_comm], pow_mul,
    w_period r hp]

lemma F_mod (r : ℕ+) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (n : ℕ) : F r (n % r) = F r n := by
  conv_rhs => rw [← Nat.mod_add_div n r]
  generalize n / r = d
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.mul_succ, ← add_assoc, F_add_r r hp, ih]

lemma basis_eq (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q)
    (h : Fin ((r : ℕ) - 1)) (j : Fin (r : ℕ)) :
    basisVectors r h j = (F r (j.val + h.val + 1) - F r j.val) / Real.log 2 := by
  unfold basisVectors slotLog Log c F
  have h1 := one_sub_ne_c21 r hr hp (j.val + h.val + 1)
  have h2 := one_sub_ne_c21 r hr hp j.val
  rw [map_div₀, map_sub, map_sub, map_one, map_pow, slots_zeta_c21 r hp j, norm_div,
    ← pow_mul, ← pow_add, Real.log_div (norm_ne_zero_iff.mpr (by rwa [add_assoc] at h1))
      (norm_ne_zero_iff.mpr h2), add_assoc]

lemma ell_F (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (n : ℕ) :
    ell r ⟨n % r, Nat.mod_lt _ r.pos⟩ = (F r (n + 1) - F r n) / Real.log 2 := by
  rw [CKKSPrecision.FourierUnits.Aux.ell_eq r hr hp]
  show (F r (n % r + 1) - F r (n % r)) / Real.log 2 = _
  have e1 : F r (n % r) = F r n := F_mod r hp n
  have hm : (n % r + 1) % r = (n + 1) % r := by simp [Nat.add_mod]
  have e2 : F r (n % r + 1) = F r (n + 1) := by
    rw [← F_mod r hp (n % r + 1), hm, F_mod r hp]
  rw [e1, e2]

lemma conjugateLogs_eq (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q)
    (k j : Fin (r : ℕ)) : conjugateLogs r k j = ell r (j + k) := by
  unfold conjugateLogs ell slotLog Log
  have := CKKSPrecision.FourierUnits.Aux.slots_tau_zpow r hr hp (k.val : ℤ) j (j + k) (by
    rw [Fin.val_add]; push_cast; exact Int.mod_modEq _ _)
    (initialUnit r)
  rw [zpow_natCast] at this
  rw [this]

/-- The shifted vectors `V i j = ℓ_{(j+i) mod r}`. -/
def V (r : ℕ+) (i : ℕ) : Fin (r : ℕ) → ℝ := fun j => ell r ⟨(j.val + i) % r, Nat.mod_lt _ r.pos⟩

lemma V_eq (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) (i : Fin (r : ℕ)) :
    V r i.val = conjugateLogs r i := by
  funext j
  rw [conjugateLogs_eq r hr hp]
  rfl

lemma basis_sum (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q)
    (h : Fin ((r : ℕ) - 1)) :
    basisVectors r h = ∑ i ∈ Finset.range (h.val + 1), V r i := by
  funext j
  rw [basis_eq r hr hp, Finset.sum_apply]
  unfold V
  simp_rw [ell_F r hr hp]
  generalize h.val = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring_nf

lemma sum_V (r : ℕ+) (hr : 2 ≤ (r : ℕ)) (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) :
    ∑ i ∈ Finset.range r, V r i = 0 := by
  funext j
  rw [Finset.sum_apply]
  unfold V
  simp_rw [ell_F r hr hp]
  have : ∀ n, ∑ i ∈ Finset.range n, (F r (j.val + i + 1) - F r (j.val + i)) / Real.log 2 =
      (F r (j.val + n) - F r j.val) / Real.log 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring_nf
  rw [this, F_add_r r hp]
  simp

/-- The coordinate-sum functional. -/
def sumL (r : ℕ+) : (Fin (r : ℕ) → ℝ) →ₗ[ℝ] ℝ where
  toFun t := ∑ j, t j
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.mul_sum]

lemma H_eq_ker (r : ℕ+) : H (Fin (r : ℕ)) = LinearMap.ker (sumL r) := by
  ext t; rfl

lemma finrank_H (r : ℕ+) : Module.finrank ℝ (H (Fin (r : ℕ))) = (r : ℕ) - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (sumL r)
  have hsurj : LinearMap.range (sumL r) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    refine ⟨fun j => if j.val = 0 then x else 0, ?_⟩
    show ∑ j : Fin (r : ℕ), (if j.val = 0 then x else 0) = x
    rw [Finset.sum_eq_single ⟨0, r.pos⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro h0; exact hb (Fin.ext h0)
    · simp
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  rw [H_eq_ker]
  omega

end CKKSC21

open CKKSPrecision.FourierUnits CKKSC21 in
theorem solution (r : ℕ+) (hr : 2 ≤ (r : ℕ))
    (hp : ∃ q : ℕ, (r : ℕ) = 2 ^ q) :
    LinearIndependent ℝ (basisVectors r) ∧
      Submodule.span ℝ (Set.range (basisVectors r)) = H (Fin (r : ℕ)) := by
  have h41 := (CKKSPrecision.FourierUnits.lemma_4_1 r hr hp).1
  have hVmem : ∀ i, V r i ∈ H (Fin (r : ℕ)) := by
    intro i
    have : V r i = V r (i % r) := by
      funext j; unfold V; congr 2; simp [Nat.add_mod]
    rw [this, V_eq r hr hp ⟨i % r, Nat.mod_lt _ r.pos⟩, ← h41]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hspan : Submodule.span ℝ (Set.range (basisVectors r)) = H (Fin (r : ℕ)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      rw [basis_sum r hr hp]
      exact Submodule.sum_mem _ fun i _ => hVmem i
    · rw [← h41, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [← V_eq r hr hp i]
      set S := Submodule.span ℝ (Set.range (basisVectors r))
      have hB : ∀ h : Fin ((r : ℕ) - 1), ∑ i ∈ Finset.range (h.val + 1), V r i ∈ S := by
        intro h; rw [← basis_sum r hr hp]; exact Submodule.subset_span ⟨h, rfl⟩
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · rw [h0]
        have := hB ⟨0, by omega⟩
        simpa using this
      by_cases hlast : i.val = (r : ℕ) - 1
      · have hsum := sum_V r hr hp
        have hr' : Finset.range (r : ℕ) = Finset.range ((r : ℕ) - 2 + 1 + 1) := by
          congr 1; omega
        rw [hr', Finset.sum_range_succ] at hsum
        have heq : V r i.val = -∑ x ∈ Finset.range ((r : ℕ) - 2 + 1), V r x := by
          rw [hlast, show (r : ℕ) - 1 = (r : ℕ) - 2 + 1 by omega]
          exact eq_neg_of_add_eq_zero_right hsum
        rw [heq]
        exact S.neg_mem (hB ⟨(r : ℕ) - 2, by omega⟩)
      · have h1 := hB ⟨i.val, by omega⟩
        have h2 := hB ⟨i.val - 1, by omega⟩
        have : V r i.val = ∑ x ∈ Finset.range (i.val + 1), V r x -
            ∑ x ∈ Finset.range (i.val - 1 + 1), V r x := by
          rw [show i.val - 1 + 1 = i.val by omega, Finset.sum_range_succ]; abel
        rw [this]
        exact S.sub_mem h1 h2
  refine ⟨?_, hspan⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, finrank_H, Fintype.card_fin]
