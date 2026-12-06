-- Prove2me | solution 1 for SubspaceConv.coefficient_ring
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:46:24.094524+00:00
-- url     : https://prove2.me/submissions/47e4e436-4fe2-4e35-b2a8-cd7861a62fa5

import Mathlib
import Definitions.hex_0d.hex_3e.Def_SubspaceConv_ExtRing
import Definitions.hex_a8.hex_04.Def_SubspaceConv_psiTr

universe u

namespace SubspaceConv

set_option linter.style.haveILetI false

namespace CR

open Polynomial

variable {R : Type u} [CommRing R] {p : ℕ}

theorem sum_root_zero (p : ℕ) :
    ∑ i ∈ Finset.range p, (AdjoinRoot.root (∑ i ∈ Finset.range p, (X : R[X]) ^ i)) ^ i = 0 := by
  have := AdjoinRoot.mk_self (f := ∑ i ∈ Finset.range p, (X : R[X]) ^ i)
  simpa [map_sum, map_pow, AdjoinRoot.mk_X] using this

theorem root_pow (p : ℕ) :
    (AdjoinRoot.root (∑ i ∈ Finset.range p, (X : R[X]) ^ i)) ^ p = 1 := by
  have h := geom_sum_mul (AdjoinRoot.root (∑ i ∈ Finset.range p, (X : R[X]) ^ i)) p
  rw [sum_root_zero, zero_mul] at h
  exact (sub_eq_zero.1 h.symm)

theorem pow_mod' {M : Type*} [Monoid M] (x : M) (p n : ℕ) (h : x ^ p = 1) :
    x ^ n = x ^ (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, h, one_pow, one_mul]

theorem natDeg (hp : 1 ≤ p) [Nontrivial R] :
    (∑ i ∈ Finset.range p, (X : R[X]) ^ i).natDegree = p - 1 := by
  have hm : (∑ i ∈ Finset.range p, (X : R[X]) ^ i).Monic := monic_geom_sum_X (by omega)
  have h := geom_sum_mul (X : R[X]) p
  rw [show (X : R[X]) - 1 = X - C 1 by simp, show (X : R[X]) ^ p - 1 = X ^ p - C 1 by simp] at h
  have h2 := congrArg natDegree h
  rw [mul_comm, Monic.natDegree_mul (monic_X_sub_C 1) hm, natDegree_X_sub_C,
    natDegree_X_pow_sub_C] at h2
  omega

theorem sum_zmod (p : ℕ) [NeZero p] {M : Type*} [AddCommMonoid M] (g : ZMod p → M) :
    ∑ j ∈ Finset.range p, g (j : ZMod p) = ∑ k : ZMod p, g k := by
  refine Finset.sum_bij' (fun j _ => (j : ZMod p)) (fun k _ => k.val) (fun _ _ => Finset.mem_univ _)
    (fun k _ => Finset.mem_range.2 (ZMod.val_lt k)) (fun j hj => ?_) (fun k _ => ZMod.natCast_zmod_val k)
    (fun _ _ => rfl)
  exact ZMod.val_cast_of_lt (Finset.mem_range.1 hj)

theorem sum_chi (p : ℕ) [NeZero p] :
    ∑ k : ZMod p, (AdjoinRoot.root (∑ i ∈ Finset.range p, (X : R[X]) ^ i)) ^ k.val = 0 := by
  rw [← sum_zmod p (fun k => (AdjoinRoot.root (∑ i ∈ Finset.range p, (X : R[X]) ^ i)) ^ k.val)]
  rw [← sum_root_zero (R := R) p]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [ZMod.val_cast_of_lt (Finset.mem_range.1 hj)]

theorem partA (p : ℕ) (hp : p.Prime) (R : Type u) [CommRing R] :
      (∃ b : Module.Basis (Fin (p - 1)) R (ExtRing R p),
        ∀ i, b i = (AdjoinRoot.root _ : ExtRing R p) ^ (i : ℕ)) ∧
      Function.Injective (algebraMap R (ExtRing R p)) ∧
      (AdjoinRoot.root _ : ExtRing R p) ^ p = 1 ∧
      ∃ ζ : (ExtRing R p)ˣ, (ζ : ExtRing R p) = AdjoinRoot.root _ ∧
        ∀ a : ℤ, ¬ (p : ℤ) ∣ a →
          ∑ j ∈ Finset.range p, ((ζ ^ (a * (j : ℤ)) : (ExtRing R p)ˣ) : ExtRing R p) = 0 := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hroot := root_pow (R := R) p
  refine ⟨?_, ?_, hroot, ?_⟩
  · rcases subsingleton_or_nontrivial R with hR | hR
    · haveI : Subsingleton (ExtRing R p) := by
        constructor; intro x y
        rw [← one_smul R x, ← one_smul R y, Subsingleton.elim (1 : R) 0, zero_smul, zero_smul]
      haveI : Subsingleton (Fin (p - 1) →₀ R) := inferInstance
      exact ⟨Module.Basis.ofRepr (LinearEquiv.ofSubsingleton _ _), fun _ => Subsingleton.elim _ _⟩
    · have hm : (∑ i ∈ Finset.range p, (X : R[X]) ^ i).Monic := monic_geom_sum_X (by omega)
      have hd := natDeg (R := R) hp1
      refine ⟨(AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd), fun i => ?_⟩
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
      rfl
  · rcases subsingleton_or_nontrivial R with hR | hR
    · intro x y _; exact Subsingleton.elim x y
    · have hm : (∑ i ∈ Finset.range p, (X : R[X]) ^ i).Monic := monic_geom_sum_X (by omega)
      have hd := natDeg (R := R) hp1
      set pb := AdjoinRoot.powerBasis' hm
      have hpos : 0 < pb.dim := by
        rw [AdjoinRoot.powerBasis'_dim, hd]; have := hp.two_le; omega
      have hb0 : pb.basis ⟨0, hpos⟩ = 1 := by rw [PowerBasis.basis_eq_pow]; simp
      rw [injective_iff_map_eq_zero]
      intro r hr
      have h1 : r • pb.basis ⟨0, hpos⟩ = 0 := by
        rw [hb0, Algebra.smul_def, mul_one]; exact hr
      have h2 := congrArg (fun v => pb.basis.repr v ⟨0, hpos⟩) h1
      simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
      exact h2
  · refine ⟨Units.ofPowEqOne _ p hroot hp.ne_zero, Units.val_ofPowEqOne _ _ _ _, fun a ha => ?_⟩
    set ζ : (ExtRing R p)ˣ := Units.ofPowEqOne _ p hroot hp.ne_zero
    have hζp : ζ ^ p = 1 := Units.ext (by simp [ζ])
    have hz : ∀ m : ℤ, ((ζ ^ m : (ExtRing R p)ˣ) : ExtRing R p) =
        (AdjoinRoot.root (∑ i ∈ Finset.range p, (X : R[X]) ^ i)) ^ ((m : ZMod p).val) := by
      intro m
      have hmod : (((m : ZMod p).val : ℕ) : ℤ) = m % p := ZMod.val_intCast m
      have hnn : 0 ≤ m % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
      have : ζ ^ m = ζ ^ ((m : ZMod p).val) := by
        rw [← zpow_natCast, hmod]
        exact zpow_eq_zpow_emod' m hζp
      rw [this, Units.val_pow_eq_pow_val]; simp [ζ]
    simp only [hz]
    have ha' : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h)
    have e : ∀ j : ℕ, ((a * (j : ℤ) : ℤ) : ZMod p) = (a : ZMod p) * (j : ZMod p) := by
      intro j; push_cast; ring
    simp only [e]
    rw [sum_zmod p (fun k => (AdjoinRoot.root (∑ i ∈ Finset.range p, (X : R[X]) ^ i)) ^
      ((a : ZMod p) * k).val)]
    rw [← sum_chi (R := R) p]
    exact Fintype.sum_bijective (fun k => (a : ZMod p) * k) (mulLeft_bijective₀ _ ha') _ _
      (fun _ => rfl)

theorem partB (F : Type) [Field F] [Fintype F] [DecidableEq F] (R : Type u) [CommRing R] :
      psiTr F R 0 = 1 ∧ (∀ x y : F, psiTr F R (x + y) = psiTr F R x * psiTr F R y) ∧
        ∑ x : F, psiTr F R x = 0 := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : NeZero (ringChar F) := ⟨hp.ne_zero⟩
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have hroot := root_pow (R := R) (ringChar F)
  letI := ZMod.algebra F (ringChar F)
  have hdef : ∀ x : F, psiTr F R x = (AdjoinRoot.root (∑ i ∈ Finset.range (ringChar F), (X : R[X]) ^ i)) ^
      (Algebra.trace (ZMod (ringChar F)) F x).val := fun x => rfl
  refine ⟨?_, fun x y => ?_, ?_⟩
  · rw [hdef, map_zero, ZMod.val_zero, pow_zero]
  · rw [hdef, hdef, hdef, map_add, ZMod.val_add, ← pow_mod' _ _ _ hroot, pow_add]
  · obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero : (1 : F) ≠ 0)
    rw [one_mul] at hb
    set Tr := Algebra.trace (ZMod (ringChar F)) F
    set b' : F := (Tr b)⁻¹ • b
    have hb' : Tr b' = 1 := by
      simp only [b', map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hb
    have hTk : ∀ k : ZMod (ringChar F), Tr (k • b') = k := by
      intro k; rw [map_smul, hb', smul_eq_mul, mul_one]
    let e : F ≃ {x : F // Tr x = 0} × ZMod (ringChar F) :=
      { toFun := fun x => (⟨x - Tr x • b', by rw [map_sub, hTk, sub_self]⟩, Tr x)
        invFun := fun z => z.1.1 + z.2 • b'
        left_inv := fun x => by simp
        right_inv := fun z => by
          obtain ⟨⟨y, hy⟩, k⟩ := z
          ext
          · simp [map_add, hy, hTk]
          · simp [map_add, hy, hTk] }
    rw [Fintype.sum_equiv e _ (fun z => (AdjoinRoot.root (∑ i ∈ Finset.range (ringChar F),
      (X : R[X]) ^ i)) ^ z.2.val) (fun x => hdef x), Fintype.sum_prod_type]
    simp only [sum_chi, Finset.sum_const_zero]

end CR

end SubspaceConv

open SubspaceConv SubspaceConv.CR in
theorem solution :
    (∀ (p : ℕ), p.Prime → ∀ (R : Type u) [CommRing R],
      (∃ b : Module.Basis (Fin (p - 1)) R (ExtRing R p),
        ∀ i, b i = (AdjoinRoot.root _ : ExtRing R p) ^ (i : ℕ)) ∧
      Function.Injective (algebraMap R (ExtRing R p)) ∧
      (AdjoinRoot.root _ : ExtRing R p) ^ p = 1 ∧
      ∃ ζ : (ExtRing R p)ˣ, (ζ : ExtRing R p) = AdjoinRoot.root _ ∧
        ∀ a : ℤ, ¬ (p : ℤ) ∣ a →
          ∑ j ∈ Finset.range p, ((ζ ^ (a * (j : ℤ)) : (ExtRing R p)ˣ) : ExtRing R p) = 0) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (R : Type u) [CommRing R],
      psiTr F R 0 = 1 ∧ (∀ x y : F, psiTr F R (x + y) = psiTr F R x * psiTr F R y) ∧
        ∑ x : F, psiTr F R x = 0) :=
  ⟨fun p hp R _ => partA p hp R, fun F _ _ _ R _ => partB F R⟩

#print axioms solution
