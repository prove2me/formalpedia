-- Prove2me | solution 1 for KedlayaUmans.FrobeniusLift.frobenius_congruence
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:06:01.555667+00:00
-- url     : https://prove2.me/submissions/46bac77d-4550-4b29-a2df-b4b2fd4a7396

import Mathlib
import Definitions.hex_9b.hex_d7.Def_KedlayaUmans_FrobeniusLift_Setup
import Definitions.hex_81.hex_70.Def_KedlayaUmans_FrobeniusLift_LiftProject

open Polynomial

namespace KUSolFC
open KedlayaUmans.FrobeniusLift

lemma eta_pow_h (p : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) [Fact (Irreducible P)]
    (η : K p P) : η ^ (h p P) = η := by
  have hP0 : P ≠ 0 := (Fact.out : Irreducible P).ne_zero
  let pb := AdjoinRoot.powerBasis hP0
  have : Module.Finite (ZMod p) (K p P) := PowerBasis.finite pb
  have : Finite (K p P) := Module.finite_of_finite (ZMod p)
  let _ : Fintype (K p P) := Fintype.ofFinite _
  have hcard : Fintype.card (K p P) = p ^ P.natDegree := by
    rw [Module.card_fintype pb.basis, ZMod.card]
    simp [pb, AdjoinRoot.powerBasis_dim]
  have := FiniteField.pow_card η
  rw [hcard] at this
  exact this

end KUSolFC

open KedlayaUmans.FrobeniusLift in
theorem solution (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [CharP F p]
    (P : (ZMod p)[X]) [Fact (Irreducible P)]
    (η : K p P) (hη : IsPrimitiveRoot η (h p P - 1)) :
    sigma p F P 1 (ι p F P η) = ι p F P η ∧
      ∀ (g : (R p F P)[X]) (i : ℕ),
        AdjoinRoot.mk (E p F P η) (g ^ (h p P ^ i)) =
          AdjoinRoot.mk (E p F P η) ((g.map (sigma p F P i)).comp (C (ι p F P η ^ i) * X)) := by
  have hfix : sigma p F P 1 (ι p F P η) = ι p F P η := by
    unfold sigma
    rw [iterateFrobenius_def, mul_one, ← map_pow]
    congr 1
    exact KUSolFC.eta_pow_h p P η
  refine ⟨hfix, ?_⟩
  have hfix' : (ι p F P η) ^ (h p P) = ι p F P η := by
    rw [← map_pow, KUSolFC.eta_pow_h p P η]
  set mk := AdjoinRoot.mk (E p F P η)
  -- X^h ≡ ι η * X
  have hXh : mk (X ^ h p P) = mk (C (ι p F P η) * X) := by
    have hh1 : 1 ≤ h p P := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have : (X : (R p F P)[X]) ^ h p P = X * X ^ (h p P - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this, map_mul, map_mul]
    have hE : mk (X ^ (h p P - 1)) = mk (C (ι p F P η)) := by
      apply AdjoinRoot.mk_eq_mk.mpr
      unfold E; exact dvd_refl _
    rw [hE, mul_comm]
  have hXi : ∀ i : ℕ, mk (X ^ (h p P ^ i)) = mk (C (ι p F P η ^ i) * X) := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, map_pow, ih, ← map_pow, mul_pow, ← C_pow, ← pow_mul,
        map_mul, hXh, mul_comm k, pow_mul, hfix', ← map_mul, ← mul_assoc, ← C_mul, pow_succ]
  intro g i
  have hexp : g ^ (h p P ^ i) =
      (g.map (sigma p F P i)).comp (X ^ (h p P ^ i)) := by
    have := map_iterateFrobenius_expand p g (P.natDegree * i)
    unfold sigma
    have hhi : h p P ^ i = p ^ (P.natDegree * i) := by unfold h; rw [pow_mul]
    rw [hhi, ← this, expand_eq_comp_X_pow, Polynomial.map_comp]
    simp
  rw [hexp, comp, comp, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hXi]
