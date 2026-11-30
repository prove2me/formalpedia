-- Prove2me | solution 1 for GlobalTheory.K4.TopUnits.mem_ringOfIntegers_of_hol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:44:13.735753+00:00
-- url     : https://prove2.me/submissions/58c2dbe5-7efd-4602-8b8d-c484069550b9

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVector
import Definitions.hex_3d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerNeZeroStatement
import Definitions.hex_dc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvariantPrincipalCongruenceStatement
import Definitions.hex_5c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTowerStatement
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_39.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRingOfIntegersOfHol
import Theorems.hex_50.hex_a1.Thm_GlobalTheory_K4_TopUnits_finite_conj
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_9e.hex_5a.Thm_GlobalTheory_T_slTwo_invariant_holomorphic_mem_adjoin_jInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Polynomial
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.TopUnits
open GlobalTheory.KZ GlobalTheory.Sieg
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.K4.TopUnits
theorem _root_.solution [IsAlgClosure ℚ Ω] (X : Tower Ω ε) {M : ℕ} (hM : M ≠ 0) {f : X.K} (hf : f ∈ topL X M)
    (hh : ∀ γ : SL(2, ℤ), X.sl (ofSL γ) f ∈ holSub X) :
    letI := algPoly X (CongruenceSubgroup.Gamma M)
    (⟨f, hf⟩ : topL X M) ∈ FunctionField.ringOfIntegers Ω (topL X M) := by
  letI := algPoly X (CongruenceSubgroup.Gamma M)
  classical
  set s : Finset X.K := (finite_conj X hM hf).toFinset with hs
  have hmem : ∀ g, g ∈ s ↔ ∃ γ : SL(2, ℤ), X.sl (ofSL γ) f = g := fun g => by simp [hs]
  set P : Polynomial X.K := ∏ g ∈ s, (Polynomial.X - C g) with hP
  have hmon : P.Monic := monic_prod_of_monic _ _ fun g _ => monic_X_sub_C g
  have hhol : ∀ n, P.coeff n ∈ holSub X := by
    have h1 : P ∈ Polynomial.liftsRing (holSub X).subtype := by
      refine Subring.prod_mem _ fun g hg => ?_
      obtain ⟨γ, rfl⟩ := (hmem g).1 hg
      exact ⟨Polynomial.X - C ⟨_, hh γ⟩, by simp⟩
    intro n
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts P).1 ((Polynomial.lifts_iff_liftsRing _ P).2 h1) n
    rw [← hy]
    exact y.2
  have hinv : ∀ (γ : SL(2, ℤ)) n, X.sl (ofSL γ) (P.coeff n) = P.coeff n := by
    intro γ n
    have e : P.map (X.sl (ofSL γ) : X.K →+* X.K) = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      refine Finset.prod_nbij (fun g => X.sl (ofSL γ) g) (fun g hg => ?_) (fun a _ b _ h => (X.sl (ofSL γ)).injective h)
        (fun g hg => ?_) (fun g _ => rfl)
      · obtain ⟨δ, rfl⟩ := (hmem g).1 hg
        exact (hmem _).2 ⟨δ * γ, by rw [map_mul, X.sl_mul]⟩
      · obtain ⟨δ, rfl⟩ := (hmem g).1 hg
        refine ⟨X.sl (ofSL (δ * γ⁻¹)) f, (hmem _).2 ⟨_, rfl⟩, ?_⟩
        show X.sl (ofSL γ) _ = _
        rw [← X.sl_mul, ← map_mul, inv_mul_cancel_right]
    have := congrArg (fun Q => Polynomial.coeff Q n) e
    simpa only [Polynomial.coeff_map, RingHom.coe_coe] using this
  let A : (Polynomial Ω) →+* X.K := (Polynomial.aeval X.jK : (Polynomial Ω) →ₐ[Ω] X.K)
  have hl : P ∈ Polynomial.lifts A := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have h := GlobalTheory.T.slTwo_invariant_holomorphic_mem_adjoin_jInvariant ε X ε.injective (X.j_hol.imp fun _ h => h.symm) _ (fun γ => hinv γ n) (hhol n)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    exact h
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hmon
  refine ⟨q, hqm, ?_⟩
  apply (topL X M).subtype.injective
  have eA : (topL X M).subtype.comp (algebraMap (Polynomial Ω) (topL X M)) = A := RingHom.ext fun p => coe_jPoly X _ p
  rw [Polynomial.hom_eval₂, eA, map_zero, ← Polynomial.eval_map, hq, hP, Polynomial.eval_prod]
  refine Finset.prod_eq_zero ((hmem f).2 ⟨1, by rw [map_one, X.sl_one]⟩) ?_
  simp
end GlobalTheory.K4.TopUnits
