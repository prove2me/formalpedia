-- Prove2me | solution 1 for GlobalTheory.EtC.GalSec.Tens.lem_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:44:11.121151+00:00
-- url     : https://prove2.me/submissions/94de1ff5-ce0d-4589-924e-017f6b5dd395

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdSubConjEqZero
import Definitions.hex_ee.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisLocallyConstantTupleRingTensorPowerUnivers
import Theorems.hex_81.hex_be.Thm_GlobalTheory_EtC_GalSec_Tens_apply_mem_conj
import Theorems.hex_c1.hex_48.Thm_GlobalTheory_EtC_GalSec_Tens_idem_spec
import Theorems.hex_0b.hex_c0.Thm_GlobalTheory_EtC_GalSec_Tens_mem_conj_iff
import Theorems.hex_c7.hex_f5.Thm_GlobalTheory_EtC_GalSec_Tens_pick_spec
import Theorems.hex_3a.hex_61.Thm_GlobalTheory_EtC_GalSec_Tens_prod_sub_conj_eq_zero
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec
private theorem exists_unitary_diagonal_of_isHermitian {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    {B : Type} [CommRing B] (g₀ σ' : Ω →+* B)
    (h : σ'.comp (algebraMap K Ω) = g₀.comp (algebraMap K Ω)) (θ : Ω) :
    CompleteOrthogonalIdempotents (Tens.idem (K := K) g₀ θ (σ' θ)) ∧
      (∀ s : Tens.conj K Ω θ, σ' θ * Tens.idem (K := K) g₀ θ (σ' θ) s = g₀ s * Tens.idem (K := K) g₀ θ (σ' θ) s) ∧
      σ' θ = ∑ s : Tens.conj K Ω θ, g₀ s * Tens.idem (K := K) g₀ θ (σ' θ) s :=
  Tens.idem_spec (K := K) g₀ θ (σ' θ) (Tens.prod_sub_conj_eq_zero (K := K) g₀ σ' h θ)
private theorem sum_pi_prod_eq_prod_sum {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [CommSemiring R]
    (f : ι → κ → R) : ∑ t : ι → κ, ∏ i, f i (t i) = ∏ i, ∑ s, f i s := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem polynomial_eval_eq_sum_eval_mul_idempotent {ι B : Type} [Fintype ι] [CommRing B] (e : ι → B) (he : ∑ i, e i = 1)
    (c : ι → B) (b : B) (hb : ∀ i, b * e i = c i * e i) (q : Polynomial B) :
    q.eval b = ∑ i, q.eval (c i) * e i := by
  have key : ∀ i, q.eval b * e i = q.eval (c i) * e i := by
    intro i
    refine Polynomial.induction_on' q (fun p r hp hr => ?_) (fun n a => ?_)
    · simp only [Polynomial.eval_add, add_mul, hp, hr]
    · have hpow : ∀ m : ℕ, b ^ m * e i = c i ^ m * e i := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          calc b ^ (m + 1) * e i = b ^ m * (b * e i) := by ring
            _ = b ^ m * (c i * e i) := by rw [hb i]
            _ = c i * (b ^ m * e i) := by ring
            _ = c i * (c i ^ m * e i) := by rw [ih]
            _ = c i ^ (m + 1) * e i := by ring
      simp only [Polynomial.eval_monomial]
      rw [mul_assoc, hpow n, ← mul_assoc]
  calc q.eval b = q.eval b * ∑ i, e i := by rw [he, mul_one]
    _ = ∑ i, q.eval (c i) * e i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => key i
private theorem mul_prod_eval_sub_eq_eval_C_mul_prod {ι B : Type} [CommRing B] (S : Finset ι) (a : B) (c : ι → B)
    (P : Polynomial B) (y : B) :
    a * ∏ j ∈ S, (P.eval y - c j) =
      (Polynomial.C a * ∏ j ∈ S, (P - Polynomial.C (c j))).eval y := by
  simp [Polynomial.eval_prod]
private theorem tens_idem_self {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : Type} [CommRing B]
    (g₀ : Ω →+* B) (θ r : Ω) (hr : r ∈ Tens.conj K Ω θ) :
    Tens.idem (K := K) g₀ θ (g₀ r) ⟨r, hr⟩ = 1 := by
  classical
  unfold Tens.idem
  simp only [← map_sub, ← map_prod, ← map_mul]
  rw [inv_mul_cancel₀, map_one]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun e => ?_
  exact Finset.ne_of_mem_erase hj (Subtype.ext e.symm)
private theorem tens_idem_of_ne {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {B : Type} [CommRing B]
    (g₀ : Ω →+* B) (θ r : Ω) (hr : r ∈ Tens.conj K Ω θ) (s : Tens.conj K Ω θ)
    (h : (⟨r, hr⟩ : Tens.conj K Ω θ) ≠ s) :
    Tens.idem (K := K) g₀ θ (g₀ r) s = 0 := by
  classical
  unfold Tens.idem
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := ⟨r, hr⟩) ?_ (sub_self _))
  exact Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
namespace GlobalTheory.EtC.GalSec.Tens
end GlobalTheory.EtC.GalSec.Tens
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec
namespace GlobalTheory.EtC.GalSec.Tens
theorem _root_.solution : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (B : Type) [CommRing B] (k : ℕ) (g₀ : Ω →+* B) (gs : Fin k → (Ω →+* B)), (∀ i, (gs i).comp (algebraMap K Ω) = g₀.comp (algebraMap K Ω)) → ∀ (θ θ' : Ω) (φ : GlobalTheory.EtC.GalSec.LCRing K Ω k), θ ∈ IntermediateField.adjoin K {θ'} → GlobalTheory.EtC.GalSec.Tens.DependsOn K Ω k θ φ → GlobalTheory.EtC.GalSec.Tens.lev g₀ gs θ φ = GlobalTheory.EtC.GalSec.Tens.lev g₀ gs θ' φ := by
  intro K Ω _ _ _ _ B _ k g₀ gs hgs θ θ' φ hθ hφ
  classical
  have hθ' : θ ∈ Algebra.adjoin K {θ'} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic θ')]
    exact hθ
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hθ'
  obtain ⟨p, hp⟩ := hθ'
  replace hp : Polynomial.aeval θ' p = θ := hp
  have hπ : ∀ s' : Tens.conj K Ω θ', Polynomial.aeval (s' : Ω) p ∈ Tens.conj K Ω θ := by
    intro s'
    obtain ⟨σ, hσ⟩ := (Tens.mem_conj_iff θ' s').mp s'.2
    have e1 : Polynomial.aeval (σ θ') p = σ (Polynomial.aeval θ' p) :=
      Polynomial.aeval_algHom_apply (σ : Ω →ₐ[K] Ω) θ' p
    rw [← hσ, e1, hp]
    exact Tens.apply_mem_conj θ σ
  have hrel : ∀ (i : Fin k) (s : Tens.conj K Ω θ), Tens.idem (K := K) g₀ θ (gs i θ) s =
      ∑ s' : Tens.conj K Ω θ', if (⟨Polynomial.aeval (s' : Ω) p, hπ s'⟩ : Tens.conj K Ω θ) = s then
        Tens.idem (K := K) g₀ θ' (gs i θ') s' else 0 := by
    intro i s
    obtain ⟨hco, hmul, -⟩ := exists_unitary_diagonal_of_isHermitian g₀ (gs i) (hgs i) θ'
    have hb : gs i θ = (p.map (g₀.comp (algebraMap K Ω))).eval (gs i θ') := by
      rw [← hp, Polynomial.aeval_def, Polynomial.hom_eval₂, hgs i, Polynomial.eval_map]
    have hs' : ∀ s' : Tens.conj K Ω θ', (p.map (g₀.comp (algebraMap K Ω))).eval (g₀ s') =
        g₀ (Polynomial.aeval (s' : Ω) p) := by
      intro s'
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval_map]
    obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial B, ∀ y, Tens.idem (K := K) g₀ θ
        ((p.map (g₀.comp (algebraMap K Ω))).eval y) s = Q.eval y := by
      unfold Tens.idem
      exact ⟨_, fun y => mul_prod_eval_sub_eq_eval_C_mul_prod _ _ (fun j : Tens.conj K Ω θ => g₀ (j : Ω)) _ y⟩
    rw [hb, hQ, polynomial_eval_eq_sum_eval_mul_idempotent _ hco.complete (fun s' => g₀ s') _ (fun s' => hmul s')]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← hQ, hs']
    split_ifs with h
    · subst h
      rw [tens_idem_self g₀ θ _ (hπ s'), one_mul]
    · rw [tens_idem_of_ne g₀ θ _ (hπ s') s h, zero_mul]
  have hsum : ∀ t : Fin k → Tens.conj K Ω θ, ∏ i, Tens.idem (K := K) g₀ θ (gs i θ) (t i) =
      ∑ t' : Fin k → Tens.conj K Ω θ', if (fun i => (⟨Polynomial.aeval (t' i : Ω) p, hπ (t' i)⟩ :
        Tens.conj K Ω θ)) = t then ∏ i, Tens.idem (K := K) g₀ θ' (gs i θ') (t' i) else 0 := by
    intro t
    rw [Finset.prod_congr rfl fun i _ => hrel i (t i), ← sum_pi_prod_eq_prod_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    simp only [Finset.prod_ite_zero, funext_iff, Finset.mem_univ, true_implies]
  have key : ∀ t' : Fin k → Tens.conj K Ω θ',
      φ (Tens.pick K Ω k θ (fun i => Polynomial.aeval (t' i : Ω) p)) =
        φ (Tens.pick K Ω k θ' (fun i => (t' i : Ω))) := by
    intro t'
    apply hφ
    intro i
    rw [Tens.pick_spec (K := K) k θ _ (fun j => hπ (t' j)) i, ← hp]
    have e2 := Polynomial.aeval_algHom_apply
      ((Tens.pick K Ω k θ' (fun j => (t' j : Ω)) i : Ω ≃ₐ[K] Ω) : Ω →ₐ[K] Ω) θ' p
    have e3 : (Tens.pick K Ω k θ' (fun j => (t' j : Ω)) i) θ' = t' i :=
      Tens.pick_spec (K := K) k θ' _ (fun j => (t' j).2) i
    rw [show ((Tens.pick K Ω k θ' (fun j => (t' j : Ω)) i : Ω ≃ₐ[K] Ω) : Ω →ₐ[K] Ω) θ' = t' i from e3] at e2
    exact e2
  unfold Tens.lev
  simp only [hsum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, key]
end GlobalTheory.EtC.GalSec.Tens
