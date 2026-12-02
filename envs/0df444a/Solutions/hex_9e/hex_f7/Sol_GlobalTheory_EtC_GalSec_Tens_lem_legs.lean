-- Prove2me | solution 1 for GlobalTheory.EtC.GalSec.Tens.lem_legs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:44:14.960672+00:00
-- url     : https://prove2.me/submissions/19373aae-d06d-4598-8c81-59e5242c22ad

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdSubConjEqZero
import Definitions.hex_ee.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisLocallyConstantTupleRingTensorPowerUnivers
import Theorems.hex_c1.hex_48.Thm_GlobalTheory_EtC_GalSec_Tens_idem_spec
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
private theorem sum_prod_tens_idem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    {B : Type} [CommRing B] {k : ℕ} (g₀ : Ω →+* B) (gs : Fin k → (Ω →+* B))
    (hgs : ∀ i, (gs i).comp (algebraMap K Ω) = g₀.comp (algebraMap K Ω)) (θ : Ω) :
    ∑ t : Fin k → Tens.conj K Ω θ, ∏ i, Tens.idem (K := K) g₀ θ (gs i θ) (t i) = 1 := by
  rw [sum_pi_prod_eq_prod_sum]
  exact Finset.prod_eq_one fun i _ => (exists_unitary_diagonal_of_isHermitian g₀ (gs i) (hgs i) θ).1.complete
namespace GlobalTheory.EtC.GalSec.Tens
end GlobalTheory.EtC.GalSec.Tens
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory.EtC.GalSec
namespace GlobalTheory.EtC.GalSec.Tens
theorem _root_.solution : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (B : Type) [CommRing B] (k : ℕ) (g₀ : Ω →+* B) (gs : Fin k → (Ω →+* B)), (∀ i, (gs i).comp (algebraMap K Ω) = g₀.comp (algebraMap K Ω)) → (∀ (θ a : Ω), GlobalTheory.EtC.GalSec.Tens.lev g₀ gs θ (GlobalTheory.EtC.GalSec.legHom K Ω k 0 a) = g₀ a) ∧ ∀ (i : Fin k) (a : Ω), GlobalTheory.EtC.GalSec.Tens.lev g₀ gs a (GlobalTheory.EtC.GalSec.legHom K Ω k i.succ a) = gs i a := by
  intro K Ω _ _ _ _ B _ k g₀ gs hgs
  classical
  refine ⟨fun θ a => ?_, fun i a => ?_⟩
  · have h0 : legHom K Ω k 0 a = LocallyConstant.const _ a := rfl
    simp only [Tens.lev, h0, LocallyConstant.coe_const, Function.const_apply]
    rw [← Finset.mul_sum, sum_prod_tens_idem g₀ gs hgs θ, mul_one]
  · have h1 : legHom K Ω k i.succ a = coord K Ω k i a := by simp [legHom]
    have hp : ∀ t : Fin k → Tens.conj K Ω a, (Tens.pick K Ω k a (fun j => (t j : Ω)) i) a = t i :=
      fun t => Tens.pick_spec (K := K) k a _ (fun j => (t j).2) i
    simp only [Tens.lev, h1, coord_apply, hp]
    have hfac : ∀ t : Fin k → Tens.conj K Ω a,
        g₀ (t i : Ω) * ∏ j, Tens.idem (K := K) g₀ a (gs j a) (t j) =
          ∏ j, (if j = i then g₀ (t j : Ω) else 1) * Tens.idem (K := K) g₀ a (gs j a) (t j) := by
      intro t
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl fun t _ => hfac t,
      sum_pi_prod_eq_prod_sum (fun (j : Fin k) (s : Tens.conj K Ω a) => (if j = i then g₀ (s : Ω) else 1) * Tens.idem (K := K) g₀ a (gs j a) s)]
    rw [Finset.prod_eq_single i]
    · simp only [if_true]
      exact (exists_unitary_diagonal_of_isHermitian g₀ (gs i) (hgs i) a).2.2.symm
    · intro j _ hj
      simp only [if_neg hj, one_mul]
      exact (exists_unitary_diagonal_of_isHermitian g₀ (gs j) (hgs j) a).1.complete
    · intro h; exact absurd (Finset.mem_univ i) h
end GlobalTheory.EtC.GalSec.Tens
