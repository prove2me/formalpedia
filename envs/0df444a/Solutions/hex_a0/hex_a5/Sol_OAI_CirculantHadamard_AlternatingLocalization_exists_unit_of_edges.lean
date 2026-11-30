-- Prove2me | solution 1 for OAI.CirculantHadamard.AlternatingLocalization.exists_unit_of_edges
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T10:08:31.750194+00:00
-- url     : https://prove2.me/submissions/5a2e1e9e-a969-4c72-a932-7aa4110a3c91

import Mathlib
import Definitions.hex_ba.hex_8a.Def_CirculantHadamard
import Definitions.hex_05.hex_b1.Def_OAI_LinearAlgebra_CirculantHadamard_Basic
import Definitions.hex_2b.hex_35.Def_OAI_LinearAlgebra_CirculantHadamard_Witnesses
import Definitions.hex_d4.hex_29.Def_OAI_LinearAlgebra_CirculantHadamard_MatrixBridge
import Definitions.hex_ef.hex_0d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicRing
import Definitions.hex_1d.hex_30.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicNorm
import Definitions.hex_c9.hex_96.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjection
import Definitions.hex_bd.hex_87.Def_OAI_LinearAlgebra_CirculantHadamard_LocalDVR
import Definitions.hex_9a.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_IntegerTwoLocal
import Definitions.hex_41.hex_e2.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluation
import Definitions.hex_62.hex_51.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicPolynomial
import Definitions.hex_8b.hex_3c.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedConjugation
import Definitions.hex_16.hex_50.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicIntegerEvaluation
import Definitions.hex_50.hex_53.Def_OAI_LinearAlgebra_CirculantHadamard_DyadicRemainder
import Definitions.hex_b8.hex_11.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedEisenstein
import Definitions.hex_9c.hex_b3.Def_OAI_LinearAlgebra_CirculantHadamard_RamifiedLocal
import Definitions.hex_ea.hex_84.Def_OAI_LinearAlgebra_CirculantHadamard_OrderHalving
import Definitions.hex_7b.hex_37.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryBlocks
import Definitions.hex_ed.hex_7f.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryCoefficients
import Definitions.hex_01.hex_5e.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicRings
import Definitions.hex_79.hex_77.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeComponents
import Definitions.hex_e9.hex_ea.Def_OAI_LinearAlgebra_CirculantHadamard_PrimeCharacterEvaluations
import Definitions.hex_4e.hex_6c.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryEvaluation
import Definitions.hex_a1.hex_f9.Def_OAI_LinearAlgebra_CirculantHadamard_LocalizationMaps
import Definitions.hex_7e.hex_a2.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalization
import Definitions.hex_0f.hex_b0.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalRing
import Definitions.hex_c4.hex_c9.Def_OAI_LinearAlgebra_CirculantHadamard_AlternatingProducts
import Definitions.hex_0a.hex_6a.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryProductTransport
import Definitions.hex_fc.hex_46.Def_OAI_LinearAlgebra_CirculantHadamard_FirstOrderResidue
import Definitions.hex_53.hex_b8.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryResidue
import Definitions.hex_4c.hex_6c.Def_OAI_LinearAlgebra_CirculantHadamard_BinaryLocalFamily
import Definitions.hex_38.hex_0b.Def_OAI_LinearAlgebra_CirculantHadamard_ResidueOneAssociation
import Definitions.hex_dc.hex_ec.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicLocalBase
import Definitions.hex_4a.hex_01.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicAwayLocal
import Definitions.hex_3a.hex_09.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicProjectionPolynomial
import Definitions.hex_d2.hex_2d.Def_OAI_LinearAlgebra_CirculantHadamard_CyclicEvaluationAt
import Definitions.hex_55.hex_83.Def_OAI_LinearAlgebra_CirculantHadamard_CyclotomicProjection
import Definitions.hex_4f.hex_40.Def_OAI_LinearAlgebra_CirculantHadamard_LocalComparison
import Definitions.hex_7b.hex_08.Def_OAI_LinearAlgebra_CirculantHadamard_CoefficientEvaluation
import Definitions.hex_cb.hex_10.Def_OAI_LinearAlgebra_CirculantHadamard_AlternatingLocalization

open OAI OAI.CirculantHadamard OAI.CirculantHadamard.AlternatingLocalization
universe uR uK uAZero uS uL uI uk
open scoped BigOperators
variable {I : Type uI} {R : Type uR} {K : Type uK} {k : Type uk} [DecidableEq I] [CommRing R] [Field K] [Field k]
theorem solution (f : R →+* K) (res : R →+* k)
    (t : Finset I) (p : I) (hp : p ∈ t) (x : Finset I → K)
    (hedge : ∀ S ∈ (t.erase p).powerset, ∃ v : Rˣ,
      f (v : R) = x (insert p S) / x S ∧ res (v : R) = 1) :
    ∃ v : Rˣ, f (v : R) = alternatingProduct t x ∧ res (v : R) = 1 := by
  choose! v hv1 hv2 using hedge
  have key : ∀ w : Rˣ, ∀ n : ℤ, f ((w ^ n : Rˣ) : R) = (f (w : R)) ^ n := by
    intro w n
    have : f ((w ^ n : Rˣ) : R) = ((Units.map (f : R →* K) (w ^ n) : Kˣ) : K) := rfl
    rw [this, map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  have key2 : ∀ w : Rˣ, ∀ n : ℤ, res ((w ^ n : Rˣ) : R) = (res (w : R)) ^ n := by
    intro w n
    have : res ((w ^ n : Rˣ) : R) = ((Units.map (res : R →* k) (w ^ n) : kˣ) : k) := rfl
    rw [this, map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  set s := t.erase p with hs
  have hps : p ∉ s := Finset.notMem_erase p t
  have ht : t = insert p s := (Finset.insert_erase hp).symm
  refine ⟨∏ S ∈ s.powerset, (v S) ^ (-subsetSign S), ?_, ?_⟩
  · rw [Units.coe_prod, map_prod]
    unfold alternatingProduct
    rw [ht, Finset.powerset_insert, Finset.prod_union, Finset.prod_image, ← Finset.prod_mul_distrib]
    · refine Finset.prod_congr rfl fun S hS => ?_
      rw [key, hv1 S hS]
      have hpS : p ∉ S := fun h => hps (Finset.mem_powerset.1 hS h)
      have : subsetSign (insert p S) = -subsetSign S := by
        simp [subsetSign, Finset.card_insert_of_notMem hpS, pow_succ]
      rw [this, div_zpow, zpow_neg, zpow_neg]
      rw [div_eq_mul_inv, inv_inv, mul_comm]
    · intro S₁ h₁ S₂ h₂ h
      have h1 : p ∉ S₁ := fun h' => hps (Finset.mem_powerset.1 h₁ h')
      have h2 : p ∉ S₂ := fun h' => hps (Finset.mem_powerset.1 h₂ h')
      rw [← Finset.erase_insert h1, ← Finset.erase_insert h2]
      exact congrArg (fun T => Finset.erase T p) h
    · rw [Finset.disjoint_left]
      intro S h1 h2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.1 h2
      exact hps (Finset.mem_powerset.1 h1 (Finset.mem_insert_self p T))
  · rw [Units.coe_prod, map_prod]
    refine Finset.prod_eq_one fun S hS => ?_
    rw [key2, hv2 S hS, one_zpow]
