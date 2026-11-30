-- Prove2me | solution 1 for GlobalTheory.ConjPoly.conj_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:19:37.481404+00:00
-- url     : https://prove2.me/submissions/5ac25993-d363-4d61-9c6c-3b81630ef818

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_1e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IotaOQContinuousInjective
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_b9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCompatibleConjugationRepresentation
import Theorems.hex_5c.hex_3c.Thm_GlobalTheory_ConjPoly_charpoly_conj
import Theorems.hex_cd.hex_61.Thm_GlobalTheory_ConjPoly_chi_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9a.hex_86.Thm_GlobalTheory_AntiLAdic_conjHom_apply
import Theorems.hex_46.hex_93.Thm_GlobalTheory_AntiRamConj_cc_symm_algebraMap_host
import Theorems.hex_12.hex_d1.Thm_GlobalTheory_TypeLeaf_iotaOQ_continuous_injective
import Theorems.hex_b5.hex_5e.Thm_ReciprocityTheory_Gal_cyc_eq_one_of_mem_Ine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.AntiRamConj GlobalTheory.AntiLAdic
open GlobalTheory GlobalTheory.ConjPoly
namespace GlobalTheory.ConjPoly
theorem _root_.solution : ∀ D : D7, FrobDense D → ∀ (i : D.nd.Loc) (π : D.naut.CG D.R.r) (ρ : G D.host.E D.nd.Om →* GL (Fin D.R.r) (D.nd.O i)), D.naut.csd π → IsRepOfSig D.nd D.naut i [⟨D.R.r, π, 1⟩] ρ → ∀ (w : PlE D.host) (B : ValuationSubring D.nd.Om), w ∉ placesOver D.host.E (D.nd.l i) → IsPlaceOver (F := D.host.E) B w → ∀ s ∈ Ine (F := D.host.E) B, ∀ s' : G D.host.E D.nd.Om, (∀ y, s' (D.ntw.cc y) = D.ntw.cc (s y)) → ((ρ s' : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i)).charpoly = ((ρ s⁻¹ : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i)).charpoly ∧ D.nd.chi i 1 s' = D.nd.chi i 1 s⁻¹ := by
  intro D hD i π ρ hπ hρ w B hw hB s hs s' hs'
  have hc : ∀ x : D.host.E, ∃ y : D.host.E,
      D.ntw.cc.symm (algebraMap D.host.E D.nd.Om x) = algebraMap D.host.E D.nd.Om y :=
    fun x => ⟨_, cc_symm_algebraMap_host D x⟩
  obtain rfl : s' = conjHom D.ntw.cc hc s := by
    ext y
    rw [conjHom_apply, ← hs', RingEquiv.apply_symm_apply]
  have hε : cyc D.host.E D.nd.Om (D.nd.l i) s = 1 := cyc_eq_one_of_mem_Ine hw hB hs
  have hι := (iotaOQ_continuous_injective D i).2
  constructor
  · have h := charpoly_conj D hD i π ρ hπ hρ hc s
    rw [hε, Units.val_one, one_zpow, one_smul, Matrix.charpoly_map, Matrix.charpoly_map] at h
    exact Polynomial.map_injective _ hι h
  · have h := chi_conj D hD i hc s
    rw [hε, Units.val_one, one_zpow, ← map_mul, ← map_one (iotaOQ D.nd D.naut i), ← Units.val_mul] at h
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_left (Units.ext (hι h))
end GlobalTheory.ConjPoly
