-- Prove2me | solution 1 for GlobalTheory.DoubleAnnihilator.endo_on_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:40:50.483238+00:00
-- url     : https://prove2.me/submissions/74bf4dff-5861-424e-b377-a5d4df821a5f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_c1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallAnnihilatorAnnihilatorFieldModInteger
import Theorems.hex_b4.hex_8c.Thm_GlobalTheory_DoubleAnnihilator_mk_eq_zero_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.DoubleAnnihilator
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
local notation "QE" => LL ⧸ LinearMap.range (Algebra.linearMap O LL)
namespace GlobalTheory.DoubleAnnihilator
theorem _root_.solution (ℓ : O) (hℓ : algebraMap O LL ℓ ≠ 0) (h : QE →ₗ[O] QE) (n : ℕ) :
    ∃ c : O, ∀ e : QE, ℓ ^ n • e = 0 → h e = c • e := by
  set w : LL := (algebraMap O LL ℓ ^ n)⁻¹ with hw_def
  have hw : algebraMap O LL ℓ ^ n * w = 1 := mul_inv_cancel₀ (pow_ne_zero _ hℓ)
  set u : QE := Submodule.Quotient.mk w with hu_def
  have key : ∀ e : QE, ℓ ^ n • e = 0 → ∃ b : O, e = b • u := by
    intro e he
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ e
    rw [← Submodule.Quotient.mk_smul, mk_eq_zero_iff] at he
    obtain ⟨b, hb⟩ := he
    refine ⟨b, ?_⟩
    rw [hu_def, ← Submodule.Quotient.mk_smul]
    congr 1
    rw [Algebra.smul_def, hb, Algebra.smul_def, map_pow]
    calc z = (algebraMap O LL ℓ ^ n * w) * z := by rw [hw, one_mul]
      _ = _ := by ring
  have hu : ℓ ^ n • u = 0 := by
    rw [hu_def, ← Submodule.Quotient.mk_smul, mk_eq_zero_iff]
    exact ⟨1, by rw [map_one, Algebra.smul_def, map_pow, hw]⟩
  obtain ⟨c, hc⟩ := key (h u) (by rw [← map_smul, hu, map_zero])
  refine ⟨c, fun e he => ?_⟩
  obtain ⟨b, rfl⟩ := key e he
  rw [map_smul, hc, smul_comm]
end GlobalTheory.DoubleAnnihilator
