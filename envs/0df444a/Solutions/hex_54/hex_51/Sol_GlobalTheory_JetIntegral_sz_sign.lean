-- Prove2me | solution 1 for GlobalTheory.JetIntegral.sz_sign
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T01:45:46.289816+00:00
-- url     : https://prove2.me/submissions/6b999f55-67d0-4695-ba3e-33d5d325dbc4

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodConstantEqOfCardCmType
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicValNonneg
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD)
open GlobalTheory GlobalTheory.JetIntegral
variable {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}
theorem solution (ε : ℤˣ) : Sz l lam 0 (((ε : ℤ) : ℂ)⁻¹) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have hm : (((((1 : ℤˣ) : ℤ) : ℂ))⁻¹) ∈ algebraicClosure ℚ ℂ := by simpa using one_mem (algebraicClosure ℚ ℂ)
    refine ⟨hm, ?_⟩
    have e : (⟨_, hm⟩ : algebraicClosure ℚ ℂ) = 1 := by apply Subtype.ext; simp
    rw [e, map_one, norm_one, Real.rpow_zero]
  · have hm : (((((-1 : ℤˣ) : ℤ) : ℂ))⁻¹) ∈ algebraicClosure ℚ ℂ := by
      simpa using neg_mem (one_mem (algebraicClosure ℚ ℂ))
    refine ⟨hm, ?_⟩
    have e : (⟨_, hm⟩ : algebraicClosure ℚ ℂ) = -1 := by apply Subtype.ext; simp
    rw [e, map_neg, map_one, norm_neg, norm_one, Real.rpow_zero]
