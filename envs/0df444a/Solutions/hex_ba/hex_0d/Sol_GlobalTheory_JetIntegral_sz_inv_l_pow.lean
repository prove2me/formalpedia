-- Prove2me | solution 1 for GlobalTheory.JetIntegral.sz_inv_l_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T02:33:22.297497+00:00
-- url     : https://prove2.me/submissions/01056f4c-4942-4ad3-b3c1-e24301796c6d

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
theorem solution (n : ℕ) : Sz l lam (n : ℝ) (((l : ℂ) ^ n)⁻¹) := by
  have hm : ((l : ℂ) ^ n)⁻¹ ∈ algebraicClosure ℚ ℂ := inv_mem (pow_mem (natCast_mem _ l) n)
  refine ⟨hm, ?_⟩
  have e : (⟨((l : ℂ) ^ n)⁻¹, hm⟩ : algebraicClosure ℚ ℂ) = ((l : algebraicClosure ℚ ℂ) ^ n)⁻¹ := by
    apply Subtype.ext; simp
  have hp : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
    have h1 : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
    rw [← h1, PadicComplex.norm_extends', Padic.norm_p]
  rw [e, map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, hp, inv_pow, inv_inv, Real.rpow_natCast]
