-- Prove2me | solution 1 for GlobalTheory.CMSkewUnit.cm_exists_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:53:47.763253+00:00
-- url     : https://prove2.me/submissions/55cfe558-32b6-4e81-9248-3191bd95300c

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_d1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCmSkewElementUnitAtFinitePlace
import Theorems.hex_d9.hex_03.Thm_GlobalTheory_CMSkewUnit_cm_sigma_sigma
import Theorems.hex_22.hex_60.Thm_GlobalTheory_CMSkewUnit_cm_exists_moved

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.CMSkewUnit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CMSkewUnit
theorem _root_.solution (σ : E →ₐ[F] E) (h : IsCMExt F E σ) : ∃ δ : E, δ ≠ 0 ∧ σ δ = -δ := by
  obtain ⟨x, hx⟩ := cm_exists_moved σ h
  refine ⟨x - σ x, sub_ne_zero.2 (Ne.symm hx), ?_⟩
  rw [map_sub, cm_sigma_sigma σ h]; ring
end GlobalTheory.CMSkewUnit
