-- Prove2me | solution 1 for GlobalTheory.AdelicU.absFin_tmul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:38:31.434145+00:00
-- url     : https://prove2.me/submissions/d81025c2-c5d9-49ac-a163-d976dcc77b10

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_80.hex_0e.Thm_GlobalTheory_AdelicU_absBar_le_one_of_monic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.AdelicU
theorem _root_.solution (a : Fv F v) (x : 𝓞 E) : absFin F v (a ⊗ₜ[F] (x : E)) ≤ ‖a‖₊ := (absFin_le_iff F v).2 fun τ => by
  have hx2 : IsIntegral ℤ (x : E) := x.2
  obtain ⟨p, hp, hpx⟩ := hx2
  have h0 := congrArg (τ : E →+* FvBar F v) hpx
  rw [Polynomial.hom_eval₂, map_zero, RingHom.ext_int ((τ : E →+* FvBar F v).comp _) (Int.castRingHom _)] at h0
  rw [finEmb_tmul, absBar_mul, absBar_algebraMap]
  exact mul_le_of_le_one_right zero_le (absBar_le_one_of_monic F v p hp h0)
end GlobalTheory.AdelicU
