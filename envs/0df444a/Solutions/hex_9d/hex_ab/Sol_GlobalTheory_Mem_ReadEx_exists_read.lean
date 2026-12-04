-- Prove2me | solution 1 for GlobalTheory.Mem.ReadEx.exists_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:55:43.595636+00:00
-- url     : https://prove2.me/submissions/f9c7d1fd-c258-4539-bfb8-3874b6bd4d26

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_Mem_ReadEx_toIdl_finAf
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open Formalism.L2.DIV (AfE RInt congN congU intU suppAt inertAt wildAt ratId idF GoodPl)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ReadEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.ReadEx
theorem _root_.solution {K : Type} [Field K] (σ : K →+* ℂ) (ξ : HChar E) (h1 : ∀ a, ξ.1 (finPartI E a) = ξ.1 a)
    (h2 : ∀ a, ((ξ.1 a : ℂˣ) : ℂ) ∈ σ.range) : ∃ μ : Formalism.L2.DIV.Chr F E K, Reads σ μ ξ := by
  have hi : Function.Injective (Units.map (σ : K →* ℂ)) := Units.map_injective σ.injective
  have h3 : ∀ y, ∃ k : Kˣ, Units.map (σ : K →* ℂ) k = ξ.1 (toIdl F E y) := fun y => by
    obtain ⟨k, hk⟩ := h2 (toIdl F E y)
    have h0 : k ≠ 0 := by
      rintro rfl
      exact Units.ne_zero _ (hk.symm.trans (map_zero σ))
    exact ⟨Units.mk0 k h0, Units.ext hk⟩
  choose f hf using h3
  refine ⟨MonoidHom.mk' f fun y z => hi ?_, fun a => ?_⟩
  · rw [map_mul, hf, hf, hf, map_mul, map_mul]
  · rw [← h1, ← toIdl_finAf (F := F), ← hf]
    rfl
end GlobalTheory.Mem.ReadEx
