-- Prove2me | solution 1 for GlobalTheory.BCT.Peel.trOn_of_not_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:33:07.961598+00:00
-- url     : https://prove2.me/submissions/b800219d-9fd1-4ebc-9a6c-5c3bc6b9c1e8

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexProd
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_95.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnMapOfInjective
import Definitions.hex_15.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnOfNotFinite
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.Peel
variable {X V : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.BCT.Peel
theorem _root_.solution (M : Submodule ℂ V) (L : V →ₗ[ℂ] V) (h : ¬ Module.Finite ℂ M) : trOn M L = 0 := by
  unfold trOn
  split_ifs with hL
  · rw [LinearMap.trace, dif_neg]
    · rfl
    · rintro ⟨s, ⟨b⟩⟩
      exact h (Module.Finite.of_basis b)
  · rfl
end GlobalTheory.BCT.Peel
