-- Prove2me | solution 1 for GlobalTheory.SplitLift.proj_Ep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:54:08.893086+00:00
-- url     : https://prove2.me/submissions/27ddbdac-3bb9-4860-9fb4-ecc328650030

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_29.hex_98.Thm_P2M_GlobalTheory_SplitLift_proj__s_4573995aec43
import Theorems.hex_a5.hex_c9.Thm_GlobalTheory_SplitLift_proj_tt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitLift
open GlobalTheory.InertUmax
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.SplitLift
theorem _root_.solution (s : SplitPlace L) (δ : L) (d : L⁺) (hd : δ * δ = algebraMap L⁺ L d) (hr : s.i δ ≠ 0) : s.proj (Ep s δ) = 1 := by
  have h2 := two_ne s
  rw [Ep, map_add, map_mul, proj_ιs, proj_ιs, proj_tt]
  field_simp
  ring
end GlobalTheory.SplitLift
