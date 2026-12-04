-- Prove2me | solution 1 for P2M_GlobalTheory_SplitLift_proj___83610f66ea41
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:08:46.28998+00:00
-- url     : https://prove2.me/submissions/c712e150-7b40-4c09-be10-d6bfc3c18fed

import Mathlib
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Theorems.hex_29.hex_98.Thm_P2M_GlobalTheory_SplitLift_proj__s_4573995aec43
import Theorems.hex_a0.hex_55.Thm_GlobalTheory_SplitLift_proj_Ep
import Theorems.hex_51.hex_d5.Thm_GlobalTheory_SplitLift_proj_Em
import Theorems.hex_0a.hex_48.Thm_P2M_GlobalTheory_SplitLift___apply_989814e6849e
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
theorem _root_.solution (s : SplitPlace L) (δ : L) (d : L⁺) (hd : δ * δ = algebraMap L⁺ L d) (hr : s.i δ ≠ 0)
    (q : s.v.adicCompletion L⁺ × s.v.adicCompletion L⁺ × AL L) : s.proj (θ s δ d hd hr q) = q.1 := by
  rw [θ_apply, map_add, map_add, map_mul, map_mul, map_mul, map_sub, map_one, proj_Ep s δ d hd hr,
    proj_Em s δ d hd hr, proj_ιs, proj_ιs, proj_ιs]
  ring
end GlobalTheory.SplitLift
