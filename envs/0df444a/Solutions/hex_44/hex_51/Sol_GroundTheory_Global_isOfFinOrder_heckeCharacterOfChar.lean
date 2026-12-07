-- Prove2me | solution 1 for GroundTheory.Global.isOfFinOrder_heckeCharacterOfChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:51:58.410782+00:00
-- url     : https://prove2.me/submissions/9d5112ae-d563-4819-b94b-86e7e87ef937

import Mathlib
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ)
namespace GroundTheory.Global
theorem _root_.solution : IsOfFinOrder (heckeCharacterOfChar χ) := by
  refine isOfFinOrder_iff_pow_eq_one.2
    ⟨Nat.card (charField χ ≃ₐ[K] charField χ), Nat.card_pos, ContinuousMonoidHom.ext fun c ↦ ?_⟩
  rw [ContinuousMonoidHom.pow_apply]
  change toCircleHom (charBar χ) (reciprocityMap K (charField χ) c) ^ _ = 1
  rw [← map_pow, pow_card_eq_one', map_one]
end GroundTheory.Global
