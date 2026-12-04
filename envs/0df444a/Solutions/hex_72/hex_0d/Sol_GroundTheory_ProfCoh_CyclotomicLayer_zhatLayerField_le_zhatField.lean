-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.zhatLayerField_le_zhatField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:34.831035+00:00
-- url     : https://prove2.me/submissions/54520980-0185-43e0-b5e5-c057b86b845f

import Mathlib
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic FiniteSubfield GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution (r : ℕ+) : zhatLayerField r ≤ zhatField := by
  intro x hx
  rw [zhatLayerField, mem_fixedField_iff] at hx
  rw [zhatField, mem_fixedField_iff]
  intro f hf
  refine hx f ?_
  rw [mem_ker_degreeMod, MonoidHom.mem_ker.1 hf, toAdd_one, map_zero]
end GroundTheory.ProfCoh.CyclotomicLayer
