-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension.latRank_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:48.107744+00:00
-- url     : https://prove2.me/submissions/36d9bb95-b6c8-4d4e-8e25-8f1b81db7822

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_57.hex_d9.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_HadStA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {V' : Type*} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
namespace ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
theorem _root_.solution : latRank K (⊥ : Submodule (𝓞 K) V) = 0 := by
  unfold latRank
  simp
end ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
