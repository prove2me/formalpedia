-- Prove2me | solution 1 for GlobalTheory.T.cross_product_kernel_quotient_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:10:20.950231+00:00
-- url     : https://prove2.me/submissions/6e4a989f-3df1-446f-b114-9ef4fafba4e7

import Mathlib
import Definitions.hex_bd.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrossProductKernelQuotientVanishing
import Mathlib
import Definitions.hex_12.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IotaQInjective
import Definitions.hex_fb.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrossProductKernelQuotientVanishingStatement
import Theorems.hex_48.hex_95.Thm_GlobalTheory_CompanionTheory_WedgeOf_Shuffle_map_iotaQ_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.WedgeOf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (C : Type) [Category.{0} C] [Finite C] [Quiver.IsThin C] (F : C ⥤ CommAlgCat.{0} R) (t : H1 F ⊗[R] H1 F), TensorProduct.lift (crossB F) t = 0 → TensorProduct.map (iotaQ F) (iotaQ F) t = 0 := by
  first | exact @GlobalTheory.CompanionTheory.WedgeOf.Shuffle.map_iotaQ_eq_zero | exact GlobalTheory.CompanionTheory.WedgeOf.Shuffle.map_iotaQ_eq_zero | (intros; apply GlobalTheory.CompanionTheory.WedgeOf.Shuffle.map_iotaQ_eq_zero <;> assumption)
end _root_.GlobalTheory.T
