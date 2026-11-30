-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.psiK_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:43:45.419303+00:00
-- url     : https://prove2.me/submissions/fd9ccceb-7aaf-405c-98a4-5165605755b9

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_9c.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CardEqChainSum
import Theorems.hex_48.hex_8d.Thm_Formalism_MainNotions_ColumnSystems_Pf_psiR_map
import Theorems.hex_b9.hex_b1.Thm_Formalism_MainNotions_G_PolBridge_map_mem_Pol_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution [CharZero (KK O)] (LL : ChainLetters N) (hrange : Submodule.span O (Set.range (psiR (r := r) O LL)) = Pol O r LL.deg)
    (x : Tx r LL) : psiR O LL x ∈ Pol O r LL.deg ∧ psiR (KK O) LL x ∈ Pol (KK O) r LL.deg := by
  have h1 : psiR O LL x ∈ Pol O r LL.deg := hrange ▸ Submodule.subset_span ⟨x, rfl⟩
  refine ⟨h1, ?_⟩
  rw [← psiR_map]
  exact (map_mem_Pol_iff _ (IsFractionRing.injective O (KK O)) _ _).2 h1
end Formalism.MainNotions.ColumnSystems.Pf
