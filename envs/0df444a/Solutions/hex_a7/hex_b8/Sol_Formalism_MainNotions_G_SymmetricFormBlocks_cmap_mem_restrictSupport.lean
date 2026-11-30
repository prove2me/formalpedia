-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.cmap_mem_restrictSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:14:05.449075+00:00
-- url     : https://prove2.me/submissions/35a2e45e-487d-4c36-8fb0-3c217e6f4cc6

import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Definitions.hex_85.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CmapMemRestrictSupport
import Theorems.hex_43.hex_4c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cmap_support_subset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] {p : ℕ} [Fact p.Prime] (f : KK O →+ ℚ_[p])
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution {σ : Type} {s : Set (σ →₀ ℕ)} (y : MvPolynomial σ (KK O))
    (hy : y ∈ restrictSupport (KK O) s) : cmap f y ∈ restrictSupport ℚ_[p] s := by
  rw [mem_restrictSupport_iff] at hy ⊢
  exact (Finset.coe_subset.2 (cmap_support_subset f y)).trans hy
end Formalism.MainNotions.G.SymmetricFormBlocks
