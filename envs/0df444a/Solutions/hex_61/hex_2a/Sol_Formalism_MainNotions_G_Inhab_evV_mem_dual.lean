-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.evV_mem_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:23:08.627366+00:00
-- url     : https://prove2.me/submissions/53653dfb-332f-457c-a820-0370c0f9ab78

import Definitions.hex_fa.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa
import Definitions.hex_64.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPb
import Definitions.hex_18.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_JOInjective
import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
import Theorems.hex_d0.hex_6f.Thm_Formalism_MainNotions_G_Inhab_Hten_le_ccInt
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_G_Inhab_mem_ccInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (Λ : Fin n' → Submodule O (Fin (0 + 1) → Kf)) (hΛ : ∀ s, IsLattice O (Λ s)) :
    evV Kf n' ∈ dualLat O Kf (toV (Z0 n') (Hten O (Z0 n') Λ)) := by
  intro v hv
  exact (mem_ccInt O Kf _).1 (Hten_le_ccInt O Kf Λ hΛ hv)
end Formalism.MainNotions.G.Inhab
