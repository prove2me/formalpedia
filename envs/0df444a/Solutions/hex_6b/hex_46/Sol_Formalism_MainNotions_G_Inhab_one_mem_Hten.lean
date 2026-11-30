-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.one_mem_Hten
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:18:04.520641+00:00
-- url     : https://prove2.me/submissions/55443964-5185-46ff-b985-3bbfe8a43e27

import Definitions.hex_fa.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa
import Definitions.hex_64.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPb
import Definitions.hex_18.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_JOInjective
import Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
import Theorems.hex_63.hex_c6.Thm_Formalism_MainNotions_G_Inhab_lamAt_zero
import Theorems.hex_bb.hex_b8.Thm_Formalism_MainNotions_G_Inhab_one_mem_H0_weight_zero
import Theorems.hex_e9.hex_01.Thm_Formalism_MainNotions_G_Inhab_one_mem_tensorLat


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
theorem _root_.solution (Λ : Fin n' → Submodule O (Fin (0 + 1) → Kf)) : (1 : MvPolynomial _ Kf) ∈ Hten O (Z0 n') Λ := by
  unfold Hten
  refine one_mem_tensorLat O Kf _ fun s => ?_
  rw [lamAt_zero]
  exact one_mem_H0_weight_zero O Kf _ _
end Formalism.MainNotions.G.Inhab
