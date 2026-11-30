-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.FamilyHypotheses.GSt.sup_L2_of_all_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:30:16.074662+00:00
-- url     : https://prove2.me/submissions/6e7fdc15-dcd6-4ab3-a13c-5dfed9c1c211

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FamilyHypotheses
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
variable (F : ShimFam D G Lev) (I : Type) (dat : I → Dat D Lev) (hI : ∀ i, (dat i).Indef) (iW : ℕ → I)
  (hiW : ∀ j, 1 ≤ j → j < D.R.m → dat (iW j) = datW D F.κg j)
namespace Formalism.MainNotions.Gaps.FamilyHypotheses
namespace GSt
theorem _root_.solution {large₂ : SizeData₂ D} {CG AG : ℝ} (h : GSt F large₂ CG AG) (H : KHyp) (C2 A2 CR CT : ℝ) :
    SupL2AtFamily F I dat hI iW hiW large₂ H C2 A2 CR CT CG AG :=
  fun j h1 h2 ka _ _ _ _ _ _ _ Fo σ => h j h1 h2 ka Fo σ
end GSt
end Formalism.MainNotions.Gaps.FamilyHypotheses
