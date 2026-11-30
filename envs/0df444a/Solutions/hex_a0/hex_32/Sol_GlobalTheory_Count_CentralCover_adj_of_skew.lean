-- Prove2me | solution 1 for GlobalTheory.Count.CentralCover.adj_of_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:10:51.41152+00:00
-- url     : https://prove2.me/submissions/2ddf5efb-6e91-4217-8b63-458d0d662641

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvLeSizeQAboveOrthogonalSaturatedStatement
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexSpanAtRealPlaceAutPointLatticePropertiesStatement
import Definitions.hex_04.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SubquotientCoveringRadiusRealPlacesStatement
import Definitions.hex_ea.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NilradicalCenterIntegralCoveringRadius
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_Count_CentralCover_hform_eq
import Theorems.hex_52.hex_52.Thm_GlobalTheory_Count_CentralCover_adj_left
import Theorems.hex_1b.hex_f3.Thm_GlobalTheory_Count_CentralCover_eq_zero_of_perp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.CentralCover
variable {K : Type} [Field K] [StarRing K] {n : ℕ}
local notation "h" => Formalism.UG.hform (starRingEnd K)
namespace GlobalTheory.Count.CentralCover
theorem _root_.solution {J Z : Matrix (Fin n) (Fin n) K} (hJ : Formalism.UG.IsHerm (starRingEnd K) J)
    (hd : J.det ≠ 0) (hZ : IsSkew (starRingEnd K) J Z) : adj J Z = -Z := by
  refine Matrix.ext_iff_mulVec.2 fun u => ?_
  rw [← sub_eq_zero]
  refine eq_zero_of_perp hJ hd _ fun p => ?_
  have h1 := hZ p u
  rw [adj_left hd, hform_eq, hform_eq] at h1
  rw [hform_eq, neg_mulVec, sub_neg_eq_add, mulVec_add, dotProduct_add, h1]
end GlobalTheory.Count.CentralCover
