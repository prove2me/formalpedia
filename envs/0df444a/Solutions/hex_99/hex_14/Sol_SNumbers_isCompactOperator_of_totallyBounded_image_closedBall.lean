-- Prove2me | solution 1 for SNumbers.isCompactOperator_of_totallyBounded_image_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T04:46:55.2366+00:00
-- url     : https://prove2.me/submissions/13c35480-9e43-4730-93a0-53d2e5a358d7

module
public import Definitions.hex_d8.hex_d0.Def_AddOns_Approximable
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_f4.hex_4f.Def_SNumbers_EntropyBounds
public import Definitions.hex_26.hex_db.Def_SNumbers_Uniqueness
public import Definitions.hex_4f.hex_d5.Def_AddOns_Compact
public import Theorems.hex_55.hex_bb.Thm_SNumbers_isCompactOperator_of_tendsto_entropyNumber
public import Theorems.hex_ba.hex_0b.Thm_SNumbers_tendsto_entropyNumber_iff_totallyBounded


set_option autoImplicit true
@[expose] public section
public section
universe u
open Filter Topology
open scoped Cardinal
open SNumbers
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {X Y : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
namespace SNumbers
theorem _root_.solution [CompleteSpace Y]
    {S : X →L[𝕜] Y} (hS : TotallyBounded (⇑S '' Metric.closedBall 0 1)) :
    IsCompactOperator S :=
  isCompactOperator_of_tendsto_entropyNumber
    ((tendsto_entropyNumber_iff_totallyBounded S).mpr hS)
end SNumbers
