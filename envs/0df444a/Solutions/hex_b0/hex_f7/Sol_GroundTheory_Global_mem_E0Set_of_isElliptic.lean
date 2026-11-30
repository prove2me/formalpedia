-- Prove2me | solution 1 for GroundTheory.Global.mem_E0Set_of_isElliptic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:38:57.10168+00:00
-- url     : https://prove2.me/submissions/d388464e-a36a-4aa8-b6d0-789efaff58e8

import Mathlib
import Definitions.hex_af.hex_ad.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupReduction
import Definitions.hex_63.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
local notation "ρ" => residue 𝒪
variable [W.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (P : (curveK K W).Point) : P ∈ E0Set K W :=
  fun _ _ h _ => nonsingular_residue_of_isElliptic K W h.1
end GroundTheory.Global
