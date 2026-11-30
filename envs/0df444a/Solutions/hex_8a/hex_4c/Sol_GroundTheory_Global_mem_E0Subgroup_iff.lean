-- Prove2me | solution 1 for GroundTheory.Global.mem_E0Subgroup_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:36:39.82513+00:00
-- url     : https://prove2.me/submissions/851e55b3-0897-4f8f-8d0a-b1259c390626

import Mathlib
import Definitions.hex_63.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionPoints
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [(W.map (algebraMap 𝒪 K)).IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
local notation "ι" => algebraMap 𝒪 K
local notation "ρ" => residue 𝒪
namespace GroundTheory.Global
theorem _root_.solution (P : (curveK K W).Point) : P ∈ E0Subgroup K W ↔ P ∈ E0Set K W :=
  Iff.rfl
end GroundTheory.Global
