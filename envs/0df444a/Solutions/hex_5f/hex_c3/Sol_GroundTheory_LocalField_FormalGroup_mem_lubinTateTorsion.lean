-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.mem_lubinTateTorsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:27:09.869558+00:00
-- url     : https://prove2.me/submissions/b2155232-d18d-4439-9b6b-5153f577f463

import Mathlib
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_38.hex_bc.Def_GroundTheory_LocalFields_ExamplesLaurent
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MvPowerSeries Topology Filter
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} {hπ : Irreducible π} {f g : PowerSeries 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hf : IsLubinTateSeries π f) (n : ℕ)
    (x : IdealPoint Ω (lubinTateFormalGroup hπ hf)) :
    x ∈ lubinTateTorsion Ω hf n ↔ π ^ n • x = 0 :=
  Submodule.mem_torsionBy_iff _ _
end GroundTheory.LocalField.FormalGroup
