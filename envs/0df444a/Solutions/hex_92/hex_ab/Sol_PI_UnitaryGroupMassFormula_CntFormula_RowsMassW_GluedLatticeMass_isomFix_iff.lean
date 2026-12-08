-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass.isomFix_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:36:28.336462+00:00
-- url     : https://prove2.me/submissions/3372a196-1cc2-438f-b0d7-68ecbcb909a8

import Mathlib
import Definitions.hex_ed.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeMapExtension
import Definitions.hex_ac.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowsMassOf
import Definitions.hex_80.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GluingMassHolds
import Definitions.hex_a6.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_IsomFixIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {V1 : Type} [AddCommGroup V1] [Module K V1] [Module (𝓞 K) V1] [IsScalarTower (𝓞 K) K V1]
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass
theorem _root_.solution (h1 : V1 →ₗ⋆[K] V1 →ₗ[K] K) (z : V1) (g : V1 ≃ₗ[K] V1) :
    g ∈ Formalism.L2.SG.Pf.Cnt.isomFix h1 (Submodule.span K {z}) ↔ g ∈ hz h1 z := by
  constructor
  · rintro ⟨hg, hfix⟩
    exact ⟨hg, hfix z (Submodule.mem_span_singleton_self z)⟩
  · rintro ⟨hg, hfz⟩
    refine ⟨hg, fun u hu => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [map_smul, hfz]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.GluedLatticeMass
