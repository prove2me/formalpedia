-- Prove2me | solution 1 for GroundTheory.LocalField.index_lubinTateUnitSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:33:05.879804+00:00
-- url     : https://prove2.me/submissions/2cd5874c-23c7-41ec-a531-8b6be8722114

import Mathlib
import Definitions.hex_50.hex_9b.Def_GroundTheory_LocalFields_ConductorFormalGroup
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_db.hex_90.Def_GroundTheory_LocalFields_SeparableClosureValuation
import Definitions.hex_4f.hex_29.Def_GroundTheory_LocalFields_Monogenic
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
import Theorems.hex_09.hex_81.Thm_GroundTheory_LocalField_unitsMk_surjective
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
open ValuativeRel IsDiscreteValuationRing GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsSepClosed Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]}
namespace GroundTheory.LocalField
theorem _root_.solution (hf : IsLubinTateSeries π f) {n j : ℕ} (hj : j ≤ n) :
    (lubinTateUnitSubgroup hπ hf n j : Subgroup (lubinTateField Ω hπ hf n ≃ₐ[K] _)).index =
      (unitFiltration K j).index := by
  have h1 := Subgroup.index_comap_of_surjective (H := (unitFiltration K j).map (unitsMk π n))
    (f := (lubinTateGalEquiv (Ω := Ω) hπ hf n).toMonoidHom) (lubinTateGalEquiv (Ω := Ω) hπ hf n).surjective
  refine h1.trans (Subgroup.index_map_eq _ (unitsMk_surjective hπ n) ?_)
  intro u hu
  rw [MonoidHom.mem_ker, unitsMk_eq_one_iff hπ] at hu
  exact unitFiltration_antitone K hj hu
end GroundTheory.LocalField
