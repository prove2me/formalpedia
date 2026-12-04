-- Prove2me | solution 1 for GroundTheory.LocalField.map_unitFiltrationUnits_lubinTateField_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:11:40.211711+00:00
-- url     : https://prove2.me/submissions/244b9dfe-c3cc-453a-b521-814ae920b50f

import Mathlib
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Theorems.hex_32.hex_8e.Thm_GroundTheory_LocalField_mem_upperRamificationGroup_lubinTateField_sup
import Theorems.hex_53.hex_4b.Thm_GroundTheory_LocalField_restrictAut_localArtinMap_unitsIncl
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units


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
open ValuativeRel GroundTheory.LocalField.FormalGroup GroundTheory.LocalField.Abstract
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω] [IsSepClosed Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]} (hf : IsLubinTateSeries π f)
attribute [local instance] isDiscreteModule_units
variable {n : ℕ} (hn : 0 < n) {E : IntermediateField K Ω} [FiniteDimensional K E] [IsGalois K E]
  (hE : IsUnramifiedSubextension E)
include hn hE
namespace GroundTheory.LocalField
theorem _root_.solution
    [IsAbelianGalois K (lubinTateField Ω hπ hf n ⊔ E : IntermediateField K Ω)] (j : ℕ) :
    (unitFiltrationUnits K j).map ((restrictAb (lubinTateField Ω hπ hf n ⊔ E)
        (le_maximalAbelianExtension _)).comp (localArtinMap K Ω)) =
      upperRamificationGroup K (lubinTateField Ω hπ hf n ⊔ E : IntermediateField K Ω) j := by
  ext σ
  have hj : (-1 : ℝ) < j := by have := j.cast_nonneg (α := ℝ); linarith
  rw [mem_upperRamificationGroup_lubinTateField_sup hπ hf hn hE hj, Int.ceil_natCast,
    Int.toNat_natCast, Subgroup.mem_map]
  constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := restrictAut_localArtinMap_unitsIncl hπ hf hn hE u
    refine ⟨h1, ?_⟩
    rw [lubinTateUnitSubgroup, Subgroup.mem_comap]
    exact ⟨u⁻¹, inv_mem hu, h2.symm⟩
  · rintro ⟨h1, w, hw, hwσ⟩
    refine ⟨unitsIncl K w⁻¹, ⟨w⁻¹, inv_mem hw, rfl⟩, ?_⟩
    obtain ⟨g1, g2⟩ := restrictAut_localArtinMap_unitsIncl hπ hf hn hE w⁻¹
    apply (bijective_restrictAut_prod hπ hf hn hE).1
    refine Prod.ext ?_ (g1.trans h1.symm)
    apply (lubinTateGalEquiv hπ hf n).injective
    change lubinTateChar hπ hf n le_sup_left _ = _
    rw [MonoidHom.comp_apply, g2, inv_inv]
    exact hwσ
end GroundTheory.LocalField
