-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.cycHerbrand_finiteUnitsAbove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:34.426147+00:00
-- url     : https://prove2.me/submissions/9ec6a3f5-efe3-421d-8d41-af7fea10cfd8

import Mathlib
import Definitions.hex_2b.hex_0b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Product
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
import Definitions.hex_a2.hex_98.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Places
import Theorems.hex_fc.hex_8e.Thm_GroundTheory_Global_IdeleGroup_mem_stabilizer_iff_smul_placesOver
import Theorems.hex_60.hex_e1.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsAbove_smul_apply_self
import Theorems.hex_21.hex_ff.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsAbove_smul_apply_eq_one
import Theorems.hex_1d.hex_50.Thm_GroundTheory_Global_cycHerbrand_adicCompletion_units
import Theorems.hex_a9.hex_c9.Thm_GroundTheory_Global_cycHerbrand_mulOrbit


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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GroundTheory.GroupCoh
  AdeleBaseChange SemiLocal
open scoped Pointwise NumberField.LiesOver
noncomputable section
open GroundTheory.Global.IdeleGroup
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K))
variable [IsGalois K L] [Fintype Gal(L/K)]
open AdicLiesOver
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (σ : Gal(L/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (w : PlacesOver L v) :
    cycHerbrand (Representation.ofMulDistribMulAction Gal(L/K)
        ((u : PlacesOver L v) → (u.1.adicCompletion L)ˣ)) σ =
      Module.finrank (v.adicCompletion K) (w.1.adicCompletion L) := by
  have : IsCyclic Gal(L/K) := ⟨⟨σ, fun g ↦ Subgroup.mem_zpowers_iff.1 (hσ g)⟩⟩
  obtain ⟨τ, hτ⟩ := IsCyclic.exists_generator (α := MulAction.stabilizer Gal(L/K) w.1.asIdeal)
  let _ : Fintype (MulAction.stabilizer Gal(L/K) w.1.asIdeal) := Fintype.ofFinite _
  rw [cycHerbrand_mulOrbit (U := fun u : PlacesOver L v ↦ (u.1.adicCompletion L)ˣ)
    (finiteUnitsAbove_smul_apply_eq_one v) w _ (mem_stabilizer_iff_smul_placesOver v w)
    (finiteUnitsAbove_smul_apply_self v w) σ hσ τ hτ]
  exact (cycHerbrand_adicCompletion_units v w.1 τ hτ).2
end GroundTheory.Global.IdeleGroup
