-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.finiteUnitsAbove_smul_apply_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:06:20.911649+00:00
-- url     : https://prove2.me/submissions/a06a2542-684a-4402-b566-7a2246282ab3

import Mathlib
import Definitions.hex_2b.hex_0b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Product
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
import Definitions.hex_a2.hex_98.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Places
import Theorems.hex_fc.hex_8e.Thm_GroundTheory_Global_IdeleGroup_mem_stabilizer_iff_smul_placesOver
import Theorems.hex_1e.hex_c1.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsAbove_smul_apply_of_eq
import Theorems.hex_da.hex_e4.Thm_GroundTheory_Global_IdeleGroup_galHom_eq_decomposition_smul
import Theorems.hex_aa.hex_db.Thm_GroundTheory_Global_SemiLocal_galEquiv_apply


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
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (w : PlacesOver L v)
    (σ : MulAction.stabilizer Gal(L/K) w.1.asIdeal)
    (y : (w : PlacesOver L v) → (w.1.adicCompletion L)ˣ) : ((σ : Gal(L/K)) • y) w = σ • y w := by
  have hw : w = (σ : Gal(L/K)) • w :=
    ((mem_stabilizer_iff_smul_placesOver v w σ).1 σ.2).symm
  apply Units.ext
  rw [finiteUnitsAbove_smul_apply_of_eq v _ y w w hw, galEquiv_apply,
    galHom_eq_decomposition_smul]
  rfl
end GroundTheory.Global.IdeleGroup
