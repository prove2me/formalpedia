-- Prove2me | solution 1 for GroundTheory.Global.Modulus.splitsCompletely_rayClassField_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:57:53.921477+00:00
-- url     : https://prove2.me/submissions/1b976dad-5760-450e-9564-27684ddb5693

import Mathlib
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_17.hex_77.Def_GroundTheory_GlobalFields_ClassFieldConsequences_IdealRayClass
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Theorems.hex_c6.hex_d3.Thm_GroundTheory_Global_Modulus_unitFiltrationUnits_le_ker_localSymbol
import Theorems.hex_b1.hex_98.Thm_GroundTheory_Global_Modulus_rayClassArtinEquiv_primeClass
import Theorems.hex_37.hex_50.Thm_GroundTheory_Global_InfinitePlace_nonempty_placesOver
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver
import Theorems.hex_e3.hex_80.Thm_GroundTheory_Global_splitsCompletely_iff_arithFrobAt_eq_one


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
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal WithZero
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped Pointwise
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
variable (𝔪 : Modulus K)
variable (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
namespace GroundTheory.Global.Modulus
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ 𝔪.ideal) :
    SplitsCompletely (𝔪.rayClassField Ω) v ↔ 𝔪.primeClass hv = 1 := by
  obtain ⟨w, hw⟩ := nonempty_placesOver (𝔪.rayClassField Ω) v
  rw [splitsCompletely_iff_arithFrobAt_eq_one v (𝔪.unitFiltrationUnits_le_ker_localSymbol Ω hv) w,
    ← 𝔪.rayClassArtinEquiv_primeClass Ω hv w, MulEquiv.map_eq_one_iff]
end GroundTheory.Global.Modulus
