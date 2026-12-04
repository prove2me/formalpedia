-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.isRowLat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:45:57.47779+00:00
-- url     : https://prove2.me/submissions/8417f41d-2f47-4ee3-8a01-6135ae385f60

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_8d.hex_77.Thm_Formalism_L2_SG_Pf_LatDict_latOf_isLattice
import Theorems.hex_24.hex_db.Thm_Formalism_L2_SG_Pf_LatDict_latOf_unimod
import Theorems.hex_1c.hex_23.Thm_Formalism_L2_SG_Pf_LatDict_zu_mem_latOf
import Theorems.hex_e0.hex_46.Thm_Formalism_L2_SG_Pf_LatDict_xlam_latOf
import Theorems.hex_f7.hex_3a.Thm_Formalism_L2_SG_Pf_LatDict_lattice_of_base_eq_flag
import Theorems.hex_7f.hex_44.Thm_Formalism_L2_SG_Pf_LatDict_fixedConv_latOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
open Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.Pf.LatDict
theorem _root_.solution (h : Hfin X u) (Λ : Submodule (𝓞 D.host.E) (VS D).V)
    (hΛ : (Λ : Set (VS D).V) = latOf X u h) (hG : Formalism.HermitianLatticesTheory.SameGenus (VS D).hT (VS D).L0 Λ) :
    IsRowLat D (X.Fu u) Λ := by
  have hmemΛ : ∀ y, y ∈ Λ ↔ y ∈ latOf X u h := fun y => by rw [← SetLike.mem_coe, hΛ]
  refine ⟨⟨latOf_isLattice X u h Λ hΛ, hG⟩, ⟨latOf_isLattice X u h Λ hΛ, latOf_unimod X u h Λ hΛ,
    ⟨?_, rfl⟩, fixedConv_latOf X u h Λ hΛ⟩, ?_⟩
  · show (X.Fu u).z ∈ Λ
    rw [X.flagZVector, hmemΛ]
    exact zu_mem_latOf X u h
  · rw [xlam_latOf X u h Λ hΛ, lattice_of_base_eq_flag]
end Formalism.L2.SG.Pf.LatDict
