-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.line_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:14:12.179236+00:00
-- url     : https://prove2.me/submissions/ee4a8cfe-1a43-409c-920a-a459195ef4d5

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_ca.hex_1b.Thm_Formalism_L2_SG_Pf_LatDict_mem_latOf
import Theorems.hex_0a.hex_23.Thm_Formalism_L2_SG_Pf_LatDict_mem_base_lattice_of_adelic
import Theorems.hex_42.hex_32.Thm_Formalism_L2_SG_Pf_LatDict_adelic_mem_of_base_lattice
import Theorems.hex_8f.hex_22.Thm_Formalism_L2_SG_Pf_LatDict_kset_iff
import Theorems.hex_d9.hex_5b.Thm_Formalism_L2_SG_Pf_LatDict_fix_line
import Theorems.hex_8b.hex_7e.Thm_Formalism_DoubleCosetMeasures_P_mem_latOf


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
theorem _root_.solution (h : Hfin X u) (c : D.host.E) : c • X.zu u ∈ latOf X u h ↔ c • X.zu u ∈ (VS D).L0 := by
  rw [mem_latOf, fix_line, kset_iff X (X.xu_K u)]
  exact ⟨mem_base_lattice_of_adelic X, adelic_mem_of_base_lattice X⟩
end Formalism.L2.SG.Pf.LatDict
