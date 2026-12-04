-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.kset_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:07:37.466933+00:00
-- url     : https://prove2.me/submissions/a675d945-d4b4-4db9-b4e6-89d9edc90734

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_71.hex_6f.Thm_Formalism_L2_SG_PoincareInHH_Cut_fmat_mul_inv
import Theorems.hex_6c.hex_10.Thm_PIW_AdelClassFin_DictGen_fmat_mul_inv
import Theorems.hex_5e.hex_ec.Thm_PI_WAU_B_fmat_mul_inv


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
namespace Formalism.L2.SG.Pf.LatDict
theorem _root_.solution {k : X.B.I.Gf} (hk : k ∈ X.B.I.Kset) (w : VA X.B.I) :
    X.B.I.fmat k⁻¹ *ᵥ w ∈ X.B.I.Lf ↔ w ∈ X.B.I.Lf := by
  have h := hk (X.B.I.fmat k⁻¹ *ᵥ w)
  rw [h]
  show X.B.I.fmat k *ᵥ (X.B.I.fmat k⁻¹ *ᵥ w) ∈ X.B.I.Lf ↔ w ∈ X.B.I.Lf
  rw [mulVec_mulVec, fmat_mul_inv, one_mulVec]
end Formalism.L2.SG.Pf.LatDict
