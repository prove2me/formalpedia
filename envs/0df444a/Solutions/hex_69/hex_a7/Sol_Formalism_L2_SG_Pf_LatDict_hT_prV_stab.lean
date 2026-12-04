-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.hT_prV_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:35:51.585993+00:00
-- url     : https://prove2.me/submissions/5349cd4c-53c1-47a7-a009-106ff331678d

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_f4.hex_ee.Thm_Formalism_L2_SG_Pf_LatDict_hT_decomp
import Theorems.hex_74.hex_e9.Thm_Formalism_L2_SG_Pf_LatDict_stab_isom
import Theorems.hex_cb.hex_81.Thm_Formalism_L2_SG_Pf_LatDict_stab_perp
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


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
theorem _root_.solution {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ stabF D (X.Fu u)) (x y : (VS D).V) :
    (VS D).hT (prV X (γ (prV X x))) (prV X (γ (prV X y))) = (VS D).hT (prV X x) (prV X y) := by
  have h := hT_decomp X (γ (prV X x)) (γ (prV X y))
  rw [hT_Xs_Xs X (stab_perp X u hγ x) (stab_perp X u hγ y), zero_add, stab_isom X u hγ] at h
  exact h.symm
end Formalism.L2.SG.Pf.LatDict
