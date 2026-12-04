-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.gW_gW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:47:42.450817+00:00
-- url     : https://prove2.me/submissions/c43ab4c7-fcec-46f7-835d-a53e21ae37f6

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_cd.hex_04.Thm_Formalism_L2_SG_Pf_LatDict_prV_prV
import Theorems.hex_b4.hex_21.Thm_Formalism_L2_SG_Pf_LatDict_prV_Xs
import Theorems.hex_81.hex_28.Thm_Formalism_L2_SG_Pf_LatDict_stab_Xs
import Theorems.hex_57.hex_24.Thm_Formalism_L2_SG_Pf_LatDict_gW_apply
import Theorems.hex_97.hex_ff.Thm_Formalism_L2_SG_Pf_LatDict_prV_gW
import Theorems.hex_95.hex_6c.Thm_Formalism_L2_SG_Pf_LatDict_sub_prV_gW
import Theorems.hex_cb.hex_81.Thm_Formalism_L2_SG_Pf_LatDict_stab_perp
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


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
theorem _root_.solution {γ δ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ stabF D (X.Fu u)) (hδ : δ ∈ stabF D (X.Fu u))
    (hγδ : ∀ w, γ (δ w) = w) (y : (VS D).V) : gW X γ (gW X δ y) = y := by
  have key : prV X (γ (prV X (δ (prV X y)))) = prV X y := by
    have h1 := stab_perp X u hδ y
    have h2 := stab_Xs X u hγ h1
    have h3 := prV_Xs X h2
    rw [map_sub, map_sub, hγδ] at h3
    rw [prV_prV] at h3
    exact (sub_eq_zero.1 h3).symm
  rw [gW_apply X γ, sub_prV_gW, prV_gW, key]
  abel
end Formalism.L2.SG.Pf.LatDict
