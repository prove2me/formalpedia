-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CoefCCT.fcT_inCC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:03:08.303638+00:00
-- url     : https://prove2.me/submissions/9c3761f0-2f1c-4fe2-983e-6266e0f9c8ac

import Definitions.hex_ca.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefCCPf
import Definitions.hex_5b.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTCoef
import Definitions.hex_43.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BuiltPf
import Definitions.hex_52.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyIntTor
import Definitions.hex_ed.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefCCT
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_5d.hex_16.Thm_Formalism_L2_SG_Pf_CoefCC_smul_coefM_translate_inCC_kfin_gapOK
import Theorems.hex_6f.hex_b7.Thm_Formalism_L2_SG_Pf_dsTr
import Theorems.hex_92.hex_a9.Thm_Formalism_L2_SG_Pf_muT_ne
import Theorems.hex_86.hex_5a.Thm_Formalism_L2_SG_RealObj_EnergyIntTor_tor_mem_UH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix InnerProductSpace
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.CarrierT
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CoefCCT
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.Pf.CoefCCT
theorem _root_.solution (C : Choice X θ) (e : InfinitePlace D.host.E ≃ D.what₂.Tau) (u u' : D.what₂.Word)
    (a b : ∀ j : Fin (nfE D), X.B.H (tauE X e j)) (ξ : ∀ j : Fin (nfE D), X.Vloc u (tauE X e j))
    (ξ' : ∀ j : Fin (nfE D), X.Vloc u' (tauE X e j)) (cc : Fin (nfE D) → ℂ) (h : Fin (nfE D) → ℝ)
    (hlam : ∀ j, Formalism.QuantumDeterminants.IsHCParam (lamD D (e (plE D j))))
    (hgap : ∀ j, Formalism.QuantumDeterminants.GapAtLeast (epsSH D.R) (lamD D (e (plE D j))) (h j))
    (hok : ∀ j, Formalism.FourierDecayAlt.ThreeDimData.GapOK D.R.k D.R.rS (h j)) {A₀ : ℝ} (hA0 : 0 ≤ A₀) (hA : ∀ j, A₀ ≤ h j / 2)
    (hka : ∀ j, PI.UpqRep.IsKFinHpk (k := D.R.k) (r := D.R.rS)
      (sigB X (C.Q (e (plE D j))) (C.Qi (e (plE D j))) (e (plE D j))) (a j))
    (hkb : ∀ j, PI.UpqRep.IsKFinHpk (k := D.R.k) (r := D.R.rS)
      (sigB X (C.Q (e (plE D j))) (C.Qi (e (plE D j))) (e (plE D j))) (b j))
    (j : Fin (nfE D)) (m : ℕ) :
    Formalism.FourierDecayAlt.B.InCC (k := D.R.k) (r := D.R.rS) A₀ m (fcT X C e u u' a b ξ ξ' cc j) :=
  Formalism.L2.SG.Pf.CoefCC.smul_coefM_translate_inCC_kfin_gapOK (hlam j) (hgap j) (hok j) hA0 (hA j)
    (Formalism.L2.SG.Pf.dsTr C (e (plE D j))) (hka j) (hkb j)
    (Formalism.L2.SG.RealObj.EnergyIntTor.tor_mem_UH (Formalism.L2.SG.Pf.muT_ne D))
    (Formalism.L2.SG.RealObj.EnergyIntTor.tor_mem_UH (inv_ne_zero (Formalism.L2.SG.Pf.muT_ne D))) (cc j) (ξ j) (ξ' j) m
end Formalism.L2.SG.Pf.CoefCCT
