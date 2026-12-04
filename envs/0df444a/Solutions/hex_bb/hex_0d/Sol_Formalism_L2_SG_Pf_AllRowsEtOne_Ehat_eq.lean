-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsEtOne.Ehat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:05:19.254125+00:00
-- url     : https://prove2.me/submissions/ddbe3c50-adf3-4986-9002-6436cebd6e69

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Definitions.hex_84.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtOne
import Theorems.hex_6f.hex_ff.Thm_Formalism_L2_SG_Pf_AllRowsEtOne_hat_e_eq
import Theorems.hex_3d.hex_d8.Thm_Formalism_L2_SG_Pf_AllRowsEtOne_conjP_coeff
import Theorems.hex_18.hex_ec.Thm_Formalism_L2_SG_Pf_AllRowsEtAlg_Ehat_coeff
import Theorems.hex_71.hex_f1.Thm_Formalism_L2_SG_Pf_AllRowsTr_pA_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsEtOne
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtAlg Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsWt
variable {D : D7} {X : HidaSetting D}
variable (hS : Function.Surjective (rhoX X))
namespace Formalism.L2.SG.Pf.AllRowsEtOne
theorem _root_.solution (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ)
    (hmem : ∀ x : KSub X.B.I, (x : X.B.I.Gf) ∈ X.K2 ↔ ∀ kv, JPred D.R.k (D.R.m / 2 - 1) (cjM P (rhoX X x) kv))
    (hchi : ∀ x : KSub X.B.I, (x : X.B.I.Gf) ∈ X.K2 →
      X.chi2 x = ∏ kv, ψ kv (phiJ D.R.k (D.R.m / 2 - 1) (cjM P (rhoX X x) kv))) :
    Ehat hS = pA (fun kv => MonoidAlgebra.single (P kv) 1 * eJv kv (ψ kv) * MonoidAlgebra.single (P kv)⁻¹ 1) := by
  classical
  apply MonoidAlgebra.ext; ext γ
  rw [Ehat_coeff, pA_coeff, hat_e_eq hS P ψ hmem hchi γ]
  refine Finset.prod_congr rfl fun kv _ => ?_
  rw [conjP_coeff]
end Formalism.L2.SG.Pf.AllRowsEtOne
