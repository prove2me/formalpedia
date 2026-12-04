-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsEtOne.val_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:17:07.537483+00:00
-- url     : https://prove2.me/submissions/37f99617-cfac-40e3-bee0-9a736e10195a

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Definitions.hex_84.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtOne
import Theorems.hex_3d.hex_d8.Thm_Formalism_L2_SG_Pf_AllRowsEtOne_conjP_coeff
import Theorems.hex_bb.hex_0d.Thm_Formalism_L2_SG_Pf_AllRowsEtOne_Ehat_eq
import Theorems.hex_3e.hex_9d.Thm_Formalism_L2_SG_Pf_AllRowsTr_pA_one_coeff
import Theorems.hex_dd.hex_25.Thm_Formalism_L2_SG_Pf_AllRowsWt_wt_indep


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
variable (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ)
include hS
namespace Formalism.L2.SG.Pf.AllRowsEtOne
theorem _root_.solution (P : G0g D.nd) (ψ : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), AddChar (ZMod (D.host.g kv.1)) ℂ)
    (hψ : ∀ kv, ψ kv ≠ 1) (hψ₀ : ∀ k, ψ₀ k ≠ 1)
    (hmem : ∀ x : KSub X.B.I, (x : X.B.I.Gf) ∈ X.K2 ↔ ∀ kv, JPred D.R.k (D.R.m / 2 - 1) (cjM P (rhoX X x) kv))
    (hchi : ∀ x : KSub X.B.I, (x : X.B.I.Gf) ∈ X.K2 →
      X.chi2 x = ∏ kv, ψ kv (phiJ D.R.k (D.R.m / 2 - 1) (cjM P (rhoX X x) kv))) :
    (Ehat hS).coeff 1 = ∏ kv : (Σ k : Fin 2, D.nd.PlG k), Zc ψ₀ kv.1 := by
  classical
  rw [Ehat_eq hS P ψ hmem hchi, pA_one_coeff]
  refine Finset.prod_congr rfl fun kv _ => ?_
  rw [conjP_coeff, mul_one, inv_mul_cancel]
  exact (wt_indep (ψ₀ kv.1) (ψ kv) (hψ₀ kv.1) (hψ kv) 1 (fun y => by rw [one_mul, mul_one])).2
end Formalism.L2.SG.Pf.AllRowsEtOne
