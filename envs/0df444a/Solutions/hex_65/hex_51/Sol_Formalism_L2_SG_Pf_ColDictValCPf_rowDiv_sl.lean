-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ColDictValCPf.rowDiv_sl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T11:56:09.426361+00:00
-- url     : https://prove2.me/submissions/68db44c9-de2a-4d5c-bf6e-1f5a2ef8745f

import Mathlib
import Definitions.hex_d5.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CayleyIrreducibility_DivClosedOf
import Definitions.hex_ba.hex_ac.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_HWLine
import Definitions.hex_6e.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_WeylLeDual
import Definitions.hex_bf.hex_d2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SumIcoTsubTelescope
import Definitions.hex_43.hex_a2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_RowDivStable
import Definitions.hex_5d.hex_eb.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwrowLemmas
import Definitions.hex_d5.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CayleyIrreducibility_HighestWeightVectorUnique
import Theorems.hex_ae.hex_63.Thm_Formalism_L2_SG_Pf_ColDictValCPf_rowGen_sl
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ColDictValCPf
open Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.L2.SG.Pf.ColDictPf MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace Formalism.L2.SG.Pf.ColDictValCPf
theorem _root_.solution (τ₀ : ι) (x : ι × Fin n × Fin n → ℂ) (a b : Fin n) (k : ℕ)
    (P : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    rowDiv ℂ a b k (sl τ₀ x P) = sl τ₀ x (bigDiv τ₀ a b k P) := by
  simp only [rowDiv, bigDiv]
  have h := DFunLike.congr_fun (rowGen_sl τ₀ x a b) P
  simp only [AlgHom.comp_apply] at h
  rw [h]
  exact Polynomial.coeff_map _ _
end Formalism.L2.SG.Pf.ColDictValCPf
