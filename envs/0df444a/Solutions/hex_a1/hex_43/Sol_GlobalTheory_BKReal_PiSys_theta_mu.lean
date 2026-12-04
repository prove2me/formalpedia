-- Prove2me | solution 1 for GlobalTheory.BKReal.PiSys.theta_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:00.859595+00:00
-- url     : https://prove2.me/submissions/15040361-f6ff-41cf-9d7e-e9f585012dd8

import Mathlib
import Definitions.hex_49.hex_d2.Def_ReciprocityTheory_AdicCompleteness_IsAdicCompleteComapConstantCoeff
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Definitions.hex_dc.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsPolynomialSubMem
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Theorems.hex_8c.hex_1a.Thm_GlobalTheory_BKReal_PiSys_untilt_kummer
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.PFlat.div_self



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable (l : ℕ) [hl : Fact l.Prime] (a : ℕ)
variable [NeZero a]
variable (e : ℕ) [NeZero e]
open GlobalTheory.BKReal.PiSys
variable {l e} (ϖ : PiSys l e)
namespace GlobalTheory.BKReal.PiSys
theorem _root_.solution {g : GQ l} (hg : g (ϖ.seq 0) = ϖ.seq 0) : Per.θ l (ϖ.mu g) = 0 := by
  rw [mu, map_sub, map_one, WittVector.fontaineTheta_teichmuller, untilt_kummer, sub_eq_zero]
  exact Subtype.ext (by rw [coe_ratio, hg, div_self (ϖ.seq_ne_zero 0), map_one]; rfl)
end GlobalTheory.BKReal.PiSys
