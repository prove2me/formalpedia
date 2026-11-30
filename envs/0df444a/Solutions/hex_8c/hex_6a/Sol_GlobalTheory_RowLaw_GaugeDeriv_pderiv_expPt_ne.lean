-- Prove2me | solution 1 for GlobalTheory.RowLaw.GaugeDeriv.pderiv_expPt_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:51:23.875057+00:00
-- url     : https://prove2.me/submissions/8275386c-39b9-468a-9c71-ddcd9f33efd9

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeDerivEqPairingOfIntegralGaugedLaw
import Theorems.hex_72.hex_f2.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_zero
import Theorems.hex_e9.hex_5a.Thm_GlobalTheory_RowLaw_GaugeDeriv_pderiv_subst_eq
import Theorems.hex_46.hex_9d.Thm_GlobalTheory_RowLaw_GaugeDeriv_cc_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GaugeDeriv
variable {C : Type} [Field C] {V : VF C} {σ τ υ : Type}
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {Y : RawChart C d I κ}
namespace GlobalTheory.RowLaw.GaugeDeriv
theorem _root_.solution {g g' : Fin 2} (hg : g ≠ g') (k : I g') :
    (fun i => pderiv C (⟨g', k⟩ : WV I) (Y.expPt g i)) = fun _ => 0 := by
  funext i
  rw [RawChart.expPt, pderiv_subst_eq (cc_lin g)]
  refine tder_zero _ (fun x => ?_) _
  rw [map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Derivation.map_smul, pderiv_X_of_ne, smul_zero]
  intro h
  exact hg (Sigma.mk.inj h).1
end GlobalTheory.RowLaw.GaugeDeriv
