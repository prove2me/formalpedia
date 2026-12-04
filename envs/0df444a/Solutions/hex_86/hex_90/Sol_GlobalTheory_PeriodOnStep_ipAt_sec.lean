-- Prove2me | solution 1 for GlobalTheory.PeriodOnStep.ipAt_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:15.600307+00:00
-- url     : https://prove2.me/submissions/8fe44279-00f4-44e2-bc97-7e60033224a1

import Mathlib
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasRatBasisOfAct
import Definitions.hex_da.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFormsOfToH
import Theorems.hex_c0.hex_e8.Thm_GlobalTheory_PeriodOnStep_pairAt_rho
import Theorems.hex_4e.hex_a3.Thm_Formalism_L2_Col_GFam_wt_eq
import Theorems.hex_c3.hex_5e.Thm_Formalism_L2_Col_GSD_Sec_exists_smul
import Theorems.hex_43.hex_f6.Thm_Formalism_L2_Col_GSD_card_stab_smul
import Theorems.hex_27.hex_e5.Thm_Formalism_L2_Col_GSD_wt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeriodOnStep
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.PeriodClassSum
open scoped Matrix ComplexOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable (S : CSD K) (v : InfinitePlace K)
variable (T : GSD K) (h : T.Ok) (hr : ∀ (g : T.G) i j, T.bV.repr (T.ρ g (T.bV j)) i ∈ cmMax K)
include hr
namespace GlobalTheory.PeriodOnStep
theorem _root_.solution (s : T.Sec) (φ : T.EqFun) : T.ipAt h v φ φ = letI := h.fintypeCl
    ∑ c, ((Nat.card (MulAction.stabilizer T.G (s.rep c)) : ℕ) : ℂ)⁻¹ *
      T.pairAt v ((φ : T.D → T.V) (s.rep c)) ((φ : T.D → T.V) (s.rep c)) := by
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨g, hg⟩ := T.outSec.exists_smul s c
  rw [T.wt_eq, ← hg, T.card_stab_smul, φ.2, pairAt_rho v T h hr]
end GlobalTheory.PeriodOnStep
