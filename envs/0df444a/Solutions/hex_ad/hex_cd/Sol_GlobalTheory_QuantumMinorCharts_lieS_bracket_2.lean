-- Prove2me | solution 2 for GlobalTheory.QuantumMinorCharts.lieS_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:19:18.114952+00:00
-- url     : https://prove2.me/submissions/7ddcabfa-f3fa-4ccd-9bcb-f9792c8faf22

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_d8.hex_e0.Thm_GlobalTheory_QuantumMinorCharts_lie_bracket
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
open GlobalTheory.CuspRep NumberField
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.QuantumMinorCharts
theorem _root_.solution (i j k l : Fin a) (c d : Cinf E) :
    lieS E a i j c * lieS E a k l d - lieS E a k l d * lieS E a i j c =
      (if j = k then lieS E a i l (c * d) else 0) - (if l = i then lieS E a k j (c * d) else 0) := by
  have key : ∀ (i j k l : Fin a) (c d : Cinf E), lie E a (mulL (Matrix.single i j c) (Matrix.single k l d)) =
      if j = k then lieS E a i l (c * d) else 0 := by
    intro i j k l c d
    split_ifs with h
    · subst h
      exact congrArg (lie E a) (Matrix.single_mul_single_same c i j l d)
    · exact (congrArg (lie E a) (Matrix.single_mul_single_of_ne c i j k h d)).trans (map_zero _)
  have := lie_bracket (E := E) (a := a) (Matrix.single i j c) (Matrix.single k l d)
  rw [key, key, mul_comm d c] at this
  exact this
end GlobalTheory.QuantumMinorCharts
