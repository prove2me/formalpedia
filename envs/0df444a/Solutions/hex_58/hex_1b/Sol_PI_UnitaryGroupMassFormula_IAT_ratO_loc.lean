-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.ratO_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:04.447282+00:00
-- url     : https://prove2.me/submissions/b2a2bc38-0029-4ae6-97f4-69dad88eca95

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_99.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DownOperatorPreservesRationalForm
import Theorems.hex_0c.hex_62.Thm_PI_UnitaryGroupMassFormula_IAT_ratO_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain Formalism.UG
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (D : D7) : bwE_Loc (ratO D) := by
  intro r s c m hc hm hsum
  by_contra hno
  have h0 : ∀ i ∈ s, m i = 0 := by
    intro i hi
    by_contra hne
    obtain ⟨q, -, hq⟩ := Subring.mem_map.1 (hm i)
    refine hno ⟨i, hi, D.what₂.embLL q⁻¹, ratO_mem D _, ?_⟩
    rw [map_inv₀, hq, mul_inv_cancel₀ hne]
  rw [Finset.sum_eq_zero (fun i hi => by rw [h0 i hi, mul_zero])] at hsum
  exact zero_ne_one hsum
end PI.UnitaryGroupMassFormula.IAT
