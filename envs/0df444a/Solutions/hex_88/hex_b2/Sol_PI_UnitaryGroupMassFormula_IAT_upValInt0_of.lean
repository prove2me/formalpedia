-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.upValInt0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:32.549647+00:00
-- url     : https://prove2.me/submissions/88644130-5f5e-4816-977b-2da936bdc742

import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_Development
import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Theorems.hex_a0.hex_b0.Thm_PI_UnitaryGroupMassFormula_IAT_valSc_sum
import Theorems.hex_e6.hex_f5.Thm_PI_UnitaryGroupMassFormula_IAT_uop_apply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_25.hex_35.Thm_Formalism_L2_Forms_Forms0_up
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up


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
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (T : Forms0 D u) (hI : UpIncInt0 T) : UpValInt0 T := by
  intro w hw hs v x hx c B hB
  have hsum : ValSc T w c (∑ y ∈ Finset.univ.filter (fun y : (D.fm u).lv 0 v c => (D.fm u).fv 0 v c y = 1),
      (D.fm u).upT 0 v c y ((D.fm u).emb 0 x ((D.fm u).up 0 v c y))) := by
    refine valSc_sum T w c _ _ fun y hy => ?_
    have hy1 : (D.fm u).fv 0 v c y = 1 := (Finset.mem_filter.1 hy).2
    refine hI w hw hs v c y hy1 _ ?_
    intro B₁ B₁' hB₁ hB₁'
    exact hx _ B₁ B₁' hB₁ hB₁'
  obtain ⟨P, hP, hPe⟩ := hsum B hB
  refine ⟨P, hP, fun z => ?_⟩
  rw [uop_apply]
  exact hPe z
end PI.UnitaryGroupMassFormula.IAT
