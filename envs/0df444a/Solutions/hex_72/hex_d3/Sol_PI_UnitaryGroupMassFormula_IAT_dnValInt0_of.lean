-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.dnValInt0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:34.376984+00:00
-- url     : https://prove2.me/submissions/f8a8b43c-68e1-4ebe-a9d7-d0caecc0be2d

import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_Development
import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Theorems.hex_92.hex_0a.Thm_PI_UnitaryGroupMassFormula_IAT_valBc_sum
import Theorems.hex_ef.hex_09.Thm_PI_UnitaryGroupMassFormula_IAT_dop_apply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d6.hex_e7.Thm_Formalism_L2_Forms_Forms0_dn
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution (T : Forms0 D u) (hI : DnIncInt0 T) : DnValInt0 T := by
  intro w hw hs v x hx c B B' hB hB'
  have hsum : ValBc T w v c (∑ g ∈ Finset.univ.filter
      (fun g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) => g ((D.fm u).te 0 v c) = 1),
      (D.fm u).dnT 0 v c g ((D.fm u).emb 0 x ((D.fm u).dn 0 v c g))) := by
    refine valBc_sum T w v c _ _ fun g hg => ?_
    have hg1 : g ((D.fm u).te 0 v c) = 1 := (Finset.mem_filter.1 hg).2
    refine hI w hw hs v c g hg1 _ ?_
    intro B₁ hB₁
    exact hx _ B₁ hB₁
  obtain ⟨P, hP, hPe⟩ := hsum B B' hB hB'
  refine ⟨P, hP, fun z => ?_⟩
  rw [dop_apply]
  exact hPe z
end PI.UnitaryGroupMassFormula.IAT
