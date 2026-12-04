-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.down_operator_preserves_rational_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:51:08.006889+00:00
-- url     : https://prove2.me/submissions/e20c0a24-86e8-44d7-be33-4803ff4f3b3d

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_99.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_DownOperatorPreservesRationalForm
import Theorems.hex_6d.hex_30.Thm_PI_UnitaryGroupMassFormula_IAT_ratC_sum
import Theorems.hex_6c.hex_fc.Thm_PI_UnitaryGroupMassFormula_IAT_ratC_tr
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d6.hex_e7.Thm_Formalism_L2_Forms_Forms0_dn
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_f1.hex_04.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_D_op_preserves_forms_zero
import Theorems.hex_19.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_embedding_conj_compat
import Theorems.hex_1a.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_is_translate_inverse
import Theorems.hex_17.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_embedding_conj_compat
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_ef.hex_09.Thm_PI_UnitaryGroupMassFormula_IAT_dop_apply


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
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (T : Forms0 D u) (hC : LocalLatticeBases.ChiFin0 T) (v : (D.mem u).A.vT) (x : Vl D u 0) :
    ∃ y, (D.fm u).emb 0 y = Dop D u 0 v ((D.fm u).emb 0 x) := by
  have hx := (T.val0.rat ((D.fm u).emb 0 x)).1 ⟨x, rfl⟩
  refine (T.val0.rat _).2 ⟨Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.D_op_preserves_forms_zero T v _ hx.1, fun c => ?_⟩
  show RatC T _
  rw [dop_apply]
  refine ratC_sum T _ _ fun g hg => ?_
  have hg0 : g ≠ 0 := by
    intro h0
    have h1 := (Finset.mem_filter.1 hg).2
    rw [h0, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  obtain ⟨γ, η, κ, -, -, -, -, h5⟩ := T.down_natural_level_zero v c g hg0
  have e : (D.fm u).dnT 0 v c g ((D.fm u).emb 0 x ((D.fm u).dn 0 v c g)) = fun s =>
      ((((T.cls0.lev.chi κ)⁻¹ : ℂˣ)) : ℂ) * (D.fm u).emb 0 x ((D.fm u).dn 0 v c g)
        (T.val0.eY.symm (frameTranslate (embT D) (fun τ x => embedding_conj_compat D τ x) γ.1⁻¹
          ((UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _))).inv_mem γ.2) (T.val0.eY s))) :=
    funext fun s => h5 _ s _ (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.is_translate_inverse T γ s)
  rw [e]
  exact ratC_tr T hC γ κ _ (hx.2 _)
end PI.UnitaryGroupMassFormula.IAT
