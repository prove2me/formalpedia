-- Prove2me | solution 2 for GlobalTheory.LowRow.ZetaProd.prod_fin_getD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:59.324847+00:00
-- url     : https://prove2.me/submissions/1c9a362b-c858-4427-b44a-57a26fcf3717

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_c4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqClassSumOfHom
import Definitions.hex_cb.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAdjointScalarParts
import Definitions.hex_f5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteZetaIntegralEulerProductOfPartialL
import Theorems.hex_17.hex_ab.Thm_GlobalTheory_LowRow_ZetaProd_prod_fin_getD_list
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
open GlobalTheory GlobalTheory.LowRow GlobalTheory.LowRow.ZetaProd
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LowRow.ZetaProd
theorem _root_.solution (m : Multiset ℂˣ) {n : ℕ} (hn : m.card = n) (f : ℂˣ → ℂ) :
    ∏ a : Fin n, f (m.toList.getD a 1) = (m.map f).prod := by
  have hl : m.toList.length = n := (Multiset.length_toList m).trans hn
  subst hl
  rw [prod_fin_getD_list]
  conv_rhs => rw [← Multiset.coe_toList m]
  rw [Multiset.map_coe, Multiset.prod_coe]
end GlobalTheory.LowRow.ZetaProd
