-- Prove2me | solution 1 for GlobalTheory.ConjModelTr.modelTr_conjModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:34:14.083572+00:00
-- url     : https://prove2.me/submissions/4f245590-f0f0-4c25-8b31-ba8b9f286134

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_e1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexConjugationMapsMultiplicitySpace
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelConjugateTransfer
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_ConjModelTr_kap_tprod
import Theorems.hex_77.hex_46.Thm_GlobalTheory_ConjModelTr_kap_smul
import Theorems.hex_f5.hex_44.Thm_GlobalTheory_ConjModelTr_cart_conjModel
import Theorems.hex_aa.hex_e4.Thm_GlobalTheory_ConjModelTr_act_iff
import Theorems.hex_2d.hex_cf.Thm_GlobalTheory_ConjModelTr_der_iff
import Theorems.hex_ab.hex_9f.Thm_GlobalTheory_ConjModelTr_ell_field
import Theorems.hex_3a.hex_ff.Thm_GlobalTheory_ConjModelTr_mult_fw
import Theorems.hex_2f.hex_82.Thm_GlobalTheory_ConjModelTr_mult_bw
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.ConjModelTr
open GlobalTheory.ConjDS
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace GlobalTheory.ConjModelTr
theorem _root_.solution (θ : InfFam D) (M : DSModel V S) :
    ModelTr (starRingEnd ℂ) false θ (V := V) (conjModel M) M (kap (csm θ M)) where
  smul c x := kap_smul _ c x
  cart τ := cart_conjModel M τ
  act τ g _ x y := act_iff θ M τ g x y
  der τ Y _ x y := der_iff θ M τ Y x y
  ell w₁ := ell_field θ M w₁
  vec v₁ := ⟨fun τ => csm θ M τ (v₁ τ), kap_tprod _ _, fun τ => rfl⟩
  mult := mult_fw θ M
  mult' := mult_bw θ M
end GlobalTheory.ConjModelTr
