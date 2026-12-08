-- Prove2me | solution 1 for GlobalTheory.CasCentre.coeff_pS_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:20:38.005157+00:00
-- url     : https://prove2.me/submissions/ff918662-6373-42a3-99ec-a469d28227bc

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_b1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfQdetMem
import Definitions.hex_5a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CasimirScalarOfCapelliDeterminantEigenvalue
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirGlFactorEmbeddingMemCapelliAlgebra
import Theorems.hex_76.hex_8d.Thm_GlobalTheory_CasCentre_natDegree_pS
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CasCentre
open Finset Polynomial
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace GlobalTheory.CasCentre
theorem _root_.solution {n : ℕ} (s : Finset (Fin n)) : (pS s).coeff s.card = 1 := by
  have hm : (pS s).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  rw [← natDegree_pS]; exact hm.coeff_natDegree
end GlobalTheory.CasCentre
