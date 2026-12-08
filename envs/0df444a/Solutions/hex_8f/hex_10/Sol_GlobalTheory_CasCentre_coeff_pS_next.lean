-- Prove2me | solution 1 for GlobalTheory.CasCentre.coeff_pS_next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:45:11.603339+00:00
-- url     : https://prove2.me/submissions/dec88a69-3f38-4412-a699-0387abe6b29c

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_b1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfQdetMem
import Definitions.hex_5a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CasimirScalarOfCapelliDeterminantEigenvalue
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirGlFactorEmbeddingMemCapelliAlgebra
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
theorem _root_.solution {n : ℕ} (s : Finset (Fin n)) (hs : 0 < s.card) :
    (pS s).coeff (s.card - 1) = -∑ l ∈ s, (l : ℂ) := by
  have h := prod_X_sub_C_nextCoeff (s := s) (fun l : Fin n => ((l : ℕ) : ℂ))
  rw [nextCoeff_of_natDegree_pos (by rw [natDegree_finsetProd_X_sub_C_eq_card]; exact hs),
    natDegree_finsetProd_X_sub_C_eq_card] at h
  exact h
end GlobalTheory.CasCentre
