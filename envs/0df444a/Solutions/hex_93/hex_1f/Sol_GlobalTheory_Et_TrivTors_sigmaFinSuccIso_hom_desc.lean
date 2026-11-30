-- Prove2me | solution 1 for GlobalTheory.Et.TrivTors.sigmaFinSuccIso_hom_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:46:33.497909+00:00
-- url     : https://prove2.me/submissions/0914dd6e-445a-4518-94cb-7927f451a57e

import Mathlib
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero
import Definitions.hex_45.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleSurjectiveProj
import Theorems.hex_6c.hex_2f.Thm_P2M_GlobalTheory_Et_TrivTors_idx___33741988ff2f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GlobalTheory_Et_TrivTors_idx___33741988ff2f



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.Et.TrivTors
noncomputable section
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.TrivTors
namespace GlobalTheory.Et.TrivTors
theorem _root_.solution (V : Scheme.{0}) (k : ℕ) :
    (sigmaFinSuccIso V k).hom ≫ coprod.desc (𝟙 V) (Sigma.desc fun _ : Fin k => 𝟙 V) =
      Sigma.desc fun _ : Fin (k + 1) => 𝟙 V := by
  ext i
  induction i using Fin.cases
  · simp only [sigmaFinSuccIso, Sigma.ι_desc_assoc, Fin.cases_zero, Sigma.ι_desc]
    exact coprod.inl_desc _ _
  · simp only [sigmaFinSuccIso, Sigma.ι_desc_assoc, Fin.cases_succ, Sigma.ι_desc, Category.assoc]
    erw [coprod.inr_desc, Sigma.ι_desc]
end GlobalTheory.Et.TrivTors
