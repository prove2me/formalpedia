-- Prove2me | solution 1 for GlobalTheory.FlatRigidity.thF_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:03:52.108171+00:00
-- url     : https://prove2.me/submissions/11bdbfbe-31e3-4d06-831c-04c1e18b0986

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneFormStatement
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicIsRealPartHolomorphicStatement
import Definitions.hex_a5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplyConnectedCoverStatement
import Definitions.hex_90.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricTranslationInvariantStatement
import Definitions.hex_43.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatAltBis
import Definitions.hex_fd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcSubOfContDiffOnStatement
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCharacterEqExpRiemannFormStatement
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Theorems.hex_fc.hex_04.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SiegelReframe_thetaExp_add
import Theorems.hex_f0.hex_c4.Thm_GlobalTheory_PrimLift_Etale_proj_mk
import Theorems.hex_04.hex_47.Thm_GlobalTheory_PrimLift_Etale_val_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrimLift.Etale.proj_mk
attribute [local simp] GlobalTheory.PrimLift.Etale.val_mk



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatRigidity
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.FlatRigidity
theorem _root_.solution {τ : E → Matrix (Fin g) (Fin g) ℂ} (x l : Fl g) (P : Pt E g)
    (hs : (τ P.1).IsSymm) :
    thF τ x (transl τ l P) * thF τ l P =
      thF τ l (transl τ x P) * thF τ x P * Complex.exp (2 * π * Complex.I * riem x l) := by
  simp only [thF, transl, ← Complex.exp_add]
  congr 1
  have e1 := thetaExp_add hs x l P.2
  have e2 := thetaExp_add hs l x P.2
  rw [add_comm l x] at e2
  have e3 : (riem x l : ℂ) = ∑ i, (l (Sum.inl i) : ℂ) * (x (Sum.inr i) : ℂ) -
      ∑ i, (x (Sum.inl i) : ℂ) * (l (Sum.inr i) : ℂ) := by
    simp [riem, mul_comm, Finset.sum_sub_distrib]
  rw [e3]
  linear_combination (2 * π * Complex.I) * (e2 - e1)
end GlobalTheory.FlatRigidity
