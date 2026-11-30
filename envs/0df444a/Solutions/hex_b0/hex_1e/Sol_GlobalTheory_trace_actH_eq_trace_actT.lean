-- Prove2me | solution 1 for GlobalTheory.trace_actH_eq_trace_actT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:13:24.252562+00:00
-- url     : https://prove2.me/submissions/b22ae926-d6cf-428a-9f81-ad877c66761b

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_90.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfIsDomainMuNeZeroStatement
import Definitions.hex_ea.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSandwichTraceEqStatement
import Definitions.hex_ad.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumTraceEq
import Theorems.hex_aa.hex_8d.Thm_GlobalTheory_T_ainf_isDomain_mu_ne_zero
import Theorems.hex_3e.hex_8b.Thm_GlobalTheory_T_matrix_sandwich_trace_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (GlobalTheory.Sandwich.root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (h : ℕ) (D : Datum ε h Λ) (a : Λ), (actH D a).trace = (actT D a).trace ∧ (actT D a).trace = padicToO p O (D.ρT a).trace := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ h D a
  obtain ⟨hdom, hmu⟩ := GlobalTheory.T.ainf_isDomain_mu_ne_zero p C v O hv ε hε
  haveI := hdom
  obtain ⟨-, -, htr⟩ := GlobalTheory.T.matrix_sandwich_trace_eq (Ainf p O) h (mu ε) D.F D.G
    ((D.ρT a).map (ofPadic p O)) (D.ρM a) hmu D.G_mul_F (D.F_act a)
  have hT : (actT D a).trace = fontaineTheta O p (((D.ρT a).map (ofPadic p O)).trace) := by
    simp only [actT, Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum, padicToO,
      RingHom.comp_apply]
  have hH : (actH D a).trace = fontaineTheta O p ((D.ρM a).trace) := by
    simp only [actH, Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
  refine ⟨by rw [hH, hT, htr], ?_⟩
  rw [hT]
  simp only [padicToO, Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum, RingHom.comp_apply]
end GlobalTheory
