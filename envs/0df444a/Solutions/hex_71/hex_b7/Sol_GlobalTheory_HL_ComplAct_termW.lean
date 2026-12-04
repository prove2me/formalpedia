-- Prove2me | solution 1 for GlobalTheory.HL.ComplAct.termW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:19:01.882674+00:00
-- url     : https://prove2.me/submissions/6c4092e3-1be8-43c6-a32d-83ee14793a6e

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_49.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeUnipotentTranslateStandardStatement
import Definitions.hex_e7.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnessesStatement
import Definitions.hex_b2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesComplementUnitaryActsOnTerms
import Theorems.hex_f4.hex_3e.Thm_GlobalTheory_HL_ComplAct_mem_spanTo
import Theorems.hex_34.hex_5a.Thm_GlobalTheory_HL_ComplAct_nof_mem
import Theorems.hex_07.hex_fb.Thm_GlobalTheory_HL_ComplAct_side
import Theorems.hex_04.hex_7c.Thm_GlobalTheory_HL_ComplAct_hermitianFrames_complementUnitary_fixes_ME
import Theorems.hex_9f.hex_a2.Thm_GlobalTheory_HL_ComplAct_graph_smul
import Theorems.hex_aa.hex_28.Thm_GlobalTheory_HL_FrameOnto_mem_spanTo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.ComplAct
open GlobalTheory.HL.Eichler GlobalTheory.HL.StdLat
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
variable [IsNonarchimedeanLocalField F] [CharZero F]
namespace GlobalTheory.HL.ComplAct
theorem _root_.solution {d : S.Datum} {Λ : Submodule L.O S.V} {n n' : S.GLV} (H : S.IsTermW d Λ n n')
    {h : S.GLV} (hh : h ∈ S.H0) :
    ∃ m m', S.IsTermW (h • d) (h • Λ) m m' ∧ (∀ b, m (S.f b) = n (S.f b)) ∧
      ∀ b, m' (S.f' b) = n' (S.f' b) := by
  obtain ⟨hA, hA', hn, hn', h1, h2, h3, h4⟩ := H
  obtain ⟨hB, m, hm, hmn, hL⟩ := side S (Or.inl ⟨rfl, rfl⟩) hA hn hh.1
    fun x hx => hermitianFrames_complementUnitary_fixes_ME S hh x (Submodule.mem_sup_left hx)
  obtain ⟨hB', m', hm', hmn', hL'⟩ := side S (Or.inr ⟨rfl, rfl⟩) hA' hn' hh.1
    fun x hx => hermitianFrames_complementUnitary_fixes_ME S hh x (Submodule.mem_sup_right hx)
  refine ⟨m, m', ⟨hB, hB', hm, hm', by rw [← h1] at hL; exact hL, by rw [← h2] at hL'; exact hL',
    fun b => ?_, ?_⟩, hmn, hmn'⟩
  · obtain ⟨z, hz, h5⟩ := h3 b
    refine ⟨h z, Submodule.smul_mem_pointwise_smul z h _ hz, ?_⟩
    rw [hmn, hmn', ← map_smul, ← h5, hermitianFrames_complementUnitary_fixes_ME S hh]
    exact Submodule.sub_mem _
      (Submodule.mem_sup_right (nof_mem S (Or.inr ⟨rfl, rfl⟩) hn' (mem_spanTo S _ b)))
      (Submodule.mem_sup_left (nof_mem S (Or.inl ⟨rfl, rfl⟩) hn (mem_spanTo S _ b)))
  · rw [← graph_smul S hh, ← h4]; rfl
end GlobalTheory.HL.ComplAct
