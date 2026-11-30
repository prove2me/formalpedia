-- Prove2me | solution 1 for GlobalTheory.SmGL.exists_cell_of_isSubquotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:00:11.381675+00:00
-- url     : https://prove2.me/submissions/d266ea60-2bc2-456c-aa67-d47f1a7ed31d

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_cols
import Theorems.hex_e0.hex_40.Thm_GlobalTheory_SmGL_JacquetOfInducedFiltration_jhMult_eq
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_06.hex_77.Thm_GlobalTheory_SmGL_isSmooth_jac
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_bb.hex_5e.Thm_GlobalTheory_SmGL_isSmooth_piTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open GlobalTheory
open GlobalTheory.SmGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α β n : Type} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β] [Fintype n]
  [DecidableEq n] {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
namespace GlobalTheory.SmGL
theorem _root_.solution (h : JacquetOfInducedFiltration k) (h' : CellSemisimplification k)
    (e : (Σ i, m i) ≃ n) (e' : (Σ j, m' j) ≃ n)
    {X : α → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    {ρ : ∀ i, Representation ℂ (GL (m i) k) (X i)} (hρ : ∀ i, IsSmooth (ρ i))
    (hl : ∀ i, HasFiniteLength (ρ i)) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : Representation ℂ (Levi k m') Y} (hτ : τ.IsIrreducible)
    (hs : IsSubquotient τ (jac e' (multiProd e ρ))) :
    ∃ (b : SizeMatrix m m') (f : ∀ i, (Σ j, Fin (b.1 i j)) ≃ m i)
      (g : ∀ j, (Σ i, Fin (b.1 i j)) ≃ m' j) (s : ∀ i j, IrrRep (GL (Fin (b.1 i j)) k)),
      (∀ i, IsSubquotient (piTensor fun j => (s i j).ρ) (jac (f i) (ρ i))) ∧
        IsSubquotient τ (piTensor fun j => multiProd (g j) fun i => (s i j).ρ) := by
  have := Fintype.ofFinite (SizeMatrix m m')
  have h0 := jhMult_ne_zero_iff.2 hs
  rw [multiProd, h.jhMult_eq e e' (isSmooth_piTensor hρ) (fun b => b.nonempty_rows.some)
    (fun b => b.nonempty_cols.some) hτ] at h0
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨T, -, hT⟩ := h' α β m m' _ b.nonempty_rows.some b.nonempty_cols.some X ρ hρ hl
  rw [hT ⟨Y, τ, hs.isSmooth (isSmooth_jac _ (isSmooth_parInd _ _)), hτ⟩] at hb
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨b, _, _, fun i j => (s i j).rep, fun i => jhMult_ne_zero_iff.1
    (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hs) i (Finset.mem_univ i)),
    jhMult_ne_zero_iff.1 (right_ne_zero_of_mul hs)⟩
end GlobalTheory.SmGL
