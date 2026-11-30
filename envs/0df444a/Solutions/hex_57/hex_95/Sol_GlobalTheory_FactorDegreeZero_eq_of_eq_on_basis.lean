-- Prove2me | solution 1 for GlobalTheory.FactorDegreeZero.eq_of_eq_on_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:50:40.831029+00:00
-- url     : https://prove2.me/submissions/1ab1bc0c-ad53-4095-94d0-a7dce67c9bbf

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingHolomorphicExpLogConvexStatement
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierExponentialHolomorphicLocalStatement
import Definitions.hex_59.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocalStatement
import Definitions.hex_db.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicCocycleTranslationCoboundaryStatement
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorOfAutomorphyLogarithm
import Theorems.hex_d2.hex_d6.Thm_P2M_GlobalTheory_FactorDegreeZero_per_add__4b4c69fe6c11
import Theorems.hex_7e.hex_67.Thm_GlobalTheory_FactorDegreeZero_transl_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FactorDegreeZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FactorDegreeZero
theorem _root_.solution {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (j j' : Fl g → Pt E g → ℂ)
    (hj : ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, j (l + l') P = j l (transl τ l' P) * j l' P)
    (hj0 : ∀ l ∈ stdLat g, ∀ P ∈ cov U g, j l P ≠ 0)
    (hj' : ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, j' (l + l') P = j' l (transl τ l' P) * j' l' P)
    (hj0' : ∀ l ∈ stdLat g, ∀ P ∈ cov U g, j' l P ≠ 0)
    (hgen : ∀ i, ∀ P ∈ cov U g, j (Pi.single i 1) P = j' (Pi.single i 1) P) :
    ∀ l ∈ stdLat g, ∀ P ∈ cov U g, j l P = j' l P := by
  have hzero : ∀ (k : Fl g → Pt E g → ℂ),
      (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, k (l + l') P = k l (transl τ l' P) * k l' P) →
      (∀ l ∈ stdLat g, ∀ P ∈ cov U g, k l P ≠ 0) → ∀ P ∈ cov U g, k 0 P = 1 := by
    intro k hk hk0 P hP
    have h := hk 0 (zero_mem _) 0 (zero_mem _) P hP
    have ht : transl τ 0 P = P := by
      have : per (τ P.1) 0 = 0 := by simpa using per_add' (τ P.1) 0 0
      simp [transl, this]
    rw [add_zero, ht] at h
    have h0 := hk0 0 (zero_mem _) P hP
    exact (mul_left_eq_self₀.1 h.symm).resolve_right h0
  have hneg : ∀ (k : Fl g → Pt E g → ℂ),
      (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ P ∈ cov U g, k (l + l') P = k l (transl τ l' P) * k l' P) →
      (∀ l ∈ stdLat g, ∀ P ∈ cov U g, k l P ≠ 0) →
      ∀ l ∈ stdLat g, ∀ P ∈ cov U g, k (-l) P = (k l (transl τ (-l) P))⁻¹ := by
    intro k hk hk0 l hl P hP
    have h := hk l hl (-l) (neg_mem hl) P hP
    rw [add_neg_cancel, hzero k hk hk0 P hP] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have key : ∀ l ∈ (stdLat g).toAddSubgroup, l ∈ stdLat g ∧ ∀ P ∈ cov U g, j l P = j' l P := by
    intro l hl
    rw [stdLat, Submodule.span_int_eq_addSubgroupClosure] at hl
    induction hl using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨Submodule.subset_span ⟨i, rfl⟩, fun P hP => ?_⟩
      simpa [Pi.basisFun_apply] using hgen i P hP
    | zero => exact ⟨zero_mem _, fun P hP => by rw [hzero j hj hj0 P hP, hzero j' hj' hj0' P hP]⟩
    | add x y _ _ hx hy =>
      refine ⟨add_mem hx.1 hy.1, fun P hP => ?_⟩
      rw [hj x hx.1 y hy.1 P hP, hj' x hx.1 y hy.1 P hP, hx.2 _ (transl_mem τ y hP), hy.2 P hP]
    | neg x _ hx =>
      refine ⟨neg_mem hx.1, fun P hP => ?_⟩
      rw [hneg j hj hj0 x hx.1 P hP, hneg j' hj' hj0' x hx.1 P hP, hx.2 _ (transl_mem τ _ hP)]
  exact fun l hl P hP => (key l hl).2 P hP
end GlobalTheory.FactorDegreeZero
