-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.single_mul_mem_span_tdeg_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:48:54.067306+00:00
-- url     : https://prove2.me/submissions/d25c9683-6530-4609-a3f2-8448c0dd92db

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution {K : Type} [Field K] {n d : ℕ} (S : Finset (Fin d))
    (m : (cone S : AddSubmonoid (Gam n d))) (a : K) (x : R0 K n d S)
    (hx : x ∈ Submodule.span K {y : R0 K n d S | ∃ (g : Gam n d) (hg : g ∈ (cone S : AddSubmonoid (Gam n d))),
      1 ≤ tdeg g ∧ y = mon K g hg}) :
    (AddMonoidAlgebra.single m a : R0 K n d S) * x ∈ Submodule.span K {y : R0 K n d S |
      ∃ (g : Gam n d) (hg : g ∈ (cone S : AddSubmonoid (Gam n d))), 1 ≤ tdeg g ∧ y = mon K g hg} := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, hg, h1, rfl⟩ := hy
    have e : (AddMonoidAlgebra.single m a : R0 K n d S) * mon K g hg =
        a • mon K (m.1 + g) ((cone S : AddSubmonoid (Gam n d)).add_mem m.2 hg) := by
      simp only [mon, AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.smul_single, smul_eq_mul]
      rfl
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, ?_, rfl⟩)
    have h0 : 0 ≤ tdeg m.1 := m.2.2.2
    rw [tdeg_add]
    linarith
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
end GlobalTheory.CompanionTheory.SurjectionOntoH4
