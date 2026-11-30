-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.exists_notMem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:50.978336+00:00
-- url     : https://prove2.me/submissions/eff88599-4a9c-4867-8680-facece60035b

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
open IsLocalRing
variable {K : Type} [Field K] (R : Subring K) [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
theorem _root_.solution {F M : Type} [Field F] [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    {r k : ℕ} (q : Fin r → M) (w : Fin (k + 1) → M) (hw : LinearIndependent F w) :
    ∃ l, w l ∉ Submodule.span F (q '' {a : Fin r | (a : ℕ) < k}) := by
  classical
  by_contra hcon
  push_neg at hcon
  let q' : Fin k → M := fun j => if hj : (j : ℕ) < r then q ⟨j, hj⟩ else 0
  have hS : Submodule.span F (q '' {a : Fin r | (a : ℕ) < k}) ≤ Submodule.span F (Set.range q') := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    apply Submodule.subset_span
    refine ⟨⟨a, ha⟩, ?_⟩
    simp [q', a.2]
  have hW : Submodule.span F (Set.range w) ≤ Submodule.span F (Set.range q') := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    exact hS (hcon l)
  have h2 : Module.finrank F (Submodule.span F (Set.range w)) = k + 1 := by
    rw [finrank_span_eq_card hw, Fintype.card_fin]
  have h3 := Submodule.finrank_mono hW
  have h4 : Module.finrank F (Submodule.span F (Set.range q')) ≤ k := by
    have := finrank_range_le_card (R := F) q'
    rw [Fintype.card_fin] at this
    exact this
  omega
end GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
