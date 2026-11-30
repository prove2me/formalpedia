-- Prove2me | solution 1 for GlobalTheory.K5.OnDVR.adjoin_eq_top_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:46:44.991808+00:00
-- url     : https://prove2.me/submissions/33ac433b-f514-4ba7-94af-06673a23735a

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.K5.OnDVR
theorem _root_.solution {R S ι κ : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (b : Module.Basis (ι × κ) R S) (x y : S) (u : ι → ℕ) (v : κ → ℕ)
    (hb : ∀ i j, b (i, j) = x ^ u i * y ^ v j) : Algebra.adjoin R {x, y} = ⊤ := by
  rw [eq_top_iff]
  intro s _
  have hs : s ∈ Submodule.span R (Set.range b) := b.span_eq ▸ Submodule.mem_top
  refine (Submodule.span_le (p := (Algebra.adjoin R {x, y}).toSubmodule)).2 ?_ hs
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [hb]
  show _ ∈ Algebra.adjoin R {x, y}
  have hx : x ∈ Algebra.adjoin R {x, y} := Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin R {x, y} := Algebra.subset_adjoin (by simp)
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hx _) (Subalgebra.pow_mem _ hy _)
end GlobalTheory.K5.OnDVR
