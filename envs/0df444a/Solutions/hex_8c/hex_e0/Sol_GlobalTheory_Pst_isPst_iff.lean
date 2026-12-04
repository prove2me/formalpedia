-- Prove2me | solution 1 for GlobalTheory.Pst.isPst_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:51:21.251275+00:00
-- url     : https://prove2.me/submissions/9d440519-e418-49bd-8e28-64d9e164ba97

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  (LL : Type) [Field LL] [Algebra ℚ_[l] LL]
  (V : Type) [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
variable {LL V}
variable {K : FinExt l} (ρ : Representation LL ↥(GK K) V)
variable [FiniteDimensional ℚ_[l] V]
namespace GlobalTheory.Pst
theorem _root_.solution : IsPst P ρ ↔ FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ) ∧
    finrank ↥(MaximalUnramifiedExtension l) (DpstUr P ρ) = finrank ℚ_[l] V := by
  constructor
  · intro h
    refine ⟨Module.rank_lt_aleph0_iff.mp (by rw [h]; exact Module.rank_lt_aleph0 _ _), ?_⟩
    rw [finrank, finrank, h]
  · rintro ⟨h1, h2⟩
    rw [IsPst, ← finrank_eq_rank, ← finrank_eq_rank, h2]
end GlobalTheory.Pst
