-- Prove2me | solution 1 for GlobalTheory.HerbCore.det_diagMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:16.18916+00:00
-- url     : https://prove2.me/submissions/babef1db-cfd0-4ac3-b332-7f3deb6eff94

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLengthFiltrationInterKerCofactorLinearFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HerbCore
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S] [DecidableEq S]
  {a : S → Int0 v} {N : ℕ} {Fil : Submodule (RS a) (Fin N → RS a)}
namespace GlobalTheory.HerbCore
theorem _root_.solution (τ : S) :
    LinearMap.det (diagMul v a Fil τ) =
      ∏ s : {s // s ≠ τ}, ((a s.1 : C) - (a τ : C)) ^ eigRank v a Fil s.1 := by
  let bs : ∀ s : {s // s ≠ τ}, Basis (Fin (finrank C (compSpan v a Fil s.1))) C (compSpan v a Fil s.1) :=
    fun s => Module.finBasis C _
  let B := Pi.basis bs
  rw [← LinearMap.det_toMatrix B]
  have hM : LinearMap.toMatrix B B (diagMul v a Fil τ) =
      Matrix.diagonal (fun σ => (a σ.1.1 : C) - (a τ : C)) := by
    ext σ ρ
    rw [LinearMap.toMatrix_apply]
    have : diagMul v a Fil τ (B ρ) = ((a ρ.1.1 : C) - (a τ : C)) • B ρ := by
      funext s
      simp only [B, Pi.basis_apply, diagMul, LinearMap.pi_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, Pi.smul_apply]
      by_cases h : s = ρ.1
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    rw [this, map_smul, B.repr_self, Matrix.diagonal_apply, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : ρ = σ
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hM, Matrix.det_diagonal, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl
end GlobalTheory.HerbCore
