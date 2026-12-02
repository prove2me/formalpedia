-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_HermDatum_lieComp_smul_22bc3846bfd2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:37:48.989768+00:00
-- url     : https://prove2.me/submissions/b1e4caf7-232f-4c66-8446-b6c5b92fd500

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexConjugate ComplexOrder
open GroundTheory.Heights₂.Heights.NineStatements.HermDatum
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
  (A : HermDatum Em Ψ N j)
namespace GroundTheory.Heights₂.Heights.NineStatements.HermDatum
theorem _root_.solution (hj : j ≤ N) (P : Matrix (Fin N) (Fin N) ℂ) (τ : Ψ) (ω : 𝓞 Em)
    (v : Fin N → Em) (c : Fin (N - j)) :
    A.lieComp hj P τ (ω • v) c = A.emb τ (ω : Em) * A.lieComp hj P τ v c := by
  have h : (fun a => A.emb τ ((ω • v) a)) = A.emb τ (ω : Em) • fun a => A.emb τ (v a) := by
    ext a
    simp [Algebra.smul_def]
  unfold lieComp
  rw [h, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring
end GroundTheory.Heights₂.Heights.NineStatements.HermDatum
