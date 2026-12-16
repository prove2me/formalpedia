-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Short.Crofton.isSigmaCompact_cone_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:29:05.35793+00:00
-- url     : https://prove2.me/submissions/231de3fc-9508-4110-a796-7e3508d5d118

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Theorems.hex_07.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_isClosed_coneSet_ab7a54df5c4b
import Theorems.hex_9c.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsConeSetB_inter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.Ar.Short.Crofton
theorem _root_.solution {n : ℕ} (h : HermNorm n) (J : Ideal (MvPolynomial (Fin n) ℂ))
    {A : Set (EuclideanSpace ℂ (Fin n))} (hA : IsOpen A) : IsSigmaCompact (coneSet h J ∩ A) := by
  have hcl : IsClosed (coneSet h J) := isClosed_coneSet h J
  obtain ⟨F, hF, -, hU, -⟩ := hA.exists_iUnion_isClosed
  rw [← hU, Set.inter_iUnion]
  exact isSigmaCompact_iUnion _ fun i =>
    IsSigmaCompact.of_isClosed_subset isSigmaCompact_univ (hcl.inter (hF i)) (Set.subset_univ _)
end GlobalTheory.CompanionTheory.Ar.Short.Crofton
