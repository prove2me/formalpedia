-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsArithVar_eq_of_le_572a15314c7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:40:45.288881+00:00
-- url     : https://prove2.me/submissions/54ed2cb7-6159-4f3c-a9db-c1f02baf69f0

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace IsArithVar
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {P W : Ideal (MRing ι)} {d : ℕ} (hP : IsArithVar P d) (hW : IsArithVar W d) (hPW : P ≤ W) : P = W := by
  by_contra hne
  obtain ⟨g, hgW, hgP⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hPW hne)
  have : P.IsPrime := hP.2.1.1
  have hr : Ideal.Quotient.mk P g ∈ nonZeroDivisors (MRing ι ⧸ P) :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  have h := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hPW)
    (Ideal.Quotient.factor_surjective hPW) hr (by
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hgW)
  rw [hP.2.2.2, hW.2.2.2] at h
  have h' : d + Fintype.card K + 1 ≤ d + Fintype.card K := by exact_mod_cast h
  omega
end IsArithVar
end GroundTheory.Heights₂.Heights.HilbertSamuel
