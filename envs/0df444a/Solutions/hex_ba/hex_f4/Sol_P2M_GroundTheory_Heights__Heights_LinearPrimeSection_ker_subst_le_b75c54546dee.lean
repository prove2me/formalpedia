-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeSection_ker_subst_le_b75c54546dee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:09:54.889229+00:00
-- url     : https://prove2.me/submissions/6081ac72-f0fe-4370-a3cc-5105d6348595

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
import Theorems.hex_83.hex_11.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_ellForm_b5902500d1a3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
omit [Fintype T]
namespace GroundTheory.Heights₂.Heights.LinearPrimeSection
theorem _root_.solution {n : ℕ} (M : T → Fin (n + 2) → k) (c : T) (j₀ : Fin (n + 2)) (h : M c j₀ ≠ 0)
    (f : MvPolynomial (Option (Fin (n + 2))) k) (hf : subst M c j₀ f = 0) : f ∈ Ideal.span {ellForm M c} := by
  simpa [hf] using subst_ellForm M c j₀ h f
end GroundTheory.Heights₂.Heights.LinearPrimeSection
