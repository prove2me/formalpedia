-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.normSq_root_of_unity_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:14.658289+00:00
-- url     : https://prove2.me/submissions/2c276653-1aaf-404d-bd23-ce91c014a2ef

import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_MetricDisjointSupportOrthogonal
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_dd.hex_00.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PolynomialFunctionFrameTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Forms NumberField Classical Formalism.UG IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (r : D.what₂.LL) (hr : ∃ n : ℕ, 0 < n ∧ D.what₂.embLL r ^ n = 1) (s : D.what₂.LL →+* ℂ) :
    Complex.normSq (s r) = 1 := by
  obtain ⟨n, hn, h⟩ := hr
  have h1 : r ^ n = 1 := D.what₂.embLL.injective (by rw [map_pow, h, map_one])
  have h2 : s r ^ n = 1 := by rw [← map_pow, h1, map_one]
  have h3 : ‖s r‖ = 1 := by
    have h4 := congrArg norm h2
    rw [norm_pow, norm_one] at h4
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h4
  rw [Complex.normSq_eq_norm_sq, h3, one_pow]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
