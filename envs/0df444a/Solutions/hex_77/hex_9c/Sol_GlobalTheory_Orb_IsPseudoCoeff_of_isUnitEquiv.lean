-- Prove2me | solution 1 for GlobalTheory.Orb.IsPseudoCoeff.of_isUnitEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:00:11.560808+00:00
-- url     : https://prove2.me/submissions/b3f1b340-648d-4d3d-bd36-394901609085

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Theorems.hex_61.hex_a2.Thm_GlobalTheory_Orb_IsUnitEquiv_hasTrace
import Theorems.hex_76.hex_48.Thm_GlobalTheory_Orb_IsCharFn_of_isUnitEquiv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AdelicU GlobalTheory.OpTrace NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff InnerProductSpace Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H n V W : Type} [Group H] [TopologicalSpace H] [Fintype n] [DecidableEq n] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [MeasurableSpace H]
  {ι : H →* Matrix n n ℂ} {μ : Measure H} {c : ℝ≥0}
variable [CompleteSpace V] [CompleteSpace W]
namespace GlobalTheory.Orb
namespace IsPseudoCoeff
theorem _root_.solution {D : H →* (V →L[ℂ] V)} {D' : H →* (W →L[ℂ] W)} (hD : IsUnitEquiv D D')
    {f : H → ℂ} (h : IsPseudoCoeff ι μ D f) : IsPseudoCoeff ι μ D' f := by
  obtain ⟨Θ, hΘ, hO⟩ := h.orb_compact
  exact ⟨h.mem, hD.hasTrace h.trace_self,
    fun U _ _ _ π h1 h2 h3 h4 => h.trace_other U π h1 h2 h3 fun h5 => h4 (h5.trans hD), h.orb_noncompact,
    Θ, hΘ.of_isUnitEquiv hD, hO⟩
end IsPseudoCoeff
end GlobalTheory.Orb
