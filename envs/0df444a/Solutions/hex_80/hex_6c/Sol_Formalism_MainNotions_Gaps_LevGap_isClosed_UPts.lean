-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.isClosed_UPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:07:21.435165+00:00
-- url     : https://prove2.me/submissions/6b2b136b-95bf-4a65-80e6-cba13cf72e60

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_ff.hex_9d.Thm_Formalism_MainNotions_Gaps_LevGap_ringT
import Theorems.hex_8d.hex_6f.Thm_Formalism_MainNotions_Gaps_LevGap_t2T
import Theorems.hex_f0.hex_15.Thm_Formalism_MainNotions_Gaps_LevGap_sigR_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R]
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable [TopologicalSpace R] [IsTopologicalRing R]
attribute [local instance] Formalism.MainNotions.Gaps.LevGap.topT
attribute [local instance] Formalism.MainNotions.Gaps.LevGap.modT
variable [FiniteDimensional F E]
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution [T2Space R] {n : Type} [Fintype n] [DecidableEq n] (σ : E →ₐ[F] E)
    (J : Matrix n n E) : IsClosed (UPts σ J R : Set (GL n (E ⊗[F] R))) := by
  have := ringT (F := F) (E := E) R
  have := t2T (F := F) (E := E) R
  have hc : Continuous fun g : GL n (E ⊗[F] R) =>
      cT (sigR σ R) (g : Matrix n n (E ⊗[F] R)) * J.map (inclE (F := F) R) * (g : Matrix n n (E ⊗[F] R)) := by
    unfold cT
    exact (((Units.continuous_val.matrix_map (sigR_cont R σ)).matrix_transpose).matrix_mul
      continuous_const).matrix_mul Units.continuous_val
  exact isClosed_eq hc continuous_const
end Formalism.MainNotions.Gaps.LevGap
