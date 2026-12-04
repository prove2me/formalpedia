-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.aut_local_of_HDS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:39:07.23262+00:00
-- url     : https://prove2.me/submissions/1b7e5ad0-4f23-4c8c-bd12-4634fb30a363

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Theorems.hex_97.hex_85.Thm_Formalism_MainNotions_S_Inh_aut_isHCParam_lamS
import Theorems.hex_43.hex_ee.Thm_Formalism_MainNotions_S_Inh_aut_exists_lowUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open MeasureTheory NumberField Matrix Finset IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] unitary_points_rank_zero_subsingleton
attribute [local instance] aut_compact_allPos
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (h : aut_HDS) (D : D7) (τ : D.what₂.Tau) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin D.R.r) (Fin D.R.r) ℂ → (H →L[ℂ] H)) (w : H),
      IsDS (epsS D.R) (lamS D.R (D.hc τ)) σ ∧ IsLowUnit (epsS D.R) (lamS D.R (D.hc τ)) σ w := by
  obtain ⟨H, i1, i2, σ, hσ⟩ := h D.R.r (epsS D.R) (lamS D.R (D.hc τ)) (aut_isHCParam_lamS D.R (D.hc τ))
  obtain ⟨w, hw⟩ := aut_exists_lowUnit hσ
  exact ⟨H, i1, i2, σ, w, hσ, hw⟩
end Formalism.MainNotions.S.Inh
