-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Idx.IdxHyp.U_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:47:32.319424+00:00
-- url     : https://prove2.me/submissions/a4427504-ebfb-4076-8710-7ac275fc66cc

import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx
import Theorems.hex_ef.hex_e3.Thm_Formalism_MainNotions_Gaps_LG_Par_Uloc_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Idx
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {k : ℕ} (P : Par F E k)
variable {P} {f : ℕ}
namespace Formalism.MainNotions.Gaps.CC.Idx
namespace IdxHyp
theorem _root_.solution (h : IdxHyp P f) (S : P.Splits) :
    P.U S ≤ levelAfL P.σ P.J (Formalism.MainNotions.StandardLattice.stdLat E k) := by
  rw [Kstd_eq, m_U_eq]
  exact inf_le_inf_left _ (iInf_mono fun v => Subgroup.comap_mono (h.Uloc_le S v))
end IdxHyp
end Formalism.MainNotions.Gaps.CC.Idx
