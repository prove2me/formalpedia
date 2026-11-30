-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_RowsF_of_one_b3f4254b57ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:42:40.953761+00:00
-- url     : https://prove2.me/submissions/8955c19c-5e0a-4fa3-9e67-939420419bc9

import Definitions.hex_cc.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsKB
import Definitions.hex_18.hex_e8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsAll
import Theorems.hex_cf.hex_90.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_DegF_of__20fdeb62d55c
import Theorems.hex_67.hex_3a.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_NDF_of_c7d982576565
import Theorems.hex_e3.hex_82.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_RowsF_of_c5722ff15aa9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hAdm : VanishingOnXAndXPlus.AdmF Fm C1 X Y) (hAmp : rows_AmpF Fm C1) (hT : rows_TiesF Fm C1 X Y)
    (hOne : rows_OneF Fm C1 X Y) : RowsF Fm C1 X Y :=
  rows_RowsF_of Fm C1 X Y (rows_NDF_of Fm C1 X Y hAdm hAmp hT) (rows_DegF_of' Fm C1 X Y hAdm hAmp hT) hOne
end Formalism.MainNotions.BridgeLemma₂
