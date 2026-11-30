-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_Kpair_eq_ab0c35ca5923
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:46:58.921831+00:00
-- url     : https://prove2.me/submissions/64ad49c5-98d5-492b-a534-df502472bf38

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_96.hex_33.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_placeProd_4877ff01ec9a
import Theorems.hex_ad.hex_df.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_chRatio_eq_fba26ae3cdb4
import Theorems.hex_cf.hex_62.Thm_P2M_Formalism_MainNotions_BridgeLemma__onePlusChSh_conjugate_11b5d0fde7ed
import Theorems.hex_20.hex_d3.Thm_P2M_Formalism_MainNotions_BridgeLemma__onePlusChSh_nonneg_36bc53efdea4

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
open NumberField
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hrd : 0 < D.host.rdE) (t t' : D.s.Term u u') :
    placeProd (fun τ : D.host.E →+* ℂ => onePlusChSh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) τ *
      onePlusChSh (Tu D u) (Tu D u') (X.fl t) (X.fl' t') τ) = rows_Kt Y t * rows_Kt Y t' := by
  have e : X.fl t = X.fl t' := (Y.fl_eq t).trans (Y.fl_eq t').symm
  rw [rows_placeProd D _ (fun φ => by rw [onePlusChSh_conjugate, onePlusChSh_conjugate])
    (fun φ => mul_nonneg (onePlusChSh_nonneg _ _ _ _ _) (onePlusChSh_nonneg _ _ _ _ _)), Finset.prod_mul_distrib]
  congr 1
  · unfold rows_Kt
    exact Finset.prod_congr rfl fun τ _ => (rows_chRatio_eq Y hrd t τ).symm
  · unfold rows_Kt
    rw [e]
    exact Finset.prod_congr rfl fun τ _ => (rows_chRatio_eq Y hrd t' τ).symm
end Formalism.MainNotions.BridgeLemma₂
