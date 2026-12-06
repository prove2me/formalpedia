-- Prove2me | solution 1 for GlobalTheory.Mem.Top.V4.Model.ev_recOK
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:41:33.574963+00:00
-- url     : https://prove2.me/submissions/eb1d1964-f3fa-445f-ab7a-e43c84661b66

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_63.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsMuIsRamified
import Definitions.hex_f3.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_NotMtStableOfFree
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Definitions.hex_6e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsParametersOver
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FourMulRootLt
import Definitions.hex_e4.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStagesClauses
import Theorems.hex_50.hex_31.Thm_GlobalTheory_Mem_Full_dgam_pos_and_full
import Theorems.hex_63.hex_87.Thm_GlobalTheory_Mem_Top_TamePow_tame_of_pow
import Theorems.hex_6e.hex_9b.Thm_GlobalTheory_Mem_Top_TwFin_finite_pl
import Theorems.hex_34.hex_29.Thm_GlobalTheory_Mem_Top_V4_Model_ev_imp
import Theorems.hex_ef.hex_f7.Thm_GlobalTheory_Mem_Top_V4_Model_mem_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.V4 GlobalTheory.Mem.Top.V4.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
theorem solution : Ev fun K => ∀ (X : Stages) (f : Fr X.B.toPre) (T : TwDat X.B) (_ : _root_.GlobalTheory.Mem.Top.V4.Core K X f T), RecOK K.s K.C K.cD X.toD7 :=
  ev_imp TamePow.tame_of_pow fun _ hK X _ T c =>
    ⟨c.del, c.etaF, fun w hw j h1 h2 => by
        have a := c.row.untw w hw j h1 h2
        have b := c.row.untw (X.toD7.what₂.places.conj w) ((X.toD7.what₂.muAt_conj w).trans hw) j h1 h2
        unfold Rows.Data.Aj
        rw [hw, a.1, a.2, b.1]
        rfl,
      (TwFin.finite_pl X.B T.pl).subset fun w hw => c.mu.sub w ((mem_iff c.mu w).2 hw),
      (Full.dgam_pos_and_full X.toD7).1, (Full.dgam_pos_and_full X.toD7).2, hK X c.isOver c.chiT, c.col.mink, c.col.atT⟩
