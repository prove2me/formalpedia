-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Final.thmT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:04:22.584426+00:00
-- url     : https://prove2.me/submissions/f46d9eef-cf9d-4011-88cd-5c57f3f6551c

import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_TraceForm
import Definitions.hex_b9.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_NilCore
import Definitions.hex_78.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_Imports
import Definitions.hex_73.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_TraceFormAlt
import Theorems.hex_32.hex_ed.Thm_PositivityTheory_RgUd_TP_Final_traceForm
import Theorems.hex_ce.hex_f0.Thm_PositivityTheory_RgUd_TP_Final_unimod
import Theorems.hex_87.hex_da.Thm_PositivityTheory_RgUd_TP_Final_desc
import Theorems.hex_d5.hex_e2.Thm_PositivityTheory_RgUd_TP_Final_locOff
import Theorems.hex_f4.hex_f8.Thm_PositivityTheory_RgUd_TP_Final_locAll
import Theorems.hex_68.hex_df.Thm_PositivityTheory_RgUd_TP_Final_transl
import Theorems.hex_a6.hex_7c.Thm_PositivityTheory_RgUd_TP_Final_nilCore
import Theorems.hex_6f.hex_ea.Thm_PositivityTheory_RgUd_TP_Final_van_of
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_71.hex_91.Thm_GlobalTheory_ThetaAlgebraic_Good_transl
import Theorems.hex_3b.hex_16.Thm_PositivityTheory_RgUd_TP_Desc_Final_desc
import Theorems.hex_4e.hex_2c.Thm_PositivityTheory_RgUd_TP_Loc_Final_locAll
import Theorems.hex_e9.hex_94.Thm_PositivityTheory_RgUd_TP_Loc_Final_locOff
import Theorems.hex_ae.hex_d6.Thm_PositivityTheory_RgUd_TP_Loc_Final_traceForm
import Theorems.hex_6d.hex_81.Thm_PositivityTheory_RgUd_TP_Loc_Final_transl
import Theorems.hex_43.hex_16.Thm_PositivityTheory_RgUd_TP_Loc_Final_unimod
import Theorems.hex_7f.hex_27.Thm_PositivityTheory_RgUd_TP_Loc_Ptf_traceForm
import Theorems.hex_ca.hex_8d.Thm_PositivityTheory_RgUd_TP_Loc_Ptransl_transl
import Theorems.hex_48.hex_29.Thm_PositivityTheory_RgUd_TP_Loc_Uni_unimod
import Theorems.hex_08.hex_4b.Thm_PositivityTheory_RgUd_TP_Nil_Base_van_of
import Theorems.hex_32.hex_e0.Thm_PositivityTheory_RgUd_TP_Nil_Final_nilCore


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Final
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Final
theorem _root_.solution (p : ℕ) [Fact p.Prime] [CharP k p] : PositivityTheory.RgUd.ThmT k := by
  intro n Z hcomm hred ξ hsupp hinv f hf
  have hU := unimod k (traceForm k)
  exact van_of k (desc k p hU) (locOff k) (locAll k) (transl k) (nilCore k (traceForm k) hU) n Z ⟨hcomm, hred⟩ ξ
    (fun g hg h0 => hsupp g hg fun p hp => h0 p ⟨hp, Set.mem_univ _⟩) (fun g hg f hf => hinv g hg f hf) f hf
end PositivityTheory.RgUd.TP.Final
