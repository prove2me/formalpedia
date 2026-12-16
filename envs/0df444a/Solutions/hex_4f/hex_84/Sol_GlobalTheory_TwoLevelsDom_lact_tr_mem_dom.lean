-- Prove2me | solution 1 for GlobalTheory.TwoLevelsDom.lact_tr_mem_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:27:14.736436+00:00
-- url     : https://prove2.me/submissions/d6c9128d-5bd3-45f8-b84e-354ce1e05eb4

import Mathlib
import Definitions.hex_f9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtEmbedding
import Definitions.hex_a5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemDomOfIsom
import Definitions.hex_26.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainTransporterMemDomain
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_ZM_RepBC_rr
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares GlobalTheory.ShareOn GlobalTheory.ShareOn.Reading
open GlobalTheory GlobalTheory.TwoLevelsDom
namespace GlobalTheory.TwoLevelsDom
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {rr : ℕ} {U C : Type} [Group U] [MulAction U C] (M : TwoLevels E rr U C) (g : U) (c : C) (x : Frame M.Ψ rr), x ∈ M.dom → lact (M.tr g c) x ∈ M.dom :=
  fun M g c _x hx => GlobalTheory.CuspEmb.lact_tr_mem M g c hx
end GlobalTheory.TwoLevelsDom
