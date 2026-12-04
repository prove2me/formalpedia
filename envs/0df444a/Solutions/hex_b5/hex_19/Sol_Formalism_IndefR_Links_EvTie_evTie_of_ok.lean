-- Prove2me | solution 1 for Formalism.IndefR.Links.EvTie.evTie_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:36:19.289226+00:00
-- url     : https://prove2.me/submissions/13931ffd-ba55-4d95-8bdb-adcfe433feed

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_bb.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_EvTieP
import Theorems.hex_f1.hex_cb.Thm_Formalism_IndefR_Links_EvTie_evTie_of_det
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dd.hex_68.Thm_Formalism_L2_DIV_BlockDat_HZ_det
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Links.EvTie
open Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.BasicNotions Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Links.EvTie
theorem _root_.solution {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
    {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {s : ℕ} (hOk : A3.fam3.Ok3 s) (F : Face3 D A3)
    (X : CxData A3.fam3.amb3) : X.EVTie F.cr F.cv (F.eV X.zs) :=
  evTie_of_det F X fun t =>
    BlockDat.HZ_det hOk.ok2.conj (hOk.ok2.what₂ t) (fun χ hχ => hOk.ok2.irr χ hχ)
end Formalism.IndefR.Links.EvTie
