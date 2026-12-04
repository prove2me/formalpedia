-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.frames_exist_of_diagonal_type_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:14:09.070139+00:00
-- url     : https://prove2.me/submissions/d0953e45-dbd5-4cff-b83e-766f15b55272

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_60.hex_7e.Thm_Formalism_IndefR_Seed_FrmC_frames_exist_of_diagonal
import Theorems.hex_f5.hex_28.Thm_Formalism_IndefR_Seed_FrmC_g_mem_of_typePlaces
import Theorems.hex_6e.hex_c1.Thm_Formalism_IndefR_Seed_Frm_T_notMem_of_typePlaces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution {D : D7} (h : IsG2 D) {T : Type} {pb : Fin 2 → 𝓞 D.host.E}
    (Pg Sd : Finset (Pl D.host.E)) (Q : T → Finset (Pl D.host.E)) (hPg : Formalism.IndefR.Lev.IsTypePlaces (D := D) D.host.g pb Pg)
    (hFP : FramePatch D) (hVP : VertexPatch D)
    (hSd : ∀ PP ∈ Sd, PP ∉ Pg → ((2 : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal ∧ ((D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal)
    (hQ : ∀ t, ∀ PP ∈ Q t, PP ∉ Pg → ((2 : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal ∧ ((D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal)
    (hPgc : ∀ PP ∈ Pg, ∀ PP', Lev.IsConjPl PP PP' → PP' ≠ PP → PP' ∉ Pg ∧ PP' ∉ Sd ∧ ∀ t, PP' ∉ Q t) :
    Seed.Frm.FramesExist D Pg Sd Q :=
  frames_exist_of_diagonal h Pg Sd Q hFP hVP (Seed.Frm.T_notMem_of_typePlaces hPg) hSd hQ (g_mem_of_typePlaces hPg) hPgc
end Formalism.IndefR.Seed.FrmC
