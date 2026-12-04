-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.frames_exist_of_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:03:11.681947+00:00
-- url     : https://prove2.me/submissions/d9bc41a1-b480-44c1-a7ab-25e236b71de1

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_5a.hex_a6.Thm_Formalism_IndefR_Seed_FrmC_diagonal_entries_exist
import Theorems.hex_12.hex_d6.Thm_Formalism_IndefR_Seed_FrmC_adapted_relations_of_diagonal
import Theorems.hex_2c.hex_43.Thm_Formalism_IndefR_Seed_FrmC_nfScal_one
import Theorems.hex_90.hex_e2.Thm_Formalism_IndefR_Seed_FrmC_lattice_frames_exist_of_diagonal
import Theorems.hex_33.hex_dd.Thm_Formalism_IndefR_Seed_Frm_framesExist_of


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
theorem _root_.solution {D : D7} (h : IsG2 D) {T : Type} (Pg Sd : Finset (Pl D.host.E)) (Q : T → Finset (Pl D.host.E))
    (hFP : FramePatch D) (hVP : VertexPatch D) (hT : ∀ PP ∈ Pg, ((D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal)
    (hSd : ∀ PP ∈ Sd, PP ∉ Pg → ((2 : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal ∧ ((D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal)
    (hQ : ∀ t, ∀ PP ∈ Q t, PP ∉ Pg → ((2 : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal ∧ ((D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal)
    (hPgN : ∀ PP ∈ Pg, ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal)
    (hPgc : ∀ PP ∈ Pg, ∀ PP', Lev.IsConjPl PP PP' → PP' ≠ PP → PP' ∉ Pg ∧ PP' ∉ Sd ∧ ∀ t, PP' ∉ Q t) :
    Seed.Frm.FramesExist D Pg Sd Q := by
  obtain ⟨pz, lam, hF⟩ := diagonal_entries_exist D h
  exact Seed.Frm.framesExist_of Pg Sd Q hT (eD D) (evD D lam) (zD D pz) (fun _ _ => 1) (fun _ => 1)
    (fun j _ hj => adapted_relations_of_diagonal hF j hj) (fun _ _ _ => one_ne_zero) (fun _ _ => one_ne_zero)
    (fun PP _ j _ _ i _ => by rw [nfScal_one]; exact map_one _)
    (lattice_frames_exist_of_diagonal hF Pg Sd Q hFP hVP hSd hQ hPgN hPgc)
end Formalism.IndefR.Seed.FrmC
