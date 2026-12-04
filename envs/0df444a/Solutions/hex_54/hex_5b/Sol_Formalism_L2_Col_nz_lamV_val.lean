-- Prove2me | solution 1 for Formalism.L2.Col.nz_lamV_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:35:28.296193+00:00
-- url     : https://prove2.me/submissions/3596e3b8-07db-4c57-930d-dc2e42676a51

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Theorems.hex_33.hex_e3.Thm_Formalism_L2_Col_RowPar_nz_lamVQ_pos
import Theorems.hex_fd.hex_aa.Thm_Formalism_L2_Col_RowPar_lamV_eq
import Theorems.hex_1c.hex_0a.Thm_Formalism_L2_Col_Wts_lamV_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
variable {X : Fields} {Word : Type} {R : Ranks} {W : Wts X Word R} {j : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hW : W.Ok) (h1 : 1 ≤ j) (h2 : j ≤ R.m) (τ : X.Tau) (a : Fin R.nV) (h : R.r ≤ a.1) :
    ((W.lamV j τ).w (posV R j a) : ℚ) = -(W.row τ).eAt (j - 1) + sV R j := by
  rw [Wts.lamV_eq hW h1 h2 τ (posV R j a)]
  exact RowPar.nz_lamVQ_pos _ h1 h2 a h
end Formalism.L2.Col
