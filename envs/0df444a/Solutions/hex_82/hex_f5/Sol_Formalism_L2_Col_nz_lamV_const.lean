-- Prove2me | solution 1 for Formalism.L2.Col.nz_lamV_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:46:53.96227+00:00
-- url     : https://prove2.me/submissions/5a043323-ccd5-409f-9ac6-2b84db4794fe

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Theorems.hex_54.hex_5b.Thm_Formalism_L2_Col_nz_lamV_val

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
theorem _root_.solution (hW : W.Ok) (h1 : 1 ≤ j) (h2 : j ≤ R.m) (τ : X.Tau) (a b : Fin R.nV) (ha : R.r ≤ a.1)
    (hb : R.r ≤ b.1) : (W.lamV j τ).w (posV R j a) = (W.lamV j τ).w (posV R j b) := by
  have h3 : ((W.lamV j τ).w (posV R j a) : ℚ) = ((W.lamV j τ).w (posV R j b) : ℚ) := by
    rw [nz_lamV_val hW h1 h2 τ a ha, nz_lamV_val hW h1 h2 τ b hb]
  exact_mod_cast h3
end Formalism.L2.Col
