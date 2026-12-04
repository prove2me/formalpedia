-- Prove2me | solution 1 for Formalism.L2.Col.levelV_unipotent_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:54:03.086245+00:00
-- url     : https://prove2.me/submissions/36e05977-1093-4fae-b17c-273733a16b76

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_cf.hex_03.Thm_Formalism_L2_Col_lamPar_psiU
import Theorems.hex_3a.hex_0f.Thm_Formalism_L2_Col_lamGen_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (w : {w // w ∈ Pr.vGs})
namespace Formalism.L2.Col
theorem _root_.solution (j : ℕ) (M : GL (Fin R.nV) (𝓞 X.E ⧸ w.1.asIdeal)) (h1 : M ∈ (mtTyG Ch (rP0 Ch) j w).H)
    (h2 : M ∈ HV (𝓞 X.E ⧸ w.1.asIdeal) R.nV R.r R.t) :
    (mtTyG Ch (rP0 Ch) j w).lam ⟨M, h1⟩ = lamV (Ch.psi0 w) (chiAt Ch w (j - 1)) R.nV R.r R.t ⟨M, h2⟩ := by
  unfold lamV
  rw [lamGen_inv (Ch.psi0 w) (fun _ => chiAt Ch w (j - 1)), MonoidHom.inv_apply,
    ← lamPar_psiU (r_le_nV R) _ _ _ M h1 h2]
  rfl
end Formalism.L2.Col
