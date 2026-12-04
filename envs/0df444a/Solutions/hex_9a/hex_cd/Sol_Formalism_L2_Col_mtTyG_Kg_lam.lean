-- Prove2me | solution 1 for Formalism.L2.Col.mtTyG_Kg_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:39:36.275146+00:00
-- url     : https://prove2.me/submissions/f7dbc1ca-ccb6-454b-b05c-596047a9afad

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_9b.hex_d1.Thm_Formalism_L2_Col_lamPar_bot
import Theorems.hex_c3.hex_16.Thm_Formalism_L2_Col_detChar_inv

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
theorem _root_.solution (j : ℕ) (M : GL (Fin R.nV) (𝓞 X.E ⧸ w.1.asIdeal)) (h1 : M ∈ (mtTyG Ch (rKg X Pr R) j w).H)
    (h2 : M ∈ (mtTyK Ch j w).H) : (mtTyG Ch (rKg X Pr R) j w).lam ⟨M, h1⟩ = (mtTyK Ch j w).lam ⟨M, h2⟩ := by
  show (lamPar (r_le_nV R) [R.t] (1 : ↥(⊥ : Subgroup _) →* X.Kˣ) fun _ => chiAt Ch w (j - 1))⁻¹ ⟨M, h1⟩ =
    lamK (fun _ => (chiAt Ch w (j - 1))⁻¹) R.nV R.r [R.t] ⟨M, h2⟩
  rw [MonoidHom.inv_apply, lamPar_bot (r_le_nV R) _ _ M h1 h2]
  unfold lamK
  rw [detChar_inv (fun _ => chiAt Ch w (j - 1))]
  rfl
end Formalism.L2.Col
