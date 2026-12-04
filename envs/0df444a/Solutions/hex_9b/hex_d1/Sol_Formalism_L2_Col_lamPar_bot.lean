-- Prove2me | solution 1 for Formalism.L2.Col.lamPar_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:13:53.081338+00:00
-- url     : https://prove2.me/submissions/0734a462-fc5d-4bd4-804f-c1121f1334af

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas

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
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (h : r ≤ n) (bl : List ℕ) (χ : ℕ → κˣ →* Kˣ) (M : GL (Fin n) κ)
    (h1 : M ∈ HPar n κ h bl ⊥) (h2 : M ∈ HK n κ r bl) :
    lamPar h bl (1 : ↥(⊥ : Subgroup (GL (Fin r) κ)) →* Kˣ) χ ⟨M, h1⟩ = lamK χ n r bl ⟨M, h2⟩ := by
  unfold lamPar lamK
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.one_apply, one_mul]
  rfl
end Formalism.L2.Col
