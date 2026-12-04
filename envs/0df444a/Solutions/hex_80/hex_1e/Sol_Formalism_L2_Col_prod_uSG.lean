-- Prove2me | solution 1 for Formalism.L2.Col.prod_uSG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:10:48.851052+00:00
-- url     : https://prove2.me/submissions/3c60cc31-fa0c-4662-ba76-ff47124bdcdd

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
variable {X : Fields} {n r : ℕ}
variable {SG0 Q : Finset (HeightOneSpectrum (𝓞 X.E))}
open Classical
namespace Formalism.L2.Col
theorem _root_.solution {M : Type} [CommMonoid M] (f : SG0 → M) :
    (∏ w : uSG SG0 Q, if hw : w.1 ∈ SG0 then f ⟨w.1, hw⟩ else 1) = ∏ w : SG0, f w := by
  symm
  apply Fintype.prod_of_injective (inlSG (Q := Q))
  · intro a b hab
    exact Subtype.ext (congrArg (fun w : uSG SG0 Q => w.1) hab)
  · intro w hw
    rw [dif_neg]
    intro hm
    exact hw ⟨⟨w.1, hm⟩, rfl⟩
  · intro w
    rw [dif_pos (show (inlSG (Q := Q) w).1 ∈ SG0 from w.2)]
    rfl
end Formalism.L2.Col
