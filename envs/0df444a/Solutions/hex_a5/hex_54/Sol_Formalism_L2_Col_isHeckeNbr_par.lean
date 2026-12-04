-- Prove2me | solution 1 for Formalism.L2.Col.isHeckeNbr_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:23:17.19077+00:00
-- url     : https://prove2.me/submissions/8965007a-0b0a-4bdb-ad15-3a3ad4ded599

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_55.hex_b4.Thm_Formalism_L2_Col_hi_quot
import Theorems.hex_2b.hex_df.Thm_Formalism_L2_Col_hi_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {γ δ : 𝓞 E} (hgd : γ + δ = 1) {X X' Y Y' : Submodule (𝓞 E) (Sp E n)}
    (hXX' : HiRel γ X X') (hYY' : HiRel γ Y Y') (hXY : HiRel δ X Y) (hX'Y' : HiRel δ X' Y')
    {P : Ideal (𝓞 E)} {i : ℕ} (h : IsHeckeNbr P i X Y) : IsHeckeNbr P i X' Y' := by
  obtain ⟨h1, h2, ⟨e⟩⟩ := h
  obtain ⟨q⟩ := hi_quot hgd hXX' hYY' hXY hX'Y'
  exact ⟨hi_transport hgd hYY' hXX' hX'Y'.2 h1, hi_transport hgd hXX' hYY' hX'Y'.1 h2, ⟨q.symm.trans e⟩⟩
end Formalism.L2.Col
