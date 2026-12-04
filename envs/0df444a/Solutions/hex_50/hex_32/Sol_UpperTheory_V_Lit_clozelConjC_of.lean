-- Prove2me | solution 1 for UpperTheory.V.Lit.clozelConjC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:50:58.854099+00:00
-- url     : https://prove2.me/submissions/43ee109a-79a7-4b8b-bfcd-f6f1d9eb487f

import Mathlib
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_95.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ClozelConjCOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af
open UpperTheory UpperTheory.V UpperTheory.V.Lit
namespace UpperTheory.V.Lit
theorem _root_.solution (hF : FinExC) (h : ConjC) : Published.ClozelConjC := by
  intro E _ _ _ a ha π hπ σ
  obtain ⟨τ, hτ⟩ := hF E a π
  obtain ⟨π', h1, h2⟩ := h E a ha π hπ τ hτ σ
  obtain ⟨τ', hτ'⟩ := hF E a π'
  refine ⟨π', τ, τ', hτ, hτ', h1 τ' hτ', fun φ m hm => h2 _ m ?_⟩
  convert hm using 1
  exact RingHom.ext fun x => σ.symm_apply_apply _
end UpperTheory.V.Lit
