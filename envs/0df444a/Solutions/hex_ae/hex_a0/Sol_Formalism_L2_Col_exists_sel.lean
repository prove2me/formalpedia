-- Prove2me | solution 1 for Formalism.L2.Col.exists_sel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:20:37.081515+00:00
-- url     : https://prove2.me/submissions/7a1096b5-77cc-4e2a-b27d-6f89dfd70316

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.EigenvalueLevelCeiling
namespace Formalism.L2.Col
theorem _root_.solution (X : Fields) : ∃ sel, IsSel X sel := by
  classical
  have h : ∀ v : HeightOneSpectrum (𝓞 X.F), ∃ P : HeightOneSpectrum (𝓞 X.E),
      P.asIdeal.under (𝓞 X.F) = v.asIdeal := by
    intro v
    obtain ⟨Q, hQm, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 X.E) v.asIdeal
    have hQ0 : Q ≠ ⊥ := by
      intro h0
      apply v.ne_bot
      rw [hQ.over, h0, Ideal.under_bot]
    exact ⟨⟨Q, hQm.isPrime, hQ0⟩, hQ.over.symm⟩
  choose sel hsel using h
  exact ⟨sel, hsel⟩
end Formalism.L2.Col
