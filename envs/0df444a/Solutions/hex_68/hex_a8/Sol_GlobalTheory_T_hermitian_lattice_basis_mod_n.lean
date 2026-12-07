-- Prove2me | solution 1 for GlobalTheory.T.hermitian_lattice_basis_mod_n
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:21:10.653116+00:00
-- url     : https://prove2.me/submissions/8d113df4-7b6b-4d6f-992b-8cf535c385e8

import Mathlib
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModN
import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_c6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModNStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_cb.hex_14.Thm_GlobalTheory_OrthoFrame_frame
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (N : ℕ), 0 < N → ∀ T : 𝓞 E →+ ℤ, (∀ c, T (H.bar c) = - T c) → (∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T (c * d)) → ∃ b : 𝓞 E, c = N • b) → ∃ e : Fin (D.p + D.q) → D.La, (∀ a : D.La, ∃ c : Fin (D.p + D.q) → 𝓞 E, D.ModN N (a - ∑ i, c i • e i)) ∧ ∀ c d : Fin (D.p + D.q) → 𝓞 E, (N : ℤ) ∣ D.EF (∑ i, c i • e i) (∑ i, d i • e i) - ∑ i, T (c i * H.bar (d i)) := by
  first | exact @GlobalTheory.OrthoFrame.frame | exact GlobalTheory.OrthoFrame.frame | (intros; apply GlobalTheory.OrthoFrame.frame <;> assumption)
end _root_.GlobalTheory.T
