-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt.exists_col_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:43.56218+00:00
-- url     : https://prove2.me/submissions/af56983a-a881-46a5-944b-1773f327d65b

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_48.hex_1a.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_TorusThetaNorms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms
open NumberField Complex ReciprocityTheory.ChartRestriction.G
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt
variable {D : FD.Data E r} {w0 : 𝓞 E} {x : FD.Frame D.Ψ r} (T : TorusAt D w0 x)
namespace GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt
theorem _root_.solution (τ : D.Ψ) (i : Fin (T.X.dim (ComplexEmbedding.conjugate τ.1))) :
    ∃ a : Fin r, (a : ℕ) + i + 1 = D.p0 := by
  have h1 := T.dim_conj τ
  have h2 := i.isLt
  have h3 := D.p0_le
  exact ⟨⟨D.p0 - 1 - i, by omega⟩, by simp only; omega⟩
end GlobalTheory.IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt
