-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.map_externalProduct_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:35:02.802371+00:00
-- url     : https://prove2.me/submissions/0a52734d-617d-4bb0-aba9-403971bc7f8b

import Definitions.hex_6a.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExistsIsotypicDecomposition
import Definitions.hex_2d.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleExternalProductOfHyps
import Theorems.hex_0d.hex_6a.Thm_P2M_Formalism_MainNotions_LemmaBAlt_map_Psi__63d805e8cd9c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution {O Kf : Type} [CommRing O] [CommRing Kf] (φ : O →+* Kf) {N : ℕ} (r K : ℕ) (LL : Letters (Fin N))
    (B : Fin N → ℕ) (x : PIdx r K LL B) : MvPolynomial.map φ (pvec O r K LL B x) = pvec Kf r K LL B x := by
  unfold pvec PsiPl PsiTan
  rw [map_mul, MvPolynomial.map_rename, MvPolynomial.map_rename, map_Psi', map_Psi']
end Formalism.MainNotions.G.ColumnFamilies
