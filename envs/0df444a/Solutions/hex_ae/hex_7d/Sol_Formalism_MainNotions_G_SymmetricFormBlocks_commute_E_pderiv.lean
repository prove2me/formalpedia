-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.commute_E_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:25:21.591593+00:00
-- url     : https://prove2.me/submissions/9ffba670-ebd5-42ee-bae2-e15dee04c62f

import Definitions.hex_31.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PhisBSelfAdj
import Definitions.hex_62.hex_ff.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_PhiInt
import Definitions.hex_e3.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommuteEPderiv
import Theorems.hex_3e.hex_5a.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_pderiv_mul_free
import Theorems.hex_90.hex_d2.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_pderiv_pair_free

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {σ : Type} {r : ℕ}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (w e : Fin r → σ) (v : σ) (hw : ∀ c, w c ≠ v) (he : ∀ c, e c ≠ v) :
    Commute (Formalism.GM.tieE (k := ℚ_[p]) w e) (pderiv v : Derivation ℚ_[p] (MvPolynomial σ ℚ_[p]) (MvPolynomial σ ℚ_[p])).toLinearMap := by
  refine LinearMap.ext fun f => ?_
  show (∑ c, X (w c) * X (e c)) * pderiv v f = pderiv v ((∑ c, X (w c) * X (e c)) * f)
  rw [pderiv_mul_free v _ f (pderiv_pair_free w e v hw he)]
end Formalism.MainNotions.G.SymmetricFormBlocks
