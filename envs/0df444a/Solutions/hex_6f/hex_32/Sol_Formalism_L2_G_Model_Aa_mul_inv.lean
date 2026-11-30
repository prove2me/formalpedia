-- Prove2me | solution 1 for Formalism.L2.G.Model.Aa_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:10:59.740822+00:00
-- url     : https://prove2.me/submissions/8e55074f-9e25-4043-b7d4-d3ced51cb35a

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
namespace Formalism.L2.G.Model
theorem _root_.solution {K : Type} [Field K] {m : ℕ} (vec : Bool) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hg : IsUnit g.det) : Aa vec g * Aa vec g⁻¹ = 1 := by
  cases vec
  · rw [Aa, Aa, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_nonsing_inv g hg, Matrix.mul_nonsing_inv g hg, Matrix.transpose_one]
  · rw [Aa, Aa, if_pos rfl, if_pos rfl]
    exact Matrix.mul_nonsing_inv g hg
end Formalism.L2.G.Model
