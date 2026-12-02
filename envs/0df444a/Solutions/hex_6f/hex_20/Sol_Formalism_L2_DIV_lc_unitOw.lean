-- Prove2me | solution 1 for Formalism.L2.DIV.lc_unitOw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:19:04.588399+00:00
-- url     : https://prove2.me/submissions/3195f1be-e4b7-4328-bdca-d58a24692e4d

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Theorems.hex_ec.hex_5c.Thm_Formalism_L2_DIV_lc_entries_same
import Theorems.hex_7f.hex_31.Thm_Formalism_L2_DIV_lc_liftOw
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {M : Submodule (𝓞 K) (Fin n → K)} {B B' : GL (Fin n) K}
    (hB : IsBasisAt w M B) (hB' : IsBasisAt w M B') :
    ∃ u : GL (Fin n) (Ow w), (u : Matrix (Fin n) (Fin n) (Ow w)).map (algebraMap (Ow w) K) =
      ((B'⁻¹ * B : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  refine lc_liftOw w _ (lc_entries_same w hB hB') ?_
  have e : (B'⁻¹ * B)⁻¹ = B⁻¹ * B' := by rw [mul_inv_rev, inv_inv]
  rw [e]
  exact lc_entries_same w hB' hB
end Formalism.L2.DIV
