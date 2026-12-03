-- Prove2me | solution 1 for Formalism.L2.DIV.bc_isBasisAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:35:18.971186+00:00
-- url     : https://prove2.me/submissions/040e17d6-45d4-4ef7-b29e-39f9e364e62d

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_6d.hex_1d.Thm_Formalism_L2_DIV_localized_baseChange_eq_of_localized_eq
import Theorems.hex_d6.hex_c1.Thm_Formalism_L2_DIV_bc_colLat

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
open Formalism.BasicNotions
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
namespace Formalism.L2.DIV
theorem _root_.solution {n : ℕ} (w' : HeightOneSpectrum (𝓞 K')) {M : Submodule (𝓞 K) (Fin n → K)} {B : GL (Fin n) K}
    (h : IsBasisAt (bcBelow j w') M B) : IsBasisAt w' (bcLat j M) (Formalism.UG.bc j B) := by
  unfold IsBasisAt
  rw [← bc_colLat]
  exact localized_baseChange_eq_of_localized_eq j w' h
end Formalism.L2.DIV
