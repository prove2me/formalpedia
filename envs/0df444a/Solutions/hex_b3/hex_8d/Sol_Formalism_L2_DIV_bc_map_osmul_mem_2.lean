-- Prove2me | solution 2 for Formalism.L2.DIV.bc_map_osmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:41:35.529244+00:00
-- url     : https://prove2.me/submissions/b4326300-c1e2-42ee-8bae-5a344a0db51c

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_8c.hex_79.Thm_Formalism_L2_DIV_bc_map_osmul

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
theorem _root_.solution {σ : Type} (N : Submodule (𝓞 K') (MvPolynomial σ K')) (r : 𝓞 K) {F : MvPolynomial σ K}
    (h : MvPolynomial.map j F ∈ N) : MvPolynomial.map j (r • F) ∈ N := by
  rw [bc_map_osmul]
  exact N.smul_mem _ h
end Formalism.L2.DIV
