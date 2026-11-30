-- Prove2me | solution 1 for Formalism.L2.DIV.bc_map_osmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:47:21.38379+00:00
-- url     : https://prove2.me/submissions/76c4f901-c8bb-4d01-b560-4d74f12d546b

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh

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
theorem _root_.solution {σ : Type} (r : 𝓞 K) (F : MvPolynomial σ K) :
    MvPolynomial.map j (r • F) = bcO j r • MvPolynomial.map j F := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply (𝓞 K) K (MvPolynomial σ K),
    IsScalarTower.algebraMap_apply (𝓞 K') K' (MvPolynomial σ K'), MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
    map_C]
  rfl
end Formalism.L2.DIV
