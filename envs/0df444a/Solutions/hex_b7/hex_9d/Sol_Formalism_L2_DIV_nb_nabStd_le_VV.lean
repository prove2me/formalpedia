-- Prove2me | solution 1 for Formalism.L2.DIV.nb_nabStd_le_VV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:01:12.357429+00:00
-- url     : https://prove2.me/submissions/20162d26-dff1-4b40-b0ad-0dc979a46743

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_b4.hex_9c.Thm_Formalism_L2_DIV_nb_mem_nabW
import Theorems.hex_8e.hex_fb.Thm_Formalism_L2_DIV_nb_nabW_le_VV
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
namespace Formalism.L2.DIV
theorem _root_.solution (lam : ι → DomWeight n) (x : Pol K ι n) (hx : x ∈ nabStd K lam) : x ∈ VV K lam := by
  obtain ⟨w⟩ := Formalism.L2.Col.nonempty_places K
  exact nb_nabW_le_VV w lam x ((nb_mem_nabW w lam x).2 (lc_le_locP w _ hx))
end Formalism.L2.DIV
