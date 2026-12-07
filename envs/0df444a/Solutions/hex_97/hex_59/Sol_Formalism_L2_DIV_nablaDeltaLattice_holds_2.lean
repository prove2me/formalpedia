-- Prove2me | solution 2 for Formalism.L2.DIV.nablaDeltaLattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:02:06.590567+00:00
-- url     : https://prove2.me/submissions/f17d6ffe-54fb-4bd0-be66-7bd1418c7497

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_02.hex_af.Thm_Formalism_L2_DIV_nb_comm_nab
import Theorems.hex_07.hex_19.Thm_Formalism_L2_DIV_nb_comm_del
import Theorems.hex_7c.hex_d5.Thm_Formalism_L2_DIV_nb_lattice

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
theorem _root_.solution : NabDelLattice := by
  intro K _ _ ι _ n lam M hM
  exact ⟨nb_lattice (nb_comm_nab lam) M hM, nb_lattice (nb_comm_del lam) M hM⟩
end Formalism.L2.DIV
