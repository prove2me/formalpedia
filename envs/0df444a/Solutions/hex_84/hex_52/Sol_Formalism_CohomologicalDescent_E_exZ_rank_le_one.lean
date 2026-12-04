-- Prove2me | solution 1 for Formalism.CohomologicalDescent.E.exZ_rank_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:02:01.683004+00:00
-- url     : https://prove2.me/submissions/831063bc-56d0-4e94-9014-8166afed8dff

import Definitions.hex_77.hex_87.Def_Formalism_PieriBlockIdeals_StatementE
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ca.hex_06.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ProdInitialMinorsMemDetSpan
import Definitions.hex_14.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RecursionInclusionExceptional
import Theorems.hex_eb.hex_f5.Thm_Formalism_CohomologicalDescent_LA_lattice_z_rank_le_two
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open TensorProduct MvPolynomial
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.E
open Formalism.UG Formalism.RankGapBounds.FormsTensorLocalization Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.LD Formalism.CohomologicalDescent.UnitNormBounds Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
namespace Formalism.CohomologicalDescent.E
theorem _root_.solution {N : ℕ} (hN : N ≤ 1) (ν : Fin N → ℕ) (l : ℕ) (hl : l.Prime) :
    LA.exZ N N le_rfl ν l = 0 := by
  have hanti : Antitone ν := by
    intro i j _
    have hi := i.isLt
    have hj := j.isLt
    have : i = j := Fin.ext (by omega)
    rw [this]
  have h := LA.lattice_z_rank_le_two N N le_rfl (by omega) ν hanti l hl
  have he : Formalism.RankGapBounds.JumpSetsAlt.eExp (LA.lamU N N ν) l = 0 := by
    unfold Formalism.RankGapBounds.JumpSetsAlt.eExp
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Formalism.RankGapBounds.JumpSetsAlt.posPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have h3 : p.1.val < p.2.val := hp
    omega
  rw [he] at h
  exact Nat.le_zero.mp (Nat.sInf_le h)
end Formalism.CohomologicalDescent.E
