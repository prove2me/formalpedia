-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.Br.primePowerSum_eq_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:07:49.687644+00:00
-- url     : https://prove2.me/submissions/2d524295-1e30-479a-b137-d489e341e23e

import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_CostPropositionBasicBound
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_e6.hex_8d.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_tE_pow
import Theorems.hex_47.hex_1d.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_frob_unram
import Theorems.hex_7d.hex_5f.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_inPhi_iff
import Theorems.hex_41.hex_e2.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_wM_partner
import Theorems.hex_49.hex_12.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_rho_mem
import Theorems.hex_a3.hex_17.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_inertK_unram
import Theorems.hex_b1.hex_dc.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_term_zero
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_6c.hex_7d.Thm_Formalism_LFunctionChainParameters_characterSumData_PB_inPhi_iff
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Formalism.LFunctionChainParameters Finset
open scoped Pointwise ComplexConjugate
open Classical
variable (D : D7)
variable (a : ℝ) (w : D.R.GG → ℝ) (hw : ∀ ρ ∈ D.R.Psi, 0 < w ρ) (N : ℕ)
  (hN : ∀ ρ ∈ D.R.Psi, a / w ρ ≤ N) (t : HH D)
include hw hN
namespace Formalism.MainNotions.ZetaZeroFreeRegion.Br
theorem _root_.solution {p : ℕ} (hp : InertK D p) :
    askP D a w (D.R.tau1 t) p = characterSumData.askP (AD D) N a (tH D t) (wM D w) p := by
  have hU := inertK_unram D hp
  have hfr := frob_unram D hU
  unfold askP characterSumData.askP
  rw [tsum_eq_sum (s := Icc 1 N), Finset.sum_filter]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi1 := (Finset.mem_Icc.1 hi).1
    have e1 : i • (AD D).frob p = tE D (frob D p ^ i) := by rw [tE_pow, hfr]
    rw [e1, wM_partner]
    by_cases hm : frob D p ^ i ∈ D.R.Psi
    · rw [if_neg (by tauto), if_neg (by rw [inPhi_iff]; tauto)]
    · rw [if_pos ⟨hi1, hm⟩, if_pos (by rw [inPhi_iff]; exact hm)]
  · intro i hi
    by_cases hc : 1 ≤ i ∧ frob D p ^ i ∉ D.R.Psi
    · rw [if_pos hc]
      have hiN : N < i := by
        by_contra hcon
        exact hi (Finset.mem_Icc.2 ⟨hc.1, by omega⟩)
      have hpi : N < p ^ i := hiN.trans (Nat.lt_pow_self hp.1.one_lt)
      have := term_zero (a := a) (hw _ (rho_mem D t hc.2)) (hN _ (rho_mem D t hc.2)) hpi
      rwa [Nat.cast_pow] at this
    · rw [if_neg hc]
end Formalism.MainNotions.ZetaZeroFreeRegion.Br
