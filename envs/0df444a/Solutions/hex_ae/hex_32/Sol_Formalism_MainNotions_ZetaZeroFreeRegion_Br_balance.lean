-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.Br.balance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:29:29.439684+00:00
-- url     : https://prove2.me/submissions/ddd1c7f0-ded5-48a5-9f34-21be66d81e3d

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
import Theorems.hex_23.hex_60.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_inPhi_symm_iff
import Theorems.hex_0e.hex_69.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_ASK_eq
import Theorems.hex_9e.hex_13.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_MAIN_eq
import Theorems.hex_67.hex_11.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_De_eq
import Theorems.hex_1b.hex_f6.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_exists_cut
import Theorems.hex_93.hex_99.Thm_Deduction_ch_balance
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
namespace Formalism.MainNotions.ZetaZeroFreeRegion.Br
theorem _root_.solution (a : ℝ) (ha : 0 < a) (w : D.R.GG → ℝ) (hw : ∀ ρ ∈ D.R.Psi, 0 < w ρ) (t : HH D) :
    ((ASKjt D a w (D.R.tau1 t) : ℝ) : ℂ) - MAINjt D a w = Dejt D a w (D.R.tau1 t) := by
  obtain ⟨N, hN⟩ := exists_cut (fun ρ : D.R.GG => a / w ρ)
  rw [ASK_eq D a w hw N (fun ρ _ => hN ρ) t, ← MAIN_eq, ← De_eq]
  exact Deduction.ch_balance (AD D) _ (UpperTheory.Comparison₂.hostFactsS _ D.host.toHostAx)
    (ell D) a (tH D t) (wM D w) ha (fun ρ hρ => hw _ ((inPhi_symm_iff D ρ).2 hρ)) N
    (fun ρ _ => hN _)
end Formalism.MainNotions.ZetaZeroFreeRegion.Br
