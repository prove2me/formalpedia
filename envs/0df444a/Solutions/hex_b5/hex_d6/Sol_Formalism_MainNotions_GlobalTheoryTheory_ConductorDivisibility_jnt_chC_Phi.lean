-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility.jnt_chC_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:21:37.540435+00:00
-- url     : https://prove2.me/submissions/92c57dab-92f1-4b46-94f4-3499747e3e39

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_cd.hex_da.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_kronSym_odd
import Theorems.hex_f1.hex_80.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_cop_odd
import Theorems.hex_d2.hex_b4.Thm_Formalism_HC_HostRaw_d_dvd_condN
import Theorems.hex_e6.hex_50.Thm_Formalism_HC_HostRaw_d_mod_four
import Theorems.hex_4b.hex_5d.Thm_Formalism_HC_HostRaw_val_unitOfCoprime
import Theorems.hex_83.hex_7b.Thm_Formalism_HC_jacobi_congr
import Theorems.hex_b9.hex_7e.Thm_Formalism_HC_jacobi_neg_recip
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
open Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
namespace Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
theorem _root_.solution (D : D7) {a : ℕ} (ha : a.Coprime (MM D)) :
    ((ZetaZeroFreeRegion.chC D (Phi D a) : ℂˣ) : ℂ) = chDir D.host.d a := by
  have hd : (((D.host.art (ZMod.unitOfCoprime a ha)).1.2 : ℤˣ) : ℤ) = jacobiSym (-(D.host.d : ℤ)) a := by
    rw [D.host.der.art_ch, Formalism.HC.jacobi_neg_recip D.host.d_mod_four (cop_odd ha)]
    exact Formalism.HC.jacobi_congr ((D.host.val_unitOfCoprime ha).of_dvd D.host.d_dvd_condN)
  unfold chDir kron
  rw [jnt_kronSym_odd _ _ (cop_odd ha), ← hd, Phi_of_coprime D ha]
  rfl
end Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
