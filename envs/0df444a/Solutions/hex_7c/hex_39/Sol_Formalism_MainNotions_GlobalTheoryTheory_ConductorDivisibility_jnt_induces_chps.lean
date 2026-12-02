-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility.jnt_induces_chps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:15:36.098485+00:00
-- url     : https://prove2.me/submissions/f6d2d27f-31a9-432d-adef-8a3b88d53637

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
import Theorems.hex_7a.hex_1b.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_reads_apply
import Theorems.hex_5e.hex_80.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_induces_of
import Theorems.hex_fd.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_psC_Phi
import Theorems.hex_b5.hex_d6.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_chC_Phi
import Theorems.hex_59.hex_46.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_eight_ne
import Theorems.hex_92.hex_e2.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_exists_ps
import Theorems.hex_b5.hex_22.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_exists_ch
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
theorem _root_.solution (D : D7) (χ : Σ N : ℕ+, DirichletCharacter ℂ N)
    (h : ZetaZeroFreeRegion.Reads D (ZetaZeroFreeRegion.chC D * ZetaZeroFreeRegion.psC D) χ) :
    Induces χ.2 (fun a => chDir D.host.d a * psDir D.host.q a) (8 * D.host.q * D.host.d) := by
  have := jnt_eight_ne D
  obtain ⟨χ₁, h1⟩ := jnt_exists_ch D
  obtain ⟨χ₂, h2⟩ := jnt_exists_ps D
  exact jnt_induces_of χ.2 h.1 (χ₁ * χ₂) _
    (fun a ha => by rw [MulChar.mul_apply, h1 a ha, h2 a ha]) (MM D) (MM_ne_zero D)
    (fun a ha => by
      rw [jnt_reads_apply D _ χ h a ha, MonoidHom.mul_apply, Units.val_mul,
        jnt_chC_Phi D ha, jnt_psC_Phi D ha])
end Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
