-- Prove2me | solution 1 for GlobalTheory.FrameFactorUnit.one_mem_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T21:40:10.382199+00:00
-- url     : https://prove2.me/submissions/a8f1c8a2-647a-4996-bdce-d814f4ea5dd8

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_4c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameFactorsLocalUnitsAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.FrameFactorUnit
open Formalism.MainNotions.S.LocNG IsDedekindDomain
open scoped nonZeroDivisors
variable {D : D7}
theorem solution (k : ℕ) : (1 : D.host.E) ∈ (ddS D)⁻¹ ^ k := by
  have hne : ddS D ≠ 0 := by
    unfold ddS
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    first
    | (rw [Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]; exact differentIdeal_ne_bot)
    | (rw [Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.algebraMap_injective _ _)]; exact differentIdeal_ne_bot)
    | (intro h; exact differentIdeal_ne_bot (Ideal.map_eq_bot_iff_of_injective (NoZeroSMulDivisors.algebraMap_injective _ _) |>.1 h))
  have h1 : (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ≤ (ddS D)⁻¹ := by
    rw [← inv_one]
    exact FractionalIdeal.inv_anti_mono hne one_ne_zero FractionalIdeal.coeIdeal_le_one
  exact (one_le_pow_of_one_le' h1 k) (FractionalIdeal.one_mem_one _)
