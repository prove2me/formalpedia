-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KModExistsStep.kModExists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:47:11.268501+00:00
-- url     : https://prove2.me/submissions/d39ab5a4-5511-4b4a-90af-eba4ef48d043

import Mathlib
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_1d.hex_5c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CompactFiniteAdelesAwayPBoundedDenominators
import Definitions.hex_75.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKFiniteModuleIrreducibleUnitary
import Theorems.hex_9a.hex_76.Thm_CompanionTheory_D_DSIC_hHWofType
import Theorems.hex_b2.hex_80.Thm_CompanionTheory_D_DSIC_hKFinStab
import Theorems.hex_61.hex_75.Thm_CompanionTheory_D_DSIC_hSmMod
import Theorems.hex_7b.hex_69.Thm_CompanionTheory_D_DSIC_hStabLink
import Theorems.hex_ea.hex_73.Thm_CompanionTheory_D_DSIC_hTypeOfHW
import Theorems.hex_f1.hex_24.Thm_CompanionTheory_D_gk_admitted_kFin_mem_smoothVecs
import Theorems.hex_96.hex_2e.Thm_GlobalTheory_CompanionTheory_KModExists_kModExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HolDS
open Formalism.REAL (GlRel IsUnitary IsWeight KHighest root Jm inG)
open Formalism.QuantumDeterminants (lowK IsHCParam)
open Formalism.MainNotions.S (IsURepOn IsIrredOn UJset IsKFin IsKTypeOf IsKStableOn IsDS lowKSub vNormSq)
open CompanionTheory.D.DSIC (KRel KUnit KStab IsSmMod)
open CompanionTheory.D.LK (IsKMod IsMin)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KModExistsStep
namespace GlobalTheory.CompanionTheory.KModExistsStep
theorem _root_.solution : CompanionTheory.D.LK.KModExists :=
  GlobalTheory.CompanionTheory.KModExists.kModExists CompanionTheory.D.DSIC.hSmMod CompanionTheory.D.gk.admitted.kFin_mem_smoothVecs CompanionTheory.D.DSIC.hKFinStab
    CompanionTheory.D.DSIC.hStabLink CompanionTheory.D.DSIC.hHWofType CompanionTheory.D.DSIC.hTypeOfHW
end GlobalTheory.CompanionTheory.KModExistsStep
