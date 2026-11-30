-- Prove2me | solution 1 for GlobalTheory.Mass.unitaryMass_comap_swapPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:53.921406+00:00
-- url     : https://prove2.me/submissions/2e5a54b3-76bf-4e9b-a327-476a4529e3ac

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_2a.hex_42.Thm_GlobalTheory_Mass_classMass_comap
import Theorems.hex_84.hex_99.Thm_GlobalTheory_Mass_map_swapPts_rat
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
omit [NumberField E]
namespace GlobalTheory.Mass
theorem _root_.solution (L : Subgroup (UPts σ J (Af F))) :
    unitaryMass σ J (L.comap (swapPts (Af F) σ J : HA (Af F) σ J →* UPts σ J (Af F))) =
      classMass ((ratPts σ J (Af F)).subgroupOf (UPts σ J (Af F))) L := by
  rw [unitaryMass, classMass_comap _ _ _ (swapPts (Af F) σ J).surjective (swapPts (Af F) σ J).injective.injOn,
    map_swapPts_rat]
end GlobalTheory.Mass
