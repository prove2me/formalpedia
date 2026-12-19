-- Prove2me | solution 1 for GlobalTheory.Ord2.TorsBound.smul_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T14:44:46.910688+00:00
-- url     : https://prove2.me/submissions/b2644a58-08a9-4367-aa69-5ac0f1f1690c

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_c4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductDualTwistIsTwoCocycleUnramified
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_f4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOne
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_c9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardPrimePowTorsionSelmerClassesModPrimePowBound
import Theorems.hex_83.hex_1f.Thm_P2M_GlobalTheory_Ord2_TorsBound_natCast_ne_zero__6940c8cb7108
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_GLq_LabelModel_lift
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_6d.hex_1c.Thm_GlobalTheory_SelObstruction_IsConn_lift
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_a5.hex_90.Thm_P2M_Formalism_DivisionValues_PlaceSumConjugation_natCast_ne_zero__72e1bc708076


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.TorsBound
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2.TorsBound
theorem _root_.solution (V : R2 Ω l) (m k : ℕ) (z : G ℚ Ω → Fin 2 → Qbar l) (x : Fin 2 → Qbar l) (s : G ℚ Ω) :
    ((l : ℕ) : Qbar l) ^ k • lift V m k z x s = z s - cobd V s ((((l : ℕ) : Qbar l) ^ m)⁻¹ • x) :=
  smul_inv_smul₀ (pow_ne_zero _ natCast_ne_zero') _
end GlobalTheory.Ord2.TorsBound
