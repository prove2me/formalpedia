-- Prove2me | solution 1 for GlobalTheory.Ord2.TorsBound.lift_coc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T15:48:46.512426+00:00
-- url     : https://prove2.me/submissions/31424341-4782-4f4d-b2e3-5ec4673015c2

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_c4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductDualTwistIsTwoCocycleUnramified
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_f4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemIntegersOfNormLeOne
import Definitions.hex_8b.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLevFacts
import Definitions.hex_c9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardPrimePowTorsionSelmerClassesModPrimePowBound
import Theorems.hex_06.hex_c3.Thm_GlobalTheory_Ord2_TorsBound_cv_of_smul
import Theorems.hex_f8.hex_90.Thm_GlobalTheory_Ord2_TorsBound_cobd_mul
import Theorems.hex_8f.hex_14.Thm_GlobalTheory_Ord2_TorsBound_smul_lift
import Theorems.hex_5a.hex_a4.Thm_Formalism_HermitianLattices_GL2PrimeSums_TailSumsHookFormulaTorsion_abel
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_GLq_LabelModel_lift
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_6d.hex_1c.Thm_GlobalTheory_SelObstruction_IsConn_lift
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
variable (c : Coef l) (V : R2 Ω l) (m k : ℕ) (z : G ℚ Ω → Fin 2 → Qbar l) (x : Fin 2 → Qbar l)
namespace GlobalTheory.Ord2.TorsBound
theorem _root_.solution (hz : ∀ s t, Cv (m + k) (z (s * t)) (z s + mat V s *ᵥ z t)) (s t : G ℚ Ω) :
    Cv m (lift V m k z x (s * t)) (lift V m k z x s + mat V s *ᵥ lift V m k z x t) := by
  refine cv_of_smul (k := k) (w := z (s * t)) (w' := z s + mat V s *ᵥ z t) ?_ (by rw [add_comm]; exact hz s t)
  rw [smul_sub, smul_add, ← Matrix.mulVec_smul, smul_lift, smul_lift, smul_lift, cobd_mul, Matrix.mulVec_sub]
  abel
end GlobalTheory.Ord2.TorsBound
