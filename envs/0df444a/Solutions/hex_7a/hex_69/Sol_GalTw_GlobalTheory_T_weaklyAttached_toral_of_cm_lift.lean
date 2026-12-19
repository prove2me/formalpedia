-- Prove2me | solution 1 for GalTw.GlobalTheory.T.weaklyAttached_toral_of_cm_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T18:46:31.572594+00:00
-- url     : https://prove2.me/submissions/d28f4114-fed0-4845-b3aa-ddd8b4e7241e

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_3b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeaklyAttachedGaloisRepresentationBaseChangeRestStatement
import Definitions.hex_50.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSolvableCmExtensionAbelianCompletionStatement
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSolvableCmExtensionSplitPlaceStatement
import Definitions.hex_32.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIsPlaceOverFiniteExtensionOfIsPlaceOverStatement
import Definitions.hex_0b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOpenGaloisSubgroupTraceNeZeroStatement
import Definitions.hex_42.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemWeilGroupAtPlaceOfFixesExtensionStatement
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsWeilGroupRestrictExtensionStatement
import Definitions.hex_2b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalArtinCompNormCompatStatement
import Definitions.hex_e9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspRepCharacterSupportLiftTransTowerStatement
import Definitions.hex_08.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_ToralDeRham_ExistsCuspidalCharLiftOfSolvableCmExtension
import Definitions.hex_39.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOpenSubgroupWeilElementCharacterKernelStatement
import Definitions.hex_4c.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_Chl
import Definitions.hex_90.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalGaloisCompatibility_ToralDeRham_WeaklyAttachedToralOfCmLift
import Theorems.hex_89.hex_a8.Thm_GalTw_GlobalTheory_RoadU_TorLiftC_exists_cm_lift_fix_charKer
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_66.Thm_Formalism_L2_G_Cmp_ValRat_all
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b3.hex_7a.Thm_GlobalTheory_GalCut_InScope_all
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RoadU
open GalTw
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace GalTw
namespace GlobalTheory.T
theorem _root_.solution : UpperTheory.Gal.ToralGalois.Inq → ∀ (Ω : Type) [Field Ω] (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (n : ℕ), 1 ≤ n → ∀ (π : CuspSub E n) (χ : HChar (maximalRealSubfield E)), InScope .all l π χ → ∀ r : G E Ω →* GL (Fin n) (Qbar l), Weak π ι r → ∀ (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (h : IsPlaceOver A w) (ξ : Fin n → ((w.adicCompletion E)ˣ →* ℂˣ)), (∀ j, IsSmoothChar (ξ j)) → ∀ a : Weil h →* (w.adicCompletion E)ˣ, IsLocalArtin h a → ∀ g : Weil h, deg g ≠ 0 → ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsCMField M) (_ : Algebra M Ω) (_ : IsAlgClosure M Ω) (_ : Algebra E M) (_ : IsScalarTower E M Ω) (P : CuspSub M n) (χ' : HChar (maximalRealSubfield M)), InScope .all l P χ' ∧ CharLift π P ∧ (∀ x : M, (g : G E Ω) (algebraMap M Ω x) = algebraMap M Ω x) ∧ ∀ t : Weil h, deg t = 0 → (∀ x : M, (t : G E Ω) (algebraMap M Ω x) = algebraMap M Ω x) → ∀ j, ξ j (a t) = 1 := by
  first | (exact @GlobalTheory.RoadU.TorLiftC.exists_cm_lift_fix_charKer) | (exact GlobalTheory.RoadU.TorLiftC.exists_cm_lift_fix_charKer) | (intros; apply GlobalTheory.RoadU.TorLiftC.exists_cm_lift_fix_charKer  <;> assumption)
end GlobalTheory.T
end GalTw
