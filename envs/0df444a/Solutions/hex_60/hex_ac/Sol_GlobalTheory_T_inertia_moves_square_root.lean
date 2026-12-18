-- Prove2me | solution 1 for GlobalTheory.T.inertia_moves_square_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T12:19:50.078431+00:00
-- url     : https://prove2.me/submissions/da55403f-4a3b-43c8-9cec-bbf579348c0c

import Mathlib
import Definitions.hex_76.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_SqrtNegMovedByInertia
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
import Definitions.hex_bd.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_FinrankAdjoinSqrtNegOne
import Definitions.hex_d5.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealTransport_RealTransport
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_17.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_InertiaMovesSquareRoot
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c5.hex_4a.Thm_GlobalTheory_SqrtNegRam_sqrt_neg_moved_by_inertia
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published UpperTheory.V.Af.Bc GlobalTheory.RealGal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (p : ℕ), p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ discr F → ∀ (δ : Ω), δ ^ 2 = -(p : Ω) → ∀ (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω), ((p : ℕ) : 𝓞 F) ∈ v.asIdeal → IsPlaceOver A v → ∃ s ∈ Ine (F := F) A, s δ ≠ δ := by
  first | exact @GlobalTheory.SqrtNegRam.sqrt_neg_moved_by_inertia | exact GlobalTheory.SqrtNegRam.sqrt_neg_moved_by_inertia | (intros; apply GlobalTheory.SqrtNegRam.sqrt_neg_moved_by_inertia <;> assumption)
end _root_.GlobalTheory.T
