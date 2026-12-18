-- Prove2me | solution 1 for GlobalTheory.RealGal.TrInv.res_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T11:01:19.67248+00:00
-- url     : https://prove2.me/submissions/2b2c16e5-f6fe-4bfe-a6c5-6210091ce5db

import Mathlib
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
import Definitions.hex_bd.hex_0e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_FinrankAdjoinSqrtNegOne
import Definitions.hex_d5.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealTransport_RealTransport
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AdTransfer
import Definitions.hex_2b.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_AttachedRepConjugateInvariant
import Definitions.hex_a4.hex_67.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_AttachedGaloisRepUnique
import Definitions.hex_98.hex_95.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_RestrictGaloisConjugate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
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
noncomputable section
open GlobalTheory GlobalTheory.RealGal GlobalTheory.RealGal.TrInv
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (K : Type) [Field K] [Algebra F K] [Algebra K Ω]
  [IsScalarTower F K Ω] [Normal F K]
namespace GlobalTheory.RealGal.TrInv
theorem _root_.solution : Function.Injective (res F Ω K) := AlgEquiv.restrictScalars_injective F
end GlobalTheory.RealGal.TrInv
