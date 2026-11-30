-- Prove2me | solution 1 for GlobalTheory.CechDR.IsPull1.eq_pullHH1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T00:23:27.188036+00:00
-- url     : https://prove2.me/submissions/cc720620-113f-469c-9813-d120da707a43

import Mathlib
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_95.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingH1InvertingMorphisms
import Definitions.hex_c4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictPull1InjectiveOfSepGlue
import Definitions.hex_e5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Pull1RestrictSurjectiveOfComma
import Definitions.hex_7e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatFamilyExtend
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleOneFormsCoboundaryOfRestrict
import Definitions.hex_a1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictGlob1Bijective
import Definitions.hex_ae.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullHyp1RestrictInjective
import Definitions.hex_18.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullHyp1RestrictSurjective
import Definitions.hex_be.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepOfFactoringCover
import Definitions.hex_ce.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueCommaOfBasis
import Definitions.hex_c8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCocycleCoboundaryCommaLocalBasis
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocOAff
import Definitions.hex_76.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPowSmulEqZeroOfResBasicOpen
import Definitions.hex_9b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationOfData
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoFormExistsPowSmulEqZeroOfIsLocalization
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverAffine
import Definitions.hex_8d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPairBelowTwo
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Theorems.hex_47.hex_f2.Thm_GlobalTheory_CechDR_existsUnique_isPull1
import Theorems.hex_7f.hex_6f.Thm_GlobalTheory_CechDR_isPull1_pullHH1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.CechDR
open CatCoh
variable {R R' : Type} [CommRing R] [CommRing R'] {X X' : Scheme.{0}}
variable {s : X ⟶ Sp R} {s' : X' ⟶ Sp R'} {σ : R →+* R'} {φ : X' ⟶ X} (h : φ ≫ s = s' ≫ spMap σ)
namespace GlobalTheory.CechDR
namespace IsPull1
theorem _root_.solution {c : HH1 s} {c' : HH1 s'} (e : IsPull1 h c c') : c' = pullHH1 h c :=
  (existsUnique_isPull1 h c).unique e (isPull1_pullHH1 h c)
end IsPull1
end GlobalTheory.CechDR
