-- Prove2me | solution 1 for GlobalTheory.Cartier.isFreeGen_formOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:34:52.605481+00:00
-- url     : https://prove2.me/submissions/b4f61270-0e5a-4163-8a3a-8e1f46518ae9

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_df.hex_46.Thm_GlobalTheory_Segre_IsWideProduct_affine
import Theorems.hex_97.hex_31.Thm_GlobalTheory_TopForm_IsFreeGen_of_isBaseChange
import Theorems.hex_6d.hex_87.Thm_GlobalTheory_TopForm_isBaseChange_exteriorPower
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Cartier
variable {X : Scheme.{0}} [IsIntegral X]
open CartierDiv
variable {D E : CartierDiv X} {L M : LB X} {r : L.ι → X.functionFieldˣ} {r' : M.ι → X.functionFieldˣ}
open TopForm
variable {k : Type} [CommRing k] (p : X ⟶ Sp k) (d : ℕ)
variable {p d}
namespace GlobalTheory.Cartier
theorem _root_.solution {U : X.Opens} (h : genericPoint X ∈ U) {ω : FormsOn p d U}
    (hω : IsFrame ω) : IsFreeGen X.functionField (formOf U h ω) := by
  let _ := (algX p U).toAlgebra
  let _ := (constFn p).toAlgebra
  let _ := (fnOf U h).toAlgebra
  have _ : IsScalarTower k Γ(X, U) X.functionField :=
    IsScalarTower.of_algebraMap_eq' (fnOf_comp_algX p U h).symm
  have _ : Nonempty U := ⟨⟨_, h⟩⟩
  have _ : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen (U := U) (hU := hω.affine)
  have _ : Algebra.FormallyEtale Γ(X, U) X.functionField :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors Γ(X, U))
  have hb : IsBaseChange X.functionField (KaehlerDifferential.map k k Γ(X, U) X.functionField) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale ..
  exact IsFreeGen.of_isBaseChange (isBaseChange_exteriorPower hb d) hω.gen
end GlobalTheory.Cartier
