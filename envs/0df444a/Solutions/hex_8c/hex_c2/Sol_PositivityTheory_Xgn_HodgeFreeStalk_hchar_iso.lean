-- Prove2me | solution 1 for PositivityTheory.Xgn.HodgeFreeStalk.hchar_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:28.790302+00:00
-- url     : https://prove2.me/submissions/39dd1c1b-4c35-4d56-b426-b0aa5e213a23

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f3.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacteristicPolynomialFreeGeneratorsStatement
import Definitions.hex_3e.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RepresentationBasisLinearIndependentStatement
import Definitions.hex_e7.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightCharFreeGeometricStatement
import Definitions.hex_f9.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermBaseChangeStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_c1.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeFreeEveryStalk
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_5e.hex_57.Thm_GlobalTheory_T_formal_isomorphism_transport
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HodgeFreeStalk
variable {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)] {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.Xgn.HodgeFreeStalk
theorem _root_.solution [Nontrivial R] {B B₂ : Germ.FB R d (𝓞 E)} {φ ψ : Germ.Pt R 1 d} {lam : Germ.PS R 2 d}
    (h : GlobalTheory.CompanionTheory.Ar.Conj.IsIso B B₂ φ ψ lam) {r : ℕ} (hB : HChar B r) : HChar B₂ r := by
  intro a
  obtain ⟨-, -, hb, -, hc, -⟩ := GlobalTheory.T.formal_isomorphism_transport R d (𝓞 E) B B₂ φ ψ lam h
  have e : (LinearEquiv.ofBijective (transH φ ψ lam) hb).conj (rhoH B₂ a) = rhoH B a := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨v, rfl⟩ := (LinearEquiv.ofBijective (transH φ ψ lam) hb).surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact (LinearMap.congr_fun (hc a) v).symm
  rw [← hB a, ← e, LinearEquiv.charpoly_conj]
end PositivityTheory.Xgn.HodgeFreeStalk
