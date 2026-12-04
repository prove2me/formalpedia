-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.GInf.exists_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:12:19.417903+00:00
-- url     : https://prove2.me/submissions/cc979b0a-d2da-47d2-ae65-eb41a5b7c9fe

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_8d.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSquareOfFamilyStatement
import Definitions.hex_fb.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramLinearCombinationStatement
import Definitions.hex_68.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeGramInvariantPullbackStatement
import Definitions.hex_9d.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualBasisHermitianSumStatement
import Definitions.hex_cd.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSqBaseChangeStatement
import Definitions.hex_b1.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPeriodProduct
import Theorems.hex_39.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Fl_GInf_fst_comp_dualMap
import Theorems.hex_59.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_Fl_GInf_one_left
import Theorems.hex_9f.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUnique_one_left
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ed.hex_1b.Thm_PositivityTheory_Xgf_HermitianFormSum_one_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.GInf
variable {S : Scheme.{0}} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Fl.GInf
theorem _root_.solution {G : Over (Sp R)} [GrpObj G] (σ : R →+* R') (w : epsR R ⟶ G) :
    ∃ U : epsAt (spMap σ) ⟶ G, U.left = spMap (dualMap σ) ≫ w.left ∧ (IsTangent w → IsTanAt G (spMap σ) U) := by
  have h1 : w.left ≫ G.hom = spMap (algebraMap R (DualNumber R)) := Over.w w
  refine ⟨Over.homMk (spMap (dualMap σ) ≫ w.left) (by
    show (spMap (dualMap σ) ≫ w.left) ≫ G.hom = spMap (algebraMap R' (DualNumber R')) ≫ spMap σ
    rw [Category.assoc, h1, spMap_comp_spMap, spMap_comp_spMap, dualMap_comp_alg]), rfl, fun ht => ?_⟩
  unfold IsTanAt
  rw [one_left]
  unfold IsTangent at ht
  show spMap (TrivSqZeroExt.fstHom R' R' R').toRingHom ≫ spMap (dualMap σ) ≫ w.left = _
  rw [← Category.assoc, spMap_comp_spMap, fst_comp_dualMap, ← spMap_comp_spMap, Category.assoc, ht]
  rfl
end GlobalTheory.CompanionTheory.Ar.Fl.GInf
