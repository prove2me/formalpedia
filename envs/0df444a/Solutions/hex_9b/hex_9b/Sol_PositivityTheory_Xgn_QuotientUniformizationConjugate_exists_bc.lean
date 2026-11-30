-- Prove2me | solution 1 for PositivityTheory.Xgn.QuotientUniformizationConjugate.exists_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:14:02.390243+00:00
-- url     : https://prove2.me/submissions/80481804-baeb-4dad-8722-515f8b799136

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_6a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartBaseChangeStatement
import Definitions.hex_c8.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackUniqueStatement
import Definitions.hex_17.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugateStatement
import Definitions.hex_f2.hex_2e.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IsPrincipalIffOfBaseChange
import Definitions.hex_59.hex_98.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HeightBoundComplexConjugate
import Theorems.hex_dc.hex_6d.Thm_PositivityTheory_Xgn_QuotientUniformizationConjugate_sq_alg
import Theorems.hex_8f.hex_aa.Thm_PositivityTheory_Xgn_QuotientUniformizationConjugate_sq_fst
import Theorems.hex_81.hex_22.Thm_PositivityTheory_Xgn_QuotientUniformizationConjugate_one_comp
import Theorems.hex_27.hex_52.Thm_GlobalTheory_FieldModel_sq_fst
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.QuotientUniformizationConjugate
namespace PositivityTheory.Xgn.QuotientUniformizationConjugate
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] {R R' : Type} [CommRing R] [CommRing R'] (e : R →+* R')
    (z : Sp R ⟶ S) (z' : Sp R' ⟶ S) (hz : z' = spMap e ≫ z) (v : epsAt z ⟶ G) :
    ∃ v' : epsAt z' ⟶ G, lf v' = spMap (dualMap e) ≫ lf v ∧ (IsTanAt G z v → IsTanAt G z' v') := by
  subst hz
  have hw : lf v ≫ G.hom = spMap (algebraMap R (DualNumber R)) ≫ z := Over.w v
  refine ⟨Over.homMk (spMap (dualMap e) ≫ lf v) ?_, rfl, fun ht => ?_⟩
  · show (spMap (dualMap e) ≫ lf v) ≫ G.hom = spMap (algebraMap R' (DualNumber R')) ≫ spMap e ≫ z
    rw [Category.assoc, hw, ← Category.assoc, sq_alg, Category.assoc]
  · have ht' : spMap (TrivSqZeroExt.fstHom R R R).toRingHom ≫ lf v = (1 : Over.mk z ⟶ G).left := ht
    show spMap (TrivSqZeroExt.fstHom R' R' R').toRingHom ≫ spMap (dualMap e) ≫ lf v =
      (1 : Over.mk (spMap e ≫ z) ⟶ G).left
    rw [← Category.assoc, sq_fst, Category.assoc, ht']
    exact one_comp G z (spMap e)
end PositivityTheory.Xgn.QuotientUniformizationConjugate
