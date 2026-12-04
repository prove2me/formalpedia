-- Prove2me | solution 1 for GlobalTheory.CurveDegreesCompare.finrank_appTop_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:38.604601+00:00
-- url     : https://prove2.me/submissions/be38491a-3e45-4936-9bad-4b12f924e431

import Mathlib
import Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DegreeAdditiveFrobenius
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Theorems.hex_89.hex_bc.Thm_GlobalTheory_CurveDegreesCompare_isFractionRing_residueField
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (IsFiniteQC)
open GlobalTheory.VB GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CurveDegreesCompare
namespace GlobalTheory.CurveDegreesCompare
theorem _root_.solution {P T : Scheme.{0}} [IsIntegral P] [IsIntegral T] [IsAffine P]
    [IsAffine T] (g : P ⟶ T) (hg : g (genericPoint P) = genericPoint T) :
    g.appTop.hom.finrank (T.isoSpec.hom (genericPoint T)) = g.residueDegree (genericPoint P) := by
  rw [genericPoint_eq_of_isOpenImmersion, genericPoint_eq_bot_of_affine]
  letI := g.appTop.hom.toAlgebra
  letI := (g.residueFieldMap (genericPoint P)).hom.toAlgebra
  letI := (T.Γevaluation (g (genericPoint P))).hom.toAlgebra
  letI := (P.Γevaluation (genericPoint P)).hom.toAlgebra
  haveI := isFractionRing_residueField T hg
  haveI := isFractionRing_residueField P rfl
  letI : Algebra Γ(T, ⊤) (P.residueField (genericPoint P)) :=
    (g.appTop ≫ P.Γevaluation (genericPoint P)).hom.toAlgebra
  haveI : IsScalarTower Γ(T, ⊤) Γ(P, ⊤) (P.residueField (genericPoint P)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower Γ(T, ⊤) (T.residueField (g (genericPoint P)))
      (P.residueField (genericPoint P)) :=
    IsScalarTower.of_algebraMap_eq' congr($(Scheme.Γevaluation_naturality g _).hom).symm
  have h : (⊥ : PrimeSpectrum Γ(T, ⊤)).asIdeal.primeCompl ≤ nonZeroDivisors Γ(T, ⊤) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ Ideal.zero_mem _)
  refine Eq.trans ?_ (IsFractionRing.finrank_eq Γ(T, ⊤) _ Γ(P, ⊤) _).symm
  change Module.rankAtStalk (R := Γ(T, ⊤)) Γ(P, ⊤) ⊥ = _
  rw [Module.rankAtStalk, IsLocalization.finrank_eq _ _ h]
  exact IsLocalizedModule.finrank_eq _ (LocalizedModule.mkLinearMap _ _) h
end GlobalTheory.CurveDegreesCompare
