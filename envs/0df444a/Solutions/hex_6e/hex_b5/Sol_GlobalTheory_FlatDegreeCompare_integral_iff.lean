-- Prove2me | solution 1 for GlobalTheory.FlatDegreeCompare.integral_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:51:34.614713+00:00
-- url     : https://prove2.me/submissions/58dc6195-a1cc-4658-a7bf-798a83a9fe70

import Mathlib
import Definitions.hex_67.hex_b6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EigenvectorLieDegree
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicDegreeTameRamification
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_a0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasis
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_4c.hex_d2.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_HomExtendsOverDVRHolds
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSpaceBasisExistsStatement
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBasisChangeDeterminantStatement
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_lieComb_baseChange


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM Matrix
open GlobalTheory GlobalTheory.FlatDegreeCompare
variable {R K : Type} [CommRing R] [CommRing K]
variable {f : R →+* K} {G : Over (Sp R)} [GrpObj G] {A : Over (Sp K)} [GrpObj A] {φ : A.left ⟶ G.left}
namespace GlobalTheory.FlatDegreeCompare
theorem _root_.solution [IsCommMonObj G] (hφ : IsGrpPullback A G (spMap f) φ) {n : ℕ} {e : Fin n → (epsR R ⟶ G)}
    (he : IsLieBasis e) {e' : Fin n → (epsR K ⟶ A)} (h : ∀ j, IsVecOver f φ (e j) (e' j)) (w : epsR K ⟶ A) :
    Integral f φ w ↔ ∃ a : Fin n → R, IsLieComb (fun j => f (a j)) e' w := by
  obtain ⟨h₁, h₂, -⟩ := LieComb.lieComb_algebra R G n e he.1
  constructor
  · rintro ⟨u, hu, hw⟩
    obtain ⟨a, ha, -⟩ := he.2 u hu
    exact ⟨a, (lieComb_baseChange R K f G A φ hφ n e u a e' w h ha).1 hw⟩
  · rintro ⟨a, ha⟩
    obtain ⟨u, hu⟩ := (h₁ a).exists
    exact ⟨u, h₂ _ _ hu, (lieComb_baseChange R K f G A φ hφ n e u a e' w h hu).2 ha⟩
end GlobalTheory.FlatDegreeCompare
