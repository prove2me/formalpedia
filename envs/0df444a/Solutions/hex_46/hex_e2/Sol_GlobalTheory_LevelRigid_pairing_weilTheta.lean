-- Prove2me | solution 1 for GlobalTheory.LevelRigid.pairing_weilTheta
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:05:38.047166+00:00
-- url     : https://prove2.me/submissions/f2297b29-3cc3-4095-9680-e73e71b18cf6

import Mathlib
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PairingIsoPullback
import Theorems.hex_1f.hex_c1.Thm_GlobalTheory_LevelRigid_pairing_isoPullback
import Theorems.hex_79.hex_fe.Thm_GlobalTheory_LevelRigid_pairing_weilMove

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelRigid
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
theorem solution (hW : Out.WeilSt) {S X : Scheme.{0}} [IsLocallyNoetherian S] (hX : Subsingleton X)
    (B : Out.PolAV S) (θ : B.A ≅ B.A) (hθ : IsMonHom θ.hom) (wθ : LB.Iso B.L (B.L.pull θ.hom.left))
    (hwθ : wθ.IsGen) {t : X ⟶ S} (n : ℕ) (x y : Over.mk t ⟶ B.A) (hx : x ^ n = 1) (hy : y ^ n = 1)
    (c : Γ(X, ⊤)ˣ) (h : Out.WeilIs B.A B.L n (x ≫ θ.hom) (y ≫ θ.hom) c) : Out.WeilIs B.A B.L n x y c := by
  exact pairing_weilMove hW hX B.isLB B (pairing_isoPullback B θ hθ) wθ hwθ (tS := t) (t₀ := t)
    (Category.comp_id t).symm n x y hx hy (x ≫ θ.hom) (y ≫ θ.hom) rfl rfl c h
