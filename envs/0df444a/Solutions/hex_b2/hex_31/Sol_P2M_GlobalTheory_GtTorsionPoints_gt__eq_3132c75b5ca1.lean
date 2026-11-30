-- Prove2me | solution 1 for P2M_GlobalTheory_GtTorsionPoints_gt__eq_3132c75b5ca1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T04:50:55.380499+00:00
-- url     : https://prove2.me/submissions/5e2b4f0b-e5c2-46f6-a1ed-f921449dda9b

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_3a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntegralOfTorsion
import Theorems.hex_8d.hex_c9.Thm_GlobalTheory_GtTorsionPoints_cF_eq
import Theorems.hex_22.hex_9d.Thm_GlobalTheory_GtTorsionPoints_zeroF_eq
import Theorems.hex_ae.hex_15.Thm_GlobalTheory_GtTorsionPoints_padd_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GtTorsionPoints
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) {F : Type} [Field F] [Algebra (FractionRing R) F]
  {T : Over (Spec (CommRingCat.of R))} (ρ : TF (R := R) F ⟶ T)
namespace GlobalTheory.GtTorsionPoints
theorem _root_.solution (b : T ⟶ D.P.A) {b' : TF (R := R) F ⟶ D.P.A} (hb : b' = ρ ≫ b) (χ : D.X) (k : Fin 4) :
    DegPre.gtφ D F b' χ k = ρ.left ≫ DegPre.gtφT D T b χ k := by
  subst hb
  fin_cases k
  · change (padd D.P.A (DegPre.cF D F χ) (ρ ≫ b)).left = (ρ ≫ padd D.P.A (DegPre.cT D T χ) b).left
    rw [cF_eq D ρ, padd_comp]
  · change (DegPre.cF D F χ).left = (ρ ≫ DegPre.cT D T χ).left
    rw [cF_eq D ρ]
  · rfl
  · change (DegPre.zeroF D F).left = (ρ ≫ DegPre.zeroT D T).left
    rw [zeroF_eq D ρ]
end GlobalTheory.GtTorsionPoints
