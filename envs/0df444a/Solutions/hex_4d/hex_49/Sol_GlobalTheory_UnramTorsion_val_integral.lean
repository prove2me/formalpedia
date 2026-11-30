-- Prove2me | solution 1 for GlobalTheory.UnramTorsion.val_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:29:40.192153+00:00
-- url     : https://prove2.me/submissions/73dda1e2-b72f-4806-a843-f6f1b21a7e91

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawCommutativityValue
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
import Theorems.hex_34.hex_70.Thm_GlobalTheory_BXOf_sig_nat
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnramTorsion
open IsLocalRing GlobalTheory.TorusExt GlobalTheory.BXOf
variable {X Y : Scheme.{0}} {L : LB X} {W F : Type} [CommRing W] [IsDomain W] [IsLocalRing W] [Field F]
omit [IsDomain W]
namespace GlobalTheory.UnramTorsion
theorem _root_.solution (i : W →+* F) {J₀ : X → L.ι} (h₀ : ∀ x, x ∈ L.U (J₀ x)) {J : (Sp F ⟶ X) → L.ι}
    (hJ : ∀ ψ : Sp W ⟶ X, J (spMap i ≫ ψ) = J₀ (ψ (closedPoint W))) {K : Type} [Fintype K] {φ : K → (Y ⟶ X)}
    {ε : K → ℤ} (t : LB.Gen (LB.LinComb L φ ε)) (r : Sp W ⟶ Y) :
    ∃ u : Wˣ, (sig F (val t (spMap i ≫ r) (closedPoint F) J) : F) = i u := by
  have e := val_of t (spMap i ≫ r) (closedPoint F) J (fun k => J₀ ((r ≫ φ k) (closedPoint W)))
    (fun k => by rw [Category.assoc, hJ])
  have m : r (closedPoint W) ∈ LB.wchart L φ (fun k => J₀ ((r ≫ φ k) (closedPoint W))) :=
    Set.mem_iInter.2 fun k => h₀ ((r ≫ φ k) (closedPoint W))
  exact ⟨_, (congrArg (fun u => (sig F u : F)) e).trans (congrArg Units.val (sig_nat i r m _).symm)⟩
end GlobalTheory.UnramTorsion
