-- Prove2me | solution 1 for GlobalTheory.ExtLB.gs_sv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:47:20.09552+00:00
-- url     : https://prove2.me/submissions/5b8e055d-5fdb-4a77-b454-fe3279f18550

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
import Theorems.hex_c1.hex_e9.Thm_GlobalTheory_ExtLB_gs_eq_toSt
import Theorems.hex_d4.hex_e6.Thm_GlobalTheory_ExtLB_ev_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ExtLB
open IsLocalRing
variable {X : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
variable {L : LB X}
namespace GlobalTheory.ExtLB
theorem _root_.solution {d : ℕ} (s : H0 L d) (g : A →+* B) (x : Sp A ⟶ X) {i : L.ι} (h : ⊤ ≤ x ⁻¹ᵁ L.U i) (y : Sp B) :
    gs (spMap g ≫ x) y (LB.wchart L (fun _ : Fin 1 => 𝟙 X) (fun _ => i)) (s.f fun _ => i) = toSt y (g (sv s x h)) :=
  (gs_eq_toSt (spMap g ≫ x) _ (fun z _ => le_chart h (Set.mem_univ (spMap g z))) y _).trans
    (congrArg _ (ev_comp g x _ (le_chart h) _ _))
end GlobalTheory.ExtLB
