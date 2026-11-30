-- Prove2me | solution 1 for PositivityTheory.Xgf.OntoKer.qC_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:41:02.109464+00:00
-- url     : https://prove2.me/submissions/bcaba150-e7b2-4aa2-b6ca-8f2909583c54

import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_bb.hex_21.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoKer
import Theorems.hex_54.hex_b4.Thm_PositivityTheory_Xgf_OntoKer_pushHom_bij
import Theorems.hex_e7.hex_61.Thm_PositivityTheory_Xgf_OntoKer_qC_eq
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 100000
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n}
  {Z : ∀ b : Bool, Curve0 H (sgnRt H b)} {P : (FU.Di i).La →+ (Fin g → ℂ)} {hP : IsPeriod (FU.Di i) ty P}
  (X : CMPack Z c FU i hP)
namespace PositivityTheory.Xgf.OntoKer
theorem _root_.solution (b : Bool) (x : Over.mk (sC X) ⟶ (X.C b).P.A) : ∃ z, x = qC X b z := by
  obtain ⟨w', hw'⟩ := (pushHom_bij (hπ X b) (𝟙_ (Over (Sp ℂ)))).2 ((trHom (h1 X)).symm x)
  obtain ⟨w, rfl⟩ := (Z b).u.ex_onto w'
  have hg : (Z b).C'.P.g = 1 := (Z b).C'.dim
  let j0 : Fin (Z b).C'.P.g := ⟨0, by rw [hg]; exact Nat.one_pos⟩
  refine ⟨w j0 / (Z b).c, ?_⟩
  have hw : (fun _ => (Z b).c * (w j0 / (Z b).c)) = w := by
    funext j
    have : j = j0 := Fin.ext (by have h2 : j.1 < 1 := hg ▸ j.2; show j.1 = 0; omega)
    rw [this, mul_div_cancel₀ _ (Z b).c_ne]
  rw [qC_eq, hw, hw', MulEquiv.apply_symm_apply]
end PositivityTheory.Xgf.OntoKer
