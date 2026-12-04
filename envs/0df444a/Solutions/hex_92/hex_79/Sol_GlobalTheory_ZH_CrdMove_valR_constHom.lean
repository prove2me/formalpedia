-- Prove2me | solution 1 for GlobalTheory.ZH.CrdMove.valR_constHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:14.370903+00:00
-- url     : https://prove2.me/submissions/1b8adbb7-fc5e-4ce1-8c35-294401794584

import Mathlib
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange
variable {X X' Y : Scheme.{0}} {R : Type} [CommRing R] {I : Type}
namespace GlobalTheory.ZH.CrdMove
theorem _root_.solution {K : Type} [CommRing K] (π : Y ⟶ Sp K) (x : Sp R ⟶ Y) (ψ : K →+* R) (hx : x ≫ π = spMap ψ)
    (U : Y.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (a : K) : valHom x U h (constHom π U a) = ψ a := by
  unfold valHom constHom
  have e1 : Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ x.appLE U ⊤ h = x.appTop := by
    rw [Scheme.Hom.map_appLE]
    rfl
  have key : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ π.appTop ≫
      (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ x.appLE U ⊤ h) ≫
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom = CommRingCat.ofHom ψ := by
    rw [e1, ← Category.assoc π.appTop, ← Scheme.Hom.comp_appTop, hx, spMap, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  exact congrArg (fun φ => φ.hom a) key
end GlobalTheory.ZH.CrdMove
