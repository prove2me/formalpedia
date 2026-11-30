-- Prove2me | solution 1 for GlobalTheory.LiftAut.eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:26:21.079124+00:00
-- url     : https://prove2.me/submissions/a487f39f-5e25-462b-9fbc-95bd9e88bb25

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftOfUniqueOfSimilitude
import Theorems.hex_6f.hex_ae.Thm_GlobalTheory_ObjMaps_id_comp_cancel
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field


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
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.LiftAut
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.LiftAut
theorem _root_.solution {l : Level H} (Xo : Moduli D l) (f : Xo.X ⟶ Xo.X) (m : SABMap Xo.univ.t Xo.univ.t f)
    (hf : f ≫ Xo.s = Xo.s) (h : ∀ a, (Xo.univ.eta a).left ≫ m.φ = f ≫ (Xo.univ.eta a).left)
    (hA : ∀ a, (Xo.univ.etaA a).left ≫ m.φ = f ≫ (Xo.univ.etaA a).left) : f = 𝟙 _ := by
  have hsm : Smooth Xo.s := Xo.smooth.smooth
  have hred : IsReduced Xo.X :=
    (GlobalTheory.isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field _ Xo.X Xo.s hsm).1
  obtain ⟨f0, -, huniq⟩ := Xo.rep Xo.X Xo.s hred Xo.univ
  obtain ⟨mid, -⟩ := (GlobalTheory.ObjMaps.id_comp_cancel E H D l _ _ _ (baseKA l) (baseKA l) (baseKA l)
    Xo.X Xo.X Xo.X Xo.s Xo.s Xo.s Xo.univ Xo.univ Xo.univ).1
  have h1 : f = f0 := huniq f ⟨hf, ⟨⟨m, h, hA⟩⟩⟩
  have h2 : 𝟙 Xo.X = f0 := huniq (𝟙 _) ⟨Category.id_comp _, ⟨mid⟩⟩
  rw [h1, h2]
end GlobalTheory.LiftAut
