-- Prove2me | solution 1 for GlobalTheory.LevQuot.SemiTwist.eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:33:37.0957+00:00
-- url     : https://prove2.me/submissions/64f43410-8667-4cc4-b849-40fe86926b7c

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_1b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModNOfDvdModulus
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapComp
import Definitions.hex_40.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimTrivialOfMult
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_3e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliRepOfBase
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompEqIdOfTwists
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteDimensionalField
import Theorems.hex_ef.hex_9c.Thm_GlobalTheory_LevQuot_isReduced_moduli
import Theorems.hex_8b.hex_5b.Thm_P2M_GlobalTheory_LevelCover_spMap_id__a96cf4ec904c
import Theorems.hex_3d.hex_99.Thm_P2M_GlobalTheory_LevelTwist_sabMapId___56b613ef0187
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
noncomputable section
open GlobalTheory GlobalTheory.LevQuot
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l : Level H}
namespace GlobalTheory.LevQuot
namespace SemiTwist
theorem _root_.solution {Xo : Moduli D l} {f g σ} (m : SABMap Xo.univ.t Xo.univ.t f) (h : SemiTwist Xo f m.φ g σ)
    (hσ : σ = RingHom.id _) (hg : ∀ a, Xo.univ.etaA (g a) = Xo.univ.etaA a) : f = 𝟙 _ := by
  obtain ⟨h1, h2, h3⟩ := h
  subst hσ
  have hs : f ≫ Xo.s = Xo.s := by rw [h1, GlobalTheory.LevelCover.spMap_id', Category.comp_id]
  obtain ⟨u, -, hu⟩ := Xo.rep Xo.X Xo.s (isReduced_moduli Xo) Xo.univ
  have hid : (GlobalTheory.LevelTwist.sabMapId Xo.univ.t).φ = 𝟙 _ := GlobalTheory.LevelTwist.sabMapId_φ _
  have e1 := hu f ⟨hs, ⟨⟨m, fun a => h2 a, fun a => by
    have := h3 a
    rwa [hg a] at this⟩⟩⟩
  have e2 := hu (𝟙 _) ⟨Category.id_comp _, ⟨⟨GlobalTheory.LevelTwist.sabMapId Xo.univ.t, fun a => by
      change _ ≫ (GlobalTheory.LevelTwist.sabMapId Xo.univ.t).φ = _
      rw [hid, Category.comp_id, Category.id_comp], fun a => by
      change _ ≫ (GlobalTheory.LevelTwist.sabMapId Xo.univ.t).φ = _
      rw [hid, Category.comp_id, Category.id_comp]⟩⟩⟩
  exact e1.trans e2.symm
end SemiTwist
end GlobalTheory.LevQuot
