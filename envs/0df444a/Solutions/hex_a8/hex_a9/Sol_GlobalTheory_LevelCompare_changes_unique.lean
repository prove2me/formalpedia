-- Prove2me | solution 1 for GlobalTheory.LevelCompare.changes_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:22:58.556886+00:00
-- url     : https://prove2.me/submissions/cb029940-ffa3-4853-b41f-998243b54f21

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_c2.hex_93.Thm_GlobalTheory_LevelCompare_eq_id_of_trivAt
import Theorems.hex_2d.hex_eb.Thm_GlobalTheory_LevelCompare_changes_comp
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
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {l l₂ : Level H}
namespace GlobalTheory.LevelCompare
theorem _root_.solution (Xo : Moduli D l) {u : Lhat D ≃ₗ[Zhat] Lhat D}
    (hu : ∀ c x, u (hatMul D c x) = hatMul D c (u x)) {r r' : Xo.X ⟶ Xo.X} (σ : Xo.X ≅ Xo.X)
    (hr : r ≫ Xo.s = Xo.s) (hr' : r' ≫ Xo.s = Xo.s) (hσ : σ.hom ≫ Xo.s = Xo.s) (h : ChangesLevelBy Xo u r)
    (h' : ChangesLevelBy Xo u r') (k : ChangesLevelBy Xo u⁻¹ σ.hom) : r = r' := by
  have e : ∀ {r : Xo.X ⟶ Xo.X}, r ≫ Xo.s = Xo.s → ChangesLevelBy Xo u r → r ≫ σ.hom = 𝟙 _ := fun hr h =>
    eq_id_of_trivAt Xo (u := u * u⁻¹) (by rw [mul_inv_cancel]; exact one_mem _) (by rw [Category.assoc, hσ, hr])
      (changes_comp Xo hu h k)
  exact (cancel_mono σ.hom).1 ((e hr h).trans (e hr' h').symm)
end GlobalTheory.LevelCompare
