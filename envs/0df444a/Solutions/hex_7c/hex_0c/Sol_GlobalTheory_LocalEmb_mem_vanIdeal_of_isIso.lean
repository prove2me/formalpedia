-- Prove2me | solution 1 for GlobalTheory.LocalEmb.mem_vanIdeal_of_isIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:56:40.615712+00:00
-- url     : https://prove2.me/submissions/54d77e82-8f02-41b5-b8b3-4ade536698c8

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SerreVanishingVeryAmple
import Definitions.hex_0d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSectionEqMulOfVanishingModElement
import Definitions.hex_be.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveAlgebraisationFormalEmbedding
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_ab.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveOfFormalEmbedding
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_8f.hex_04.Thm_GlobalTheory_Unif_FormalEmb_mem_vanIdeal
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LocalEmb
open MvPolynomial GlobalTheory.Unif.PolyStep GlobalTheory.Unif.FormalEmb GlobalTheory.MorAlg
namespace GlobalTheory.LocalEmb
theorem _root_.solution {V σ : Type} [CommRing V] {X X' : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of V))
    {β : X' ⟶ X} [IsIso β] {H : LB X} {H' : LB X'} {s : σ → LB.Sec H} {s' : σ → LB.Sec H'} (hH' : H'.IsLB)
    (h' : IsPull β s s') {t : ℕ} {F : MvPolynomial σ V} (hF : F.IsHomogeneous t)
    (hF0 : F ∈ vanIdeal (β ≫ p) s') : F ∈ vanIdeal p s := by
  obtain ⟨v, -, hs⟩ := h'
  rw [mem_vanIdeal] at hF0 ⊢
  refine fun k => fn_ext fun x hx => ?_
  obtain ⟨z, rfl⟩ := β.surjective x
  obtain ⟨i, hi⟩ := exists_chart hH' z
  have h := Rel.form (w := v) hs p hF z k i hx hi
  rw [hF0 i, ← gsHom_apply (𝟙 _) z _ hi, map_zero, mul_zero] at h
  have e := gs_stalkMap β (𝟙 X) z _ hx (eval₂Hom (AbLaw.cst p (H.U k)) (fun j => (s j).f k) F)
  rw [Category.comp_id, h] at e
  rw [← gsHom_apply (𝟙 _) (β z) _ hx 0, map_zero]
  exact (ConcreteCategory.bijective_of_isIso (β.stalkMap z)).1 (e.trans (map_zero _).symm)
end GlobalTheory.LocalEmb
