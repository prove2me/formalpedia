-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__val_unique_804a6199c814
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:00.456484+00:00
-- url     : https://prove2.me/submissions/fae82405-869f-424a-a1ed-ba7c1701b883

import Mathlib
import Definitions.hex_3f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFiniteExtension
import Definitions.hex_ea.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompare
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_a5.hex_33.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_GenOfUnit
import Definitions.hex_7a.hex_bd.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ProdSqrtLead
import Theorems.hex_d0.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_GrNorm_tan_of_valAt
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_d3.hex_2a.Thm_GlobalTheory_T_lie_lattice_eval_at_local_ring
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Cmp
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X} {t' : SAB H X'}
  {f : X' ⟶ X} {Ω Ω' : Type} [Field Ω] [Field Ω'] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω' ⟶ X'} {i : Ω →+* Ω'}
  {Li Li' : Type} [AddCommGroup Li] [Module Ω Li] [AddCommGroup Li'] [Module Ω' Li']
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution (hξ : IsCptGen ξ) (M : LieModel t.G ξ Li) {z : Sp ℂ ⟶ X} (hq : genPt ξ ⤳ centre z) {e : Li}
    {w : epsAt z ⟶ t.G} (hw : M.ValAt z e w) : e ∈ M.lat ⟨centre z, hq⟩ ∧ ∀ w', M.ValAt z e w' → w' = w := by
  obtain ⟨Vz, _, _, ⟨MR⟩⟩ := lieModel_exists X t.G ℂ z
  obtain ⟨ev, hev1, -, -⟩ := GlobalTheory.T.lie_lattice_eval_at_local_ring X t.G Ω ξ Li M ℂ z hq Vz MR hξ t.semi.smooth
  obtain ⟨x, rfl⟩ := MR.onto w (GrNorm.tan_of_valAt hw)
  obtain ⟨he, e2⟩ := (hev1 _ _).1 hw
  refine ⟨he, fun w' hw' => ?_⟩
  obtain ⟨x', rfl⟩ := MR.onto w' (GrNorm.tan_of_valAt hw')
  obtain ⟨_, e3⟩ := (hev1 _ _).1 hw'
  rw [← e2, ← e3]
end LevelTowerAlt.Comparison₂
