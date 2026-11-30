-- Prove2me | solution 1 for GlobalTheory.IntegralGenerator.exists_unit_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:58:42.825232+00:00
-- url     : https://prove2.me/submissions/8c639df8-3eaa-4710-9fe9-738fab5f82c3

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_f7.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadAlg
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValVEqOneIntegralGenerators
import Theorems.hex_db.hex_3c.Thm_GlobalTheory_IntegralGenerator_exists_sec_along
import Theorems.hex_89.hex_ec.Thm_Formalism_L2_Pj_thf_secUp
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_ce.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_eq_iff
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_a8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_one
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory GlobalTheory.IntegralGenerator
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace GlobalTheory.IntegralGenerator
theorem _root_.solution {V : Type} [CommRing V] (p : X ⟶ Sp V) (p' : X' ⟶ Sp V) (hp : F ≫ p = p') [IsIso F]
    (hL : L.IsLB) (hL' : L'.IsLB) {w : LB.Iso L' (L.pull F)} (hw : PGen w) (θ : LB.Sec L) (θ' : LB.Sec L')
    (hθ : ∀ σ : LB.Sec L, ∃! a : V, ∀ i, σ.f i = constFn p _ a * θ.f i)
    (hθ' : ∀ σ : LB.Sec L', ∃! a : V, ∀ i, σ.f i = constFn p' _ a * θ'.f i) :
    ∃ b : Vˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) j k, F (r z) ∈ L.U j → r z ∈ L'.U k →
      gs (r ≫ F) z _ (θ.f j) = (gw w r z j k).val * (cst (r ≫ p') z (b : V) * gs r z _ (θ'.f k)) := by
  obtain ⟨τ', hτ'⟩ := sec_pull_down hw hL hL' θ
  obtain ⟨b, hb, -⟩ := hθ' τ'
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) j k, F (r z) ∈ L.U j → r z ∈ L'.U k →
      gs (r ≫ F) z _ (θ.f j) = (gw w r z j k).val * (cst (r ≫ p') z b * gs r z _ (θ'.f k)) :=
    fun Z r z j k hj hk => by rw [hτ' Z r z j k hj hk, hb k, gs_mul _ z _ hk, gs_constFn _ _ _ z hk]
  obtain ⟨s, hs⟩ := thf_secUp hw hL hL' θ'
  obtain ⟨τ, hτ⟩ := exists_sec_along (inv F) (IsIso.inv_hom_id F) s
  obtain ⟨b', hb', -⟩ := hθ τ
  have one : ∀ k, θ'.f k = constFn p' _ (b' * b) * θ'.f k := (sec_eq_iff _ _ _ _).2 fun k y hy => by
    obtain ⟨j, hj⟩ := exists_chart hL (F y)
    have e₁ := hτ _ F y j hj
    have e₂ := key _ (𝟙 _) y j k hj hy
    rw [IsIso.hom_inv_id, hs _ (𝟙 _) y (fun _ => j) k (mem_pull.2 hj) hy, hb' j, gs_mul _ y _ hj,
      gs_constFn _ _ _ y hj, hp] at e₁
    rw [Category.id_comp, Category.id_comp] at e₂
    rw [e₂, mul_left_comm, Units.mul_right_inj, ← _root_.mul_assoc, ← H1.cst_mul] at e₁
    exact e₁.symm
  have one' : ∀ k, θ'.f k = constFn p' _ 1 * θ'.f k := (sec_eq_iff _ _ _ _).2 fun k y _ => by
    rw [H1.cst_one, _root_.one_mul]
  have u : b' * b = 1 := (hθ' θ').unique one one'
  exact ⟨⟨b, b', (mul_comm _ _).trans u, u⟩, key⟩
end GlobalTheory.IntegralGenerator
