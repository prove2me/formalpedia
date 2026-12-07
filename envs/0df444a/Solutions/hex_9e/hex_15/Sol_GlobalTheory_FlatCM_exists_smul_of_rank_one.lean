-- Prove2me | solution 1 for GlobalTheory.FlatCM.exists_smul_of_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:27:44.149752+00:00
-- url     : https://prove2.me/submissions/d5b6202b-5704-42fd-84e0-daf24f2cd1ab

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulOfRankOne
import Theorems.hex_2b.hex_e8.Thm_GlobalTheory_FlatCM_dvd_of_smul_end_eq_smul
import Theorems.hex_cc.hex_96.Thm_GlobalTheory_CM_CMLat_exists_smul_eq_smul
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatCM
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM Polynomial
namespace GlobalTheory.FlatCM
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (h : D.p + D.q = 1) (γ : D.La →+ D.La) (hγ : ∀ (s : 𝓞 E) (x : D.La), γ (s • x) = s • γ x) :
    ∃ g : 𝓞 E, ∀ x, γ x = g • x := by
  have := D.fin
  have := D.proj
  have hr : Module.finrank (𝓞 E) D.La = 1 := D.rank.trans h
  have : Nontrivial D.La := Module.nontrivial_of_finrank_pos (R := 𝓞 E) (by rw [hr]; exact one_pos)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : D.La)
  obtain ⟨a, b, ha, hab⟩ := CMLat.exists_smul_eq_smul hr hx₀ (γ x₀)
  have key : ∀ x, a • γ x = b • x := fun x => by
    obtain ⟨r, s, hr0, e⟩ := CMLat.exists_smul_eq_smul hr hx₀ x
    have h1 : r • (a • γ x - b • x) = 0 := by
      rw [smul_sub, smul_comm r a, ← hγ, e, hγ, smul_comm a s, hab, smul_comm r b, e, smul_comm s b, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left hr0)
  let f : Module.End (𝓞 E) D.La := { toFun := γ, map_add' := γ.map_add, map_smul' := hγ }
  obtain ⟨g, rfl⟩ := dvd_of_smul_end_eq_smul f ha key hx₀
  refine ⟨g, fun x => ?_⟩
  have h1 : a • (γ x - g • x) = 0 := by rw [smul_sub, key, mul_smul, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left ha)
end GlobalTheory.FlatCM
