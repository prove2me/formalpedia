-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.exists_admissible_isEulerSystem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:31:23.277759+00:00
-- url     : https://prove2.me/submissions/c3dd0ac0-aeb5-4bc3-ad0a-3d631bf27256

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_64.hex_2e.Thm_GlobalTheory_ZH_ThetaSys_hasTests_of_eq_one
import Theorems.hex_2a.hex_09.Thm_GlobalTheory_ZH_ThetaSys_isEE_const_of_eq_one
import Theorems.hex_30.hex_7e.Thm_GlobalTheory_ZH_ThetaSys_exists_at_of_cen
import Theorems.hex_12.hex_19.Thm_GlobalTheory_ZH_ThetaSys_exists_adm
import Theorems.hex_4a.hex_aa.Thm_GlobalTheory_ZH_exists_cen_ofAffine_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
variable (o Ω : Type) [CommRing o] [IsDedekindDomain o] [Field Ω] [Algebra o Ω] [IsFractionRing o Ω]
variable {o Ω}
namespace GlobalTheory.ZH
namespace ThetaSys
theorem _root_.solution (S : ThetaSys o Ω) (h : S.R = ⊥) (hth : ∀ x, S.th x = 1) (hev : ∀ x i, S.ev x i = 1) :
    ∃ (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), S.admitted M U₀ ∧ S.IsEE M U₀ EE ∧
      ∀ (p : ℕ) [Fact p.Prime], (∃ φ : o →+* PadicAlgCl p, (∀ a, ‖φ a‖ ≤ 1) ∧ Function.Injective φ) →
        ∃ (z : M.Z) (y : Sp (OO p) ⟶ M.Z) (y₀ : S.R →+* PadicAlgCl p),
          M.Cen U₀ z y ∧ S.At M y y₀ ∧ (∀ a, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) ∧ Nonempty (S.Test p y₀) := by
  obtain ⟨U, hU⟩ := S.exists_adm h
  refine ⟨_, U, _, hU, S.isEE_const_of_eq_one hth hev _ U, fun p _ ⟨φ, hφ, hinj⟩ => ?_⟩
  obtain ⟨z, y, hc⟩ := exists_cen_ofAffine_self φ hφ hinj hU.1.ne
  obtain ⟨y₀, h1, h2⟩ := S.exists_at_of_cen _ hU.1.le hc
  exact ⟨z, y, y₀, hc, h1, h2, S.hasTests_of_eq_one hth hev p y₀ h2⟩
end ThetaSys
end GlobalTheory.ZH
