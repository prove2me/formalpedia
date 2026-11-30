-- Prove2me | solution 1 for GlobalTheory.ZH.TorusVal.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T14:18:20.348762+00:00
-- url     : https://prove2.me/submissions/f8376d96-35c3-4a87-a02f-2a9cf7e3f849

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_2b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsLevelPoint
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationsTorusExtensionPoints
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_f5.hex_fb.Thm_GlobalTheory_ZH_TorusVal_normIs_th
import Theorems.hex_1e.hex_2a.Thm_GlobalTheory_ZH_TorusVal_gtN_iff
import Theorems.hex_22.hex_d6.Thm_GlobalTheory_ZH_TorusVal_normIs_tau
import Theorems.hex_69.hex_0d.Thm_GlobalTheory_ZH_GeoModel_exists_gtN
import Theorems.hex_28.hex_72.Thm_GlobalTheory_ZH_GeoModel_exists_intGood
import Theorems.hex_b7.hex_38.Thm_GlobalTheory_ZH_GeoModel_gtN_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_4f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gt_mul
import Theorems.hex_b7.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isAdd_iff
import Theorems.hex_1e.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isIota_iff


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
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorusVal
open GlobalTheory.ZH.GeoModel ReciprocityTheory.ChartRestriction.G.DVR
variable {p : ℕ} [Fact p.Prime]
variable {z : Sp (PadicAlgCl p)}
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
  {ρ : S.Real} {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
namespace GlobalTheory.ZH.TorusVal
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab), (∃ J, u.IntGood J ∧ ∀ z, Good u.D.toPre.P.L z J) ∧ (∀ g : GtPtF u.D.toPre (PadicAlgCl p), ∃ ν : u.D.toPre.X →+ ℝ, u.GtN g ν) ∧ (∀ (g : GtPtF u.D.toPre (PadicAlgCl p)) ν ν', u.GtN g ν → u.GtN g ν' → ν = ν') ∧ (∀ (g g' g'' : GtPtF u.D.toPre (PadicAlgCl p)) ν ν', GtPtF.IsAdd g g' g'' → u.GtN g ν → u.GtN g' ν' → u.GtN g'' (ν + ν')) ∧ ∀ (y : u.D.toPre.X) (g : GtPtF u.D.toPre (PadicAlgCl p)), GtPtF.IsIota y g → u.GtN g (QuadraticMap.polar l.q y) := by
  intro _ o Ω _ _ _ _ S ρ p _ y₀ u l
  obtain ⟨J, hJ, hG'⟩ := exists_intGood u
  let z : Sp (PadicAlgCl p) := cpt _
  have hG := hG' z
  refine ⟨⟨J, hJ, hG'⟩, fun g => ?_, gtN_unique u, fun g g' g'' ν ν' h a a' => ?_, fun y g h => ?_⟩
  · obtain ⟨ν, hν⟩ := exists_gtN u g
    refine ⟨AddMonoidHom.mk' ν fun χ χ' => ?_, hν⟩
    have a := (gtN_iff hJ hG).1 hν
    have e := gt_mul (𝟙 (TF (R := u.V) (PadicAlgCl p))) hG g χ χ'
    rw [Category.id_comp, Over.id_left] at e
    have b := (a (χ + χ')).mul (normIs_th (cP _ _ χ) (cP _ _ χ') g.b hJ)
    have c := (e ▸ b).unique ((a χ).mul (a χ'))
    rw [_root_.mul_one, ← Real.exp_add, Real.exp_eq_exp] at c
    linarith
  · obtain ⟨-, hs⟩ := (isAdd_iff _ _ _).1 h
    obtain ⟨ν'', hν⟩ := exists_gtN u g''
    obtain rfl : ν'' = ν + ν' := funext fun χ => by
      have b := ((gtN_iff hJ hG).1 hν χ).mul (normIs_th (cP _ _ χ) g.b g'.b hJ)
      have c := (hs χ z J hG ▸ b).unique (((gtN_iff hJ hG).1 a χ).mul ((gtN_iff hJ hG).1 a' χ))
      rw [_root_.mul_one, ← Real.exp_add, Real.exp_eq_exp] at c
      show ν'' χ = ν χ + ν' χ
      linarith
    exact hν
  · obtain ⟨-, hs⟩ := (isIota_iff _ _).1 h
    refine (gtN_iff hJ hG).2 fun χ => ?_
    have e := hs χ z J hG
    rw [Category.id_comp] at e
    exact e ▸ normIs_tau l hJ hG y χ
end GlobalTheory.ZH.TorusVal
