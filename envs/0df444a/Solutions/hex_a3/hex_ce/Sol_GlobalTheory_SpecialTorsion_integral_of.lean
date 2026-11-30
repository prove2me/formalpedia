-- Prove2me | solution 1 for GlobalTheory.SpecialTorsion.integral_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:46:45.27058+00:00
-- url     : https://prove2.me/submissions/5513d26a-dbc9-40d3-a64a-3dd9f200525e

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClassicalLiftOfSmooth
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_dd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_AdelicGL2ExtOfLocalComponents
import Definitions.hex_c0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpecialFibreTorsionEqReductions
import Theorems.hex_6f.hex_d4.Thm_GlobalTheory_SpecialTorsion_exists_descent
import Theorems.hex_00.hex_c7.Thm_P2M_GlobalTheory_SpecialTorsion_spMap_y__a0a5c309462e
import Theorems.hex_7c.hex_ac.Thm_GlobalTheory_SpecialTorsion_isPullback_gen
import Theorems.hex_93.hex_34.Thm_GlobalTheory_SpecialTorsion_isDominant_jK
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.SpecialTorsion
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ}
  [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
namespace GlobalTheory.SpecialTorsion
theorem _root_.solution (a : S.Gam) (c : Sp (OO p) ⟶ u.G.left) (a' : u.PtC) (h₂ : gPt p ≫ c = u.toG a')
    (h₃ : u.toA a' = spMap y₀ ≫ (ρ.pt a).left) : u.Integral a := by
  have hw : (spMap u.yK ≫ (ρ.pt a).left) ≫ ρ.P.A.hom = 𝟙 _ ≫ spMap u.yK := by
    rw [Category.assoc, Over.w, Category.id_comp]
    exact Category.comp_id _
  let x := (isPullback_gen u).lift _ _ hw
  have hx : spMap (algebraMap (FractionRing u.V) (PadicAlgCl p)) ≫ x = a'.left := by
    refine (isPullback_gen u).hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc, ← spMap_y₀]
      exact h₃.symm
    · rw [Category.assoc, IsPullback.lift_snd, Category.comp_id]
      exact (Over.w a').symm
  obtain ⟨h, hh⟩ := exists_descent (algebraMap u.V (FractionRing u.V)) (IsFractionRing.injective _ _)
    (algebraMap (FractionRing u.V) (PadicAlgCl p)) (OO p).subtype
    (fun z ⟨w, hw⟩ => (u.norm_le z).1 ((mem_OO_iff _).1 (hw ▸ w.2))) c
    (x ≫ pullback.fst u.G.hom (jK u.V)) (by rw [← Category.assoc, hx]; exact h₂)
  refine ⟨h, x, ?_, hh.symm, IsPullback.lift_snd _ _ _ _, IsPullback.lift_fst _ _ _ _⟩
  have := isDominant_jK u
  refine ext_of_isDominant (jK u.V) ?_
  rw [← Category.assoc, hh, Category.assoc, pullback.condition, ← Category.assoc,
    IsPullback.lift_snd, Category.id_comp, Category.comp_id]
end GlobalTheory.SpecialTorsion
