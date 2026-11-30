-- Prove2me | solution 1 for GlobalTheory.ZH.special_torsion_eq_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:14:18.969183+00:00
-- url     : https://prove2.me/submissions/b54cd5f5-27cb-46c3-9206-eda1f7d80057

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
import Theorems.hex_f1.hex_e3.Thm_GlobalTheory_SpecialTorsion_pow_eq_one_iff
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_e9.hex_d3.Thm_GlobalTheory_SpecialTorsion_killed_comp_iff
import Theorems.hex_94.hex_32.Thm_GlobalTheory_SpecialTorsion_isUnit_OO
import Theorems.hex_14.hex_b1.Thm_GlobalTheory_SpecialTorsion_isUnit_V
import Theorems.hex_8f.hex_32.Thm_GlobalTheory_SpecialTorsion_exists_lift
import Theorems.hex_1c.hex_f9.Thm_GlobalTheory_SpecialTorsion_exists_of_integral
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open GlobalTheory
open SpecialTorsion
namespace GlobalTheory
namespace ZH
theorem _root_.solution :
    GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab) (σ : S.J → (u.H S.N).Sec) (cls : S.J → u.D.toPre.X) (md : Mod p u.j u.G S.g S.N l.q (u.H S.N) σ cls), (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) → ((S.r * S.N : ℕ) : kb p) ≠ 0 ∧ (∀ x : md.Φ.Pt, x ^ (S.r * S.N) = 1 → ∃ a ∈ l.yy.ker, ∃ (c : Sp (OO p) ⟶ u.G.left) (a' : u.PtC), c ≫ u.G.hom = spMap u.j ∧ gPt p ≫ c = u.toG a' ∧ u.toA a' = spMap y₀ ≫ (ρ.pt a).left ∧ rPt p ≫ c = x.left ≫ md.r) ∧ ∀ a ∈ l.yy.ker, ∃ (c : Sp (OO p) ⟶ u.G.left) (a' : u.PtC) (x : md.Φ.Pt), c ≫ u.G.hom = spMap u.j ∧ gPt p ≫ c = u.toG a' ∧ u.toA a' = spMap y₀ ≫ (ρ.pt a).left ∧ rPt p ≫ c = x.left ≫ md.r ∧ x ^ (S.r * S.N) = 1 := by
  intro _ o Ω _ _ _ _ S ρ p _ y₀ u l σ cls md h
  have hO := isUnit_OO h
  refine ⟨?_, fun x hx => ?_, fun a ha => ?_⟩
  · simpa only [map_natCast] using (hO.map (IsLocalRing.residue (OO p))).ne_zero
  · obtain ⟨a, ha, h'⟩ := exists_lift u (isUnit_V u hO) (x.left ≫ md.r)
      (by rw [Category.assoc, md.cart.1.w, ← Category.assoc, Over.w x]; exact Category.id_comp _)
      ((killed_comp_iff md.cart _ _).2 ((pow_eq_one_iff _ x).1 hx))
    exact ⟨a, (l.ker_iff a).2 ha, h'⟩
  · obtain ⟨c, a', h₁, h₂, h₃, hk⟩ := exists_of_integral u a ((l.ker_iff a).1 ha)
    have hw : (rPt p ≫ c) ≫ u.G.hom = 𝟙 _ ≫ rPt p ≫ spMap u.j := by
      rw [Category.assoc, h₁, Category.id_comp]
    let x : md.Φ.Pt := Over.homMk (md.cart.1.lift _ _ hw) (md.cart.1.lift_snd _ _ _)
    have hx : rPt p ≫ c = x.left ≫ md.r := (md.cart.1.lift_fst _ _ _).symm
    exact ⟨c, a', x, h₁, h₂, h₃, hx,
      (pow_eq_one_iff _ x).2 ((killed_comp_iff md.cart _ _).1 (hx ▸ hk.comp _))⟩
end ZH
end GlobalTheory
