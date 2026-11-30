-- Prove2me | solution 1 for GlobalTheory.SpecialTorsion.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:00:54.516142+00:00
-- url     : https://prove2.me/submissions/a6614f00-f52d-435a-b86e-1661f004fa41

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
import Theorems.hex_28.hex_dc.Thm_GlobalTheory_SpecialTorsion_gPt_j
import Theorems.hex_00.hex_c7.Thm_P2M_GlobalTheory_SpecialTorsion_spMap_y__a0a5c309462e
import Theorems.hex_7c.hex_ac.Thm_GlobalTheory_SpecialTorsion_isPullback_gen
import Theorems.hex_ec.hex_82.Thm_GlobalTheory_SpecialTorsion_killed_gen_iff
import Theorems.hex_a3.hex_ce.Thm_GlobalTheory_SpecialTorsion_integral_of
import Theorems.hex_a5.hex_a7.Thm_GlobalTheory_GrpTangent_etale_id_pow
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_83.hex_c7.Thm_GlobalTheory_ZJ_exists_classical_lift_of_smooth
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
theorem _root_.solution (hn : IsUnit ((S.r * S.N : ℕ) : u.V)) (x : Sp (kb p) ⟶ u.G.left)
    (hx : x ≫ u.G.hom = rPt p ≫ spMap u.j) (hk : Killed u.G (S.r * S.N) x) :
    ∃ a, u.Integral a ∧ ∃ (c : Sp (OO p) ⟶ u.G.left) (a' : u.PtC), c ≫ u.G.hom = spMap u.j ∧
      gPt p ≫ c = u.toG a' ∧ u.toA a' = spMap y₀ ≫ (ρ.pt a).left ∧ rPt p ≫ c = x := by
  have := u.U.smooth
  have : Etale (𝟙 u.G ^ (S.r * S.N) : u.G ⟶ u.G).left := GrpTangent.etale_id_pow u.G (by
    simpa only [map_natCast] using hn.map (Scheme.ΓSpecIso (CommRingCat.of u.V)).inv.hom)
  have h1 : (1 : u.G ⟶ u.G).left = u.G.hom ≫ η[u.G].left := by
    rw [Hom.one_def, Over.comp_left, show (toUnit u.G).left = u.G.hom from Over.w (toUnit u.G)]
  obtain ⟨c, hc, hc'⟩ := ZJ.exists_classical_lift_of_smooth p _ _
    (𝟙 u.G ^ (S.r * S.N) : u.G ⟶ u.G).left (spMap u.j ≫ η[u.G].left) x
    (by rw [hk, h1, ← Category.assoc, hx, Category.assoc])
  have hcj : c ≫ u.G.hom = spMap u.j := by
    rw [← Over.w (𝟙 u.G ^ (S.r * S.N) : u.G ⟶ u.G), ← Category.assoc, hc, Category.assoc, Over.w]
    exact Category.comp_id _
  have hck : Killed u.G (S.r * S.N) c := by
    rw [Killed, hc, h1, ← Category.assoc, hcj]
  have hw : (gPt p ≫ c) ≫ u.G.hom = spMap (algebraMap (FractionRing u.V) (PadicAlgCl p)) ≫ jK u.V := by
    rw [Category.assoc, hcj, gPt_j]
  let a' : u.PtC := Over.homMk (pullback.lift _ _ hw) (pullback.lift_snd _ _ _)
  have h₂ : gPt p ≫ c = u.toG a' := (pullback.lift_fst _ _ _).symm
  have hA : Killed ρ.P.A (S.r * S.N) (u.toA a') :=
    (killed_gen_iff u _ a'.left).2 (show Killed _ _ (u.toG a') from h₂ ▸ hck.comp _)
  have hz : u.toA a' ≫ ρ.P.A.hom = spMap y₀ := by
    rw [spMap_y₀ u, ThetaSys.Real.UTest.toA, Category.assoc, (isPullback_gen u).w, ← Category.assoc]
    congr 1
    exact Over.w a'
  obtain ⟨a, ha, -⟩ := ρ.pt_bij (PadicAlgCl p) (spMap y₀) (Over.homMk (u.toA a') hz)
    ((pow_eq_one_iff _ _).2 hA)
  have h₃ : u.toA a' = spMap y₀ ≫ (ρ.pt a).left := (congrArg Over.Hom.left ha).symm
  exact ⟨a, integral_of u a c a' h₂ h₃, c, a', hcj, h₂, h₃, hc'⟩
end GlobalTheory.SpecialTorsion
