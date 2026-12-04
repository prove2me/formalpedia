-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.gm_div_pull_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:14:56.157784+00:00
-- url     : https://prove2.me/submissions/308d80b0-f93c-4cf7-99ff-5ee761775489

import Definitions.hex_17.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVPf
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_7f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVHom
import Theorems.hex_ba.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
section DivPull
variable {X Y : Scheme.{0}}
private theorem gm_res_mul_inv_res (f : Y ⟶ X) (y : Y) {W U₁ U₂ : X.Opens} (h₁ : W ≤ U₁) (h₂ : W ≤ U₂)
    (hy : f y ∈ W) (a : Γ(X, U₁)ˣ) (b : Γ(X, U₂)ˣ) :
    gm f y W (res h₁ a * (res h₂ b)⁻¹) = gm f y U₁ a * (gm f y U₂ b)⁻¹ := by
  rw [map_mul, map_inv, gm_res f y h₁ hy, gm_res f y h₂ hy]
end DivPull
section GenericGen
variable {X A K₀ : Scheme.{0}} {L₁ : LB X} {L₂ : LB X} {L₀ : LB K₀}
end GenericGen
section RigPull
open MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
end RigPull
section Germs
variable {X Y Z : Scheme.{0}}
end Germs
section GermsRig
open MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
variable {S S' Z : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
end GermsRig
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y : Scheme.{0}}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {L M : LB X} (f : Y ⟶ X) (y : Y) (J J' : PUnit → M.ι × L.ι)
    (hy : y ∈ ((LB.div M L).pull f).U J ⊓ ((LB.div M L).pull f).U J') :
    gm (𝟙 Y) y _ (((LB.div M L).pull f).g J J') =
      gm f y (M.U (J ⟨⟩).1 ⊓ M.U (J' ⟨⟩).1) (M.g (J ⟨⟩).1 (J' ⟨⟩).1) *
        (gm f y (L.U (J ⟨⟩).2 ⊓ L.U (J' ⟨⟩).2) (L.g (J ⟨⟩).2 (J' ⟨⟩).2))⁻¹ := by
  have hy' := Opens.mem_inf.1 hy
  have h1 : f y ∈ (LB.div M L).U (J ⟨⟩) ⊓ (LB.div M L).U (J' ⟨⟩) :=
    Opens.mem_inf.2 ⟨(mem_pull_iff (M := LB.div M L) f J y).1 hy'.1,
      (mem_pull_iff (M := LB.div M L) f J' y).1 hy'.2⟩
  show gm (𝟙 Y) y _ (∏ _k : PUnit, _) = _
  simp only [zpow_one]
  refine (congrArg (gm (𝟙 Y) y _) (Fintype.prod_unique _)).trans ?_
  refine (gm_res (𝟙 Y) y _ hy _).trans ((gm_pull (𝟙 Y) f y _ h1 _).trans ?_)
  rw [Category.id_comp]
  exact gm_res_mul_inv_res f y _ _ h1 _ _
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
