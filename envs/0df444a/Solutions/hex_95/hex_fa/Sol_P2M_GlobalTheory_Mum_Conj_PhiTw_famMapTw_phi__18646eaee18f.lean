-- Prove2me | solution 1 for P2M_GlobalTheory_Mum_Conj_PhiTw_famMapTw_phi__18646eaee18f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:22:32.660468+00:00
-- url     : https://prove2.me/submissions/eaa2c724-2d47-4fe2-bf5e-254198a174d5

import Mathlib
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_1c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistBijective
import Definitions.hex_48.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OperatorRelationPullbackGaloisAutomorphism
import Theorems.hex_50.hex_1d.Thm_GlobalTheory_Mum_Conj_PhiTw_famMapTw_trPt
import Theorems.hex_6a.hex_dc.Thm_P2M_GlobalTheory_Mum_Conj_PhiTw_famMapTw_fam__aa40838a338c
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Conj
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Conj GlobalTheory.Mum.Conj.PhiTw
open GlobalTheory.FieldBaseChange GlobalTheory.Mum.Conj.FamBij
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.Mum.Conj.PhiTw
theorem _root_.solution (D : DegPre R) (ρ : Kb R →ₐ[FractionRing R] Kb R) {y y₀ : D.X} (α : D.X)
    {b b₀ : TF (R := R) (Kb R) ⟶ D.P.A} (hy : y₀ = y) (hb : twF ρ ≫ b₀ = b) :
    (fun k => (famMapTw D ρ).left ≫ DegPre.phiφ D (Kb R) y₀ α b₀ k) = DegPre.phiφ D (Kb R) y α b := by
  subst hy
  funext k
  rcases k with i | i
  · exact famMapTw_famφ D ρ _ i
  · show (famMapTw D ρ).left ≫ (DegPre.trPt D (Kb R) b₀).left ≫ DegPre.famφ D (Kb R) α i =
      (DegPre.trPt D (Kb R) b).left ≫ DegPre.famφ D (Kb R) α i
    rw [← Category.assoc, ← Over.comp_left, famMapTw_trPt D ρ hb, Over.comp_left, Category.assoc,
      famMapTw_famφ]
end GlobalTheory.Mum.Conj.PhiTw
