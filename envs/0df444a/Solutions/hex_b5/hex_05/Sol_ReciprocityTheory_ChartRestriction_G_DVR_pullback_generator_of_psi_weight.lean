-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.pullback_generator_of_psi_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:29:28.963826+00:00
-- url     : https://prove2.me/submissions/e7f18bd4-5717-427f-9975-e953d05256f7

import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Theorems.hex_63.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O D.X]
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hG : GlobalFnsSt) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (D : DegData V (maximalIdeal V)) (F : Type) [Field F] [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ))
    {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X] (oa : D.toPre.OAct O) (w0 : O) (hw : TraceFormTwistIso D.toPre oa w0)
    (a : O) (N : ℕ) (hN : 1 ≤ N) (haa : star a * a = (N : O)) (k : ℕ) (χ : D.toPre.X)
    (u : LB.Gen (LB.LinComb D.toPre.P.L (pullφ D F oa a χ) (pullε k N))) (hu : u.IsGen)
    (hc : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ u (DegPre.zF D.toPre F).left)
      (LB.pullGen D.toPre.P.L _ _ (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rigK (k * (N - 1))) (jFK (R := V) F))) :
    ∃ (m : ℕ) (ψ : Fin m → (D.toPre.P.A.left ⟶ D.toPre.P.A.left)) (δ : Fin m → ℤ)
      (eB : LB.Gen (LB.LinComb D.toPre.P.L ψ δ)), eB.IsGen ∧
      FormEq (Sum.elim (fun i => (oa.onB.act a).left ≫ D.toPre.famφB χ i) ψ)
        (Sum.elim (DegPre.famε k) δ) (D.toPre.famφB (star a • χ)) (DegPre.famε (k * N)) ∧
      ∃ c : F, (0 : WithTop ℚ) ≤ v c ∧ ∀ (y : (DegPre.BF D.toPre F).left)
        (J : ((DegPre.BF D.toPre F).left ⟶ D.toPre.P.A.left) → D.toPre.P.L.ι), Good D.toPre.P.L y J →
        (val u (𝟙 _) y J).val = gs (𝟙 _) y ⊤ (gF D.toPre F c) * (val eB (DegPre.prB D.toPre F).left y J).val := by
  obtain ⟨m, ψ, δ, eB, hgen, hform, hval⟩ := pullGen_one hG D F oa w0 hw a N hN haa k χ u hu hc
  refine ⟨m, ψ, δ, eB, hgen, hform, 1, ?_, fun y J hJ => ?_⟩
  · simp
  · have h1 := hval _ (𝟙 _) y J hJ
    rw [Category.id_comp] at h1
    have hg : gs (𝟙 _) y ⊤ (gF D.toPre F (1 : F)) = 1 := by
      unfold gs
      rw [dif_pos (by simp)]
      simp only [map_one]
    rw [h1, hg, _root_.one_mul]
end ReciprocityTheory.ChartRestriction.G.DVR
