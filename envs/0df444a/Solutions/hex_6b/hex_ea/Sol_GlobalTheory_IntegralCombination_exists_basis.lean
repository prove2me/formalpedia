-- Prove2me | solution 1 for GlobalTheory.IntegralCombination.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:46:53.488047+00:00
-- url     : https://prove2.me/submissions/29d384d0-8c15-4b8b-8d83-403a2cc990bc

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPivot
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralBasis
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SvalEqZeroOfExpandsAt
import Theorems.hex_ed.hex_7f.Thm_GlobalTheory_IntegralCombination_sval_pullAb
import Theorems.hex_bc.hex_cd.Thm_GlobalTheory_PullbackValuation_exists_integral_basis
import Theorems.hex_b6.hex_98.Thm_P2M_GlobalTheory_FieldBaseChange_sec_ext__7d36e2669680
import Theorems.hex_cf.hex_aa.Thm_P2M_GlobalTheory_FieldBaseChange_sval_smul__9bcebbd1d3c5
import Theorems.hex_dc.hex_f9.Thm_P2M_GlobalTheory_FieldBaseChange_sval_sum__11871ebd81a9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IntegralCombination
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange GlobalTheory.PullbackValuation
variable {V : Type} [CommRing V] [IsDomain V] (D : DegPre V) (F : Type) [Field F] [Algebra (FractionRing V) F]
namespace GlobalTheory.IntegralCombination
theorem _root_.solution [IsDiscreteValuationRing V] (hT : TwistBaseChangeStatement) {k : ℕ} (hk : 1 ≤ k) (α : D.X) :
    ∃ (m : ℕ) (b : Fin m → SecAb D k α), (∀ s : SecAb D k α, ∃ c : Fin m → V, s = ∑ i, c i • b i) ∧
      ∀ a a' : Fin m → F, ∑ i, a i • pullAb D F k α (b i) = ∑ i, a' i • pullAb D F k α (b i) → a = a' := by
  obtain ⟨m, b, -, -, -, hu, hs⟩ := exists_integral_basis hT D F k hk α
  refine ⟨m, b, fun s => ?_, fun a a' h => hu a a' fun y J hJ => ?_⟩
  · obtain ⟨c, hc⟩ := hs s
    refine ⟨c, sec_ext' D.P.isLB fun y J hJ => ?_⟩
    rw [hc _ _ y J hJ, sval_sum' hJ]
    exact Finset.sum_congr rfl fun i _ => (sval_smul' (π := D.P.A.hom) hJ _ (c i) (b i)).symm
  · have H := congrArg (fun s : SecAbF D F k α => sval s (𝟙 _) y J) h
    have e : ∀ i, sval (pullAb D F k α (b i)) (𝟙 _) y J = sval (b i) (DegPre.prB D F).left y J := fun i =>
      (sval_pullAb D F _ _ hJ).trans (by rw [Category.id_comp])
    simp only [sval_sum' hJ, sval_smul' hJ, Category.id_comp] at H
    exact (Finset.sum_congr rfl fun i _ => congrArg _ (e i).symm).trans
      (H.trans (Finset.sum_congr rfl fun i _ => congrArg _ (e i)))
end GlobalTheory.IntegralCombination
