-- Prove2me | solution 1 for GlobalTheory.ThetaGenerators.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:58:41.445263+00:00
-- url     : https://prove2.me/submissions/67b9605e-64a6-4e12-a46c-096c35da995f

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_2e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisation
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedNormalisation
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenMul
import Definitions.hex_a6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPowMulEqOne
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_06.hex_40.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OperatorOnPullbackEqSum
import Theorems.hex_04.hex_17.Thm_GlobalTheory_TorusExt_gtAct_iff_eq_gtSmul
import Theorems.hex_79.hex_64.Thm_GlobalTheory_TorusExt_iota_smul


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaGenerators
open TorusExt
attribute [local instance] gtGroup
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {O : Type} [CommRing O] [StarRing O] [Module O D.X]
namespace GlobalTheory.ThetaGenerators
theorem _root_.solution (hG : GlobalFnsSt) (hB : D.TauBimult) (oa : D.OAct O) (a : O) (N k : ℕ)
    (haa : a * star a = (N : O)) (u v : O) (huv : u * N + v * k = 1) (p : QkPt D F k) :
    ∃ (p' : QkPt D F k) (p₁ : QkPt D F (k * N)), QkPt.Equiv D F p p' ∧ GtAct oa a p₁.g p'.g ∧
      p₁.y = star a • p'.y ∧ ∀ b : O, QkPt.Equiv D F (qkZero hB F k) (qkSmul hB hG oa b p) →
        QkPt.Equiv D F (qkZero hB F (k * N)) (qkSmul hB hG oa b p₁) := by
  letI := gtModule hG oa F
  have hs : ∀ (c : O) (g : GtPtF D F), gtSmul hG oa c g = c • g := fun _ _ => rfl
  have hι : ∀ (c : O) (y : D.X), iota hB F (c • y) = c • iota hB F y := iota_smul hG oa hB
  have hp : (k : O) • p.g = iota hB F p.y := by rw [Nat.cast_smul_eq_nsmul]; exact qk_nsmul hB p
  have e : u * N = 1 + k * -v := by linear_combination huv
  refine ⟨qkSmul hB hG oa (u * N) p, qkMk hB (star a • (u * N) • p.y) ((u * star a) • p.g) ?_, ?_, ?_, rfl, ?_⟩
  · rw [hι, hι, ← hp, ← Nat.cast_smul_eq_nsmul O, smul_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  · refine (equiv_iff hB _ _).2 ⟨(-v) • p.y, ?_, ?_⟩
    · show (u * N) • p.y = p.y + k • (-v) • p.y
      rw [e, add_smul, one_smul, mul_smul, Nat.cast_smul_eq_nsmul]
    · show (u * N) • p.g = p.g + iota hB F ((-v) • p.y)
      rw [hι, ← hp, e, add_smul, one_smul, mul_comm, mul_smul]
  · refine (gtAct_iff_eq_gtSmul hG oa _ _ _).2 ?_
    show (u * N) • p.g = a • (u * star a) • p.g
    rw [smul_smul, ← haa]
    congr 1
    ring
  · intro b hb
    obtain ⟨z, hy, hg⟩ := (equiv_iff hB _ _).1 hb
    have hy' : b • p.y = (k : O) • z := by
      rw [Nat.cast_smul_eq_nsmul]; exact hy.trans (zero_add _)
    have hg' : b • p.g = iota hB F z := hg.trans (zero_add _)
    refine (equiv_iff hB _ _).2 ⟨(u * star a) • z, ?_, ?_⟩
    · show b • star a • (u * N) • p.y = 0 + (k * N) • (u * star a) • z
      rw [zero_add, smul_comm b, smul_comm b, hy', ← Nat.cast_smul_eq_nsmul O, smul_smul, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
    · show b • (u * star a) • p.g = 0 + iota hB F ((u * star a) • z)
      rw [zero_add, smul_comm b, hg', hι]
end GlobalTheory.ThetaGenerators
