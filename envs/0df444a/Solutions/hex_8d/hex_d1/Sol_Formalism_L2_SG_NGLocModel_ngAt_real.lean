-- Prove2me | solution 1 for Formalism.L2.SG.NGLocModel.ngAt_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:37:08.157212+00:00
-- url     : https://prove2.me/submissions/3da4f72e-3f12-4ec5-ba23-945b56d1e7c5

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
import Theorems.hex_b4.hex_89.Thm_Formalism_L2_SG_NGLocModel_real_sum_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGLocModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.LocNG Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
namespace Formalism.L2.SG.NGLocModel
theorem _root_.solution (k C1 : ℕ) (hk : 2 * r + 5 ≤ k) {P : FPair H r} (hNG : NGAt k P (C1 : ℝ)) (R : Reps P)
    (d0 : Datum P) (Ds : Finset (Datum P)) (hD : ∀ d ∈ Ds, d ∈ R.RD) (hn : nn R d0 ≠ ⊤) (hHp : 0 ≤ P.Hp) :
    ∑ d ∈ Ds, Datum.wt d0 d * ‖amp R d (BBne (H := H))‖ ^ 2 ≤
        P.Hp ^ (C1 * (r + 1) ^ 2) * (((qF F : ℕ) : ℝ) ^ (k - 2 * r - 5))⁻¹ * (nn R d0).toReal ∧
      ∑ d ∈ Ds, Datum.wt d0 d * ‖amp R d (fun t => ¬ BBne (H := H) t)‖ ^ 2 ≤
        P.Hp ^ (C1 * (r + 1) ^ 2) * (nn R d0).toReal := by
  obtain ⟨h1, h2, -, -⟩ := hNG R d0
  have hq : (0 : ℝ) ≤ ((qF F : ℕ) : ℝ) := Nat.cast_nonneg _
  have eC : ((C1 : ℕ) : ℝ) * ((r : ℝ) + 1) ^ 2 = ((C1 * (r + 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
  have hk' : ((k - 2 * r - 5 : ℕ) : ℝ) = (k : ℝ) - 2 * r - 5 := by
    have e1 : k - 2 * r - 5 + (2 * r + 5) = k := by omega
    have e2 := congrArg (Nat.cast (R := ℝ)) e1
    push_cast at e2
    linarith
  have eK : -((k : ℝ) - 2 * r - 5) = -((k - 2 * r - 5 : ℕ) : ℝ) := by rw [hk']
  rw [eC, Real.rpow_natCast] at h1 h2
  rw [eK, Real.rpow_neg hq, Real.rpow_natCast] at h1
  have hX1 : 0 ≤ P.Hp ^ (C1 * (r + 1) ^ 2) * (((qF F : ℕ) : ℝ) ^ (k - 2 * r - 5))⁻¹ :=
    mul_nonneg (pow_nonneg hHp _) (inv_nonneg.mpr (pow_nonneg hq _))
  have hX2 : 0 ≤ P.Hp ^ (C1 * (r + 1) ^ 2) := pow_nonneg hHp _
  constructor
  · have h3 := real_sum_le R d0 _ Ds hD h1 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hX1] at h3
  · have h3 := real_sum_le R d0 _ Ds hD h2 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hX2] at h3
end Formalism.L2.SG.NGLocModel
