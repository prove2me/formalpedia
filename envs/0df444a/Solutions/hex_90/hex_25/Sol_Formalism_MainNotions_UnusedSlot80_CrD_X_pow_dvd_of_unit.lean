-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.CrD.X_pow_dvd_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:50:48.960533+00:00
-- url     : https://prove2.me/submissions/c343e957-0b21-411d-a94c-8218c1d0703d

import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_9d.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevLetEMul
import Definitions.hex_3f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_StageStep
import Definitions.hex_83.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineFiltrationAntitone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.CrD
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup PowerSeries TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.CrD
theorem _root_.solution {U F : PowerSeries LL} (hU : constantCoeff U ≠ 0) {k : ℕ}
    (h : ∀ j < k, coeff j (U * F) = 0) : ∀ j < k, coeff j F = 0 := by
  have h1 : (X : PowerSeries LL) ^ k ∣ U * F := X_pow_dvd_iff.mpr h
  have h2 : (X : PowerSeries LL) ^ k ∣ F := by
    obtain ⟨g, hg⟩ := h1
    refine ⟨U⁻¹ * g, ?_⟩
    calc F = U⁻¹ * (U * F) := by rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hU, one_mul]
      _ = X ^ k * (U⁻¹ * g) := by rw [hg]; ring
  exact X_pow_dvd_iff.mp h2
end Formalism.MainNotions.UnusedSlot80.CrD
