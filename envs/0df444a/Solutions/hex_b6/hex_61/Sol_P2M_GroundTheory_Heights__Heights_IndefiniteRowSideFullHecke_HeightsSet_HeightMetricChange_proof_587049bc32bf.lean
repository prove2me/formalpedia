-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_HeightMetricChange_proof_587049bc32bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:48:25.633486+00:00
-- url     : https://prove2.me/submissions/12769eb4-53db-47c4-8dfb-d96716f6e3f6

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_4b.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveComplexPoint
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_57.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_SegreEqSmulOfEqvGen
import Theorems.hex_a1.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_abs_ptsIntegral_sub_le_1e7af10d25c7
import Theorems.hex_ba.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
namespace HeightMetricChange
theorem _root_.solution (hpt : CurveComplexPoint.Statement) :
    _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet.HeightMetricChange.Statement := by
  intro K _ ι _ I P A A' c hI hA hA' ha hc W hW hPW
  obtain ⟨z₀, hz₀⟩ := hpt K ι W hW
  have hmc : ∀ z ∈ mcPts W, z ∈ mcPts P := fun z hz ↦ ⟨hz.1, fun f hf ↦ hz.2 f (hPW hf)⟩
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc z₀ (hmc z₀ hz₀))
  obtain ⟨-, hAdd, hR⟩ := hI
  have hW' : IsArithVar W (0 + 1) := hW
  have hL : ∀ j : Fin 0, IsSmoothHerm ((Fin.elim0 : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) j) :=
    fun j ↦ j.elim0
  have hsnoc : ∀ C : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι,
      (Fin.snoc (Fin.elim0 : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) C : Fin 1 → _) = ![C] := by
    intro C
    funext i
    fin_cases i
    rfl
  have hAi : IsSmoothHerm A'.inv := isSmoothHerm_inv hA'
  have hadd := hAdd W 0 Fin.elim0 A A'.inv hW' hL hA hAi
  have hadd' := hAdd W 0 Fin.elim0 A' A'.inv hW' hL hA' hAi
  have hone : IsMultiHomog (1 : MRing ι) (0 : K → ℕ) := by
    intro m hm k
    classical
    rw [support_one] at hm
    simp [Finset.mem_singleton.mp hm]
  have h1W : (1 : MRing ι) ∉ W := fun h ↦ hW.2.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hRD := hR W 0 Fin.elim0 (A.tensor A'.inv) 1 0 hW' hL (hA.mul hAi)
    (fun k ↦ by simp [HermLine.tensor, HermLine.inv, ha]) hone h1W
  have hRD' := hR W 0 Fin.elim0 (A'.tensor A'.inv) 1 0 hW' hL (hA'.mul hAi)
    (fun k ↦ by simp [HermLine.tensor, HermLine.inv]) hone h1W
  rw [hsnoc, hsnoc, hsnoc] at hadd hadd'
  rw [hsnoc] at hRD hRD'
  have key : I W 1 ![A] - I W 1 ![A'] =
      arInt W 1 (A'.tensor A'.inv) Fin.elim0 - arInt W 1 (A.tensor A'.inv) Fin.elim0 := by
    unfold recR at hRD hRD'
    linarith
  have hlog : ∀ z ∈ mcPts W, |logNorm (A'.tensor A'.inv) 1 z - logNorm (A.tensor A'.inv) 1 z| ≤ c := by
    intro z hz
    have hpA := A.pos z hz.1
    have hpA' := A'.pos z hz.1
    have e1 : logNorm (A'.tensor A'.inv) 1 z = 0 := by
      simp [logNorm, HermLine.tensor, HermLine.inv, hpA'.ne']
    have e2 : logNorm (A.tensor A'.inv) 1 z = - Real.log (A.h z / A'.h z) := by
      simp only [logNorm, HermLine.tensor, HermLine.inv, map_one, norm_one]
      rw [← Real.log_inv]
      congr 1
      field_simp
    rw [e1, e2, zero_sub, neg_neg]
    exact hc z (hmc z hz)
  unfold height
  rcases Nat.eq_zero_or_pos (degC W) with h0 | hpos
  · simp [h0, hc0]
  · have hd : (0 : ℝ) < degC W := by exact_mod_cast hpos
    rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd, key]
    exact abs_ptsIntegral_sub_le W _ _ _ hc0 hpos hlog
end HeightMetricChange
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
