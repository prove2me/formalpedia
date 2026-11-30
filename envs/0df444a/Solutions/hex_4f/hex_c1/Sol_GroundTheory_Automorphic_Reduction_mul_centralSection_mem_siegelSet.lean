-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.mul_centralSection_mem_siegelSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:22.123976+00:00
-- url     : https://prove2.me/submissions/17e2a3d5-8ff3-4537-92af-2b8f7ba813cb

import Mathlib
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Theorems.hex_99.hex_c4.Thm_GroundTheory_Automorphic_Reduction_posIdele_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open MeasureTheory
open scoped Pointwise ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {ω : Set (AdelicGLn.AdelicGL K n)} {t : ℝ}
    {g : AdelicGLn.AdelicGL K n} (hg : g ∈ siegelSet n ω t) (s : {r : ℝ // 0 < r}) :
    g * centralSection K n s ∈ siegelSet n ω t := by
  obtain ⟨b, hb, _, ⟨r, hr, hratio, rfl⟩, k, hk, rfl⟩ := hg
  set ρ : {r : ℝ // 0 < r} := rpowHom ((n * Module.finrank ℚ K : ℝ))⁻¹ s with hρ
  have hz : centralSection K n s = diagUnits n fun _ => posIdele (K := K) ρ.1 ρ.2 := rfl
  refine ⟨b, hb, diagUnits n (fun i => posIdele (K := K) (r i * ρ.1) (mul_pos (hr i) ρ.2)),
    ⟨fun i => r i * ρ.1, fun i => mul_pos (hr i) ρ.2, fun i j hij => ?_, rfl⟩, k, hk, ?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hratio i j hij) ρ.2.le
  · rw [mul_assoc _ k, ← centralSection_mul_comm s k, ← mul_assoc, mul_assoc b, hz, ← map_mul]
    congr 3
    funext i
    rw [Pi.mul_apply]
    exact posIdele_mul (hr i) ρ.2
end GroundTheory.Automorphic.Reduction
