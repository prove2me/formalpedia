-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.posIdele_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:35.019954+00:00
-- url     : https://prove2.me/submissions/1e1a8d4b-9319-43db-b8fd-3b08f5619c34

import Mathlib
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction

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
theorem _root_.solution {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    posIdele (K := K) r hr * posIdele ρ hρ = posIdele (r * ρ) (mul_pos hr hρ) := by
  have h := map_mul (posIdeleHom K) ⟨r, hr⟩ ⟨ρ, hρ⟩
  rw [posIdeleHom_apply, posIdeleHom_apply, posIdeleHom_apply] at h
  exact h.symm
end GroundTheory.Automorphic.Reduction
