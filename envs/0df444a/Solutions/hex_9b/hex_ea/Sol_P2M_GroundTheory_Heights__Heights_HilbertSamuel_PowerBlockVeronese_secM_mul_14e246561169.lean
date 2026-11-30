-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_secM_mul_14e246561169
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:09.136473+00:00
-- url     : https://prove2.me/submissions/38b0d0bb-79bd-4cb9-a49e-b24d0eb2fb62

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
import Theorems.hex_39.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_blockDeg_add_185c07efb8b2
import Theorems.hex_5e.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mhMul_fa685b51c398


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
theorem _root_.solution {N : ℕ} {z : (Σ k, addIdx ι N k) → Ω} {n n' : ℕ} {s t : Ω}
    (hs : s ∈ secM z (blockDeg (none : Option K) n)) (ht : t ∈ secM z (blockDeg (none : Option K) n')) :
    s * t ∈ secM z (blockDeg (none : Option K) (n + n')) := by
  rw [secM, Submodule.mem_toAddSubgroup] at hs ht ⊢
  have h := Submodule.mul_mem_mul hs ht
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨g, hg, rfl⟩, _, ⟨g', hg', rfl⟩, rfl⟩
  exact ⟨g * g', by rw [← blockDeg_add]; exact ProjLine.mhMul hg hg', map_mul _ _ _⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
