-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Vac.continuous_hz_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:06:35.160579+00:00
-- url     : https://prove2.me/submissions/041cc70c-a5f0-4174-97b3-5a6853e52e02

import Mathlib
import Definitions.hex_1e.hex_8c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TopSing
import Definitions.hex_84.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_MapsToUpToSign
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_c7.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_hLoc
import Theorems.hex_57.hex_be.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_weight_factor
import Theorems.hex_ef.hex_42.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_hLoc_pos
import Theorems.hex_98.hex_ec.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_hz_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Vac
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {m n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ε : Fin m → Bool} {c t : ℝ} {p q : ℕ} {e : ℤ} {sL : PX m n →ₗ[ℂ] (GR n → ℂ)}
  {ρ : GR n → PX m n →ₗ[ℂ] PX m n} {Pp Γ : Subgroup G} {ι : GR n →* G} {s₀ : ℂ} {Ht : G → ℝ≥0}
  {sec I : PX m n →ₗ[ℂ] (G → ℂ)} {Λ : Set ((G → ℂ) → ℂ)}
namespace PositivityTheory.Rg.Sw.AbsSt.Vac
theorem _root_.solution (hL : LocData ε c t p q e sL ρ) (hG : GlobData ε c sL ρ G Pp Γ ι s₀ Ht sec I Λ)
    (hD : CayleyBlocksInvertible) (z : ℂ) (g0 : G) : Continuous (fun w : GR n => hz Ht sec s₀ z (g0 * ι w)) := by
  obtain ⟨y, K, r, -, hs⟩ := hz_split hL hG g0
  simp_rw [hs z]
  have hyw : Continuous (fun w : GR n => y * w) := continuous_const.mul continuous_id
  refine continuous_const.mul (Continuous.mul ?_ ((continuous_weight_factor hD p q e).comp hyw))
  exact Continuous.cpow (Complex.continuous_ofReal.comp ((continuous_hLoc hD).comp hyw)) continuous_const
    fun w => Complex.ofReal_mem_slitPlane.mpr (hLoc_pos hD _)
end PositivityTheory.Rg.Sw.AbsSt.Vac
