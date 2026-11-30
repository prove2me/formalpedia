-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.FarK.cont_hz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:07:12.707557+00:00
-- url     : https://prove2.me/submissions/a9c0d989-72d3-4124-a3d6-1d1b6838ab2c

import Mathlib
import Definitions.hex_9c.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HzBound
import Definitions.hex_08.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SplitMulAlt
import Theorems.hex_b8.hex_27.Thm_PositivityTheory_Rg_Sw_AbsSt_FarK_split_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_0c.hex_9e.Thm_PositivityTheory_Rg_Sw_AbsSt_Far_continuous_hLoc
import Theorems.hex_ca.hex_ac.Thm_PositivityTheory_Rg_Sw_AbsSt_Far_continuous_weight_factor
import Theorems.hex_86.hex_a4.Thm_PositivityTheory_Rg_Sw_AbsSt_Far_hLoc_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.FarK
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Far
variable {m n : ℕ} {ε : Fin m → Bool} {c t : ℝ} {p q : ℕ} {e : ℤ} {sL : PX m n →ₗ[ℂ] (GR n → ℂ)}
  {ρ : GR n → PX m n →ₗ[ℂ] PX m n}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] {Pp Γ : Subgroup G} {ι : GR n →* G} {s₀ : ℂ} {Ht : G → ℝ≥0}
  {sec I : PX m n →ₗ[ℂ] (G → ℂ)}
namespace PositivityTheory.Rg.Sw.AbsSt.FarK
theorem _root_.solution (hD : CayleyBlocksInvertible) (hL : LocData ε c t p q e sL ρ) (hG : GlobCore ε c sL ρ G Pp Γ ι s₀ Ht sec I)
    (z : ℂ) (b : GR n) (x : G) : Continuous fun k : KR n => hz Ht sec s₀ z 1 (x * ι ((k : GR n) * b)) := by
  obtain ⟨x₀, y, S, r, hr, rfl, h⟩ := hG.split x
  have hfun : (fun k : KR n => hz Ht sec s₀ z 1 (x₀ * ι y * ι ((k : GR n) * b))) =
      fun k : KR n => ((r * hLoc (y * (k : GR n) * b) : ℝ) : ℂ) ^ (z - s₀) * (S * F0 p q e (y * (k : GR n) * b)) := by
    funext k
    unfold hz
    rw [split_mul, ← mul_assoc y (k : GR n) b, (h _).1, (h _).2 1, hL.vac]
  rw [hfun]
  have hc : Continuous fun k : KR n => y * (k : GR n) * b :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  refine Continuous.mul ?_ (continuous_const.mul ((continuous_weight_factor hD p q e).comp hc))
  refine Continuous.cpow ?_ continuous_const (fun k => ?_)
  · exact Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_hLoc hD).comp hc))
  · exact Complex.ofReal_mem_slitPlane.mpr (mul_pos hr (hLoc_pos hD _))
end PositivityTheory.Rg.Sw.AbsSt.FarK
