-- Prove2me | solution 1 for PositivityTheory.CW.SlopeLimitConstant.tendsto_pi_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:59:32.316244+00:00
-- url     : https://prove2.me/submissions/904da1d8-06fa-438b-8f83-fd8cc0ad0888

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_19.hex_e2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_TendstoPiZero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_d2.hex_98.Thm_GlobalTheory_TypeSum_continuous_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped Topology
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.SlopeLimitConstant
variable {n : ℕ}
namespace PositivityTheory.CW.SlopeLimitConstant
theorem _root_.solution {ε : Fin n → Bool} {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] {p : ℕ → Seminorm ℂ E} {π dπ : Mx n → (E →L[ℂ] E)} (hπ : IsSmoothModRep ε p π dπ)
    {ι : Type} {l : Filter ι} {v : ι → E} (hv : Tendsto v l (𝓝 0)) {g : ι → Mx n} {g₀ : Mx n}
    (hg : ∀ x, g x ∈ UJset ε) (hg₀ : Tendsto g l (𝓝 g₀)) : Tendsto (fun x => π (g x) (v x)) l (𝓝 0) := by
  rw [hπ.withSeminorms.tendsto_nhds _ 0]
  intro i δ hδ
  obtain ⟨q, N, hq, hb⟩ := hπ.growth i
  have h1 : Tendsto (fun x => (1 + hs (g x)) ^ N * q (v x)) l (𝓝 ((1 + hs g₀) ^ N * 0)) := by
    refine Tendsto.mul ?_ ?_
    · exact ((tendsto_const_nhds.add ((continuous_hs).tendsto g₀ |>.comp hg₀)).pow N)
    · have := (hq.tendsto 0).comp hv
      rw [map_zero] at this
      exact this
  rw [mul_zero] at h1
  filter_upwards [(tendsto_order.1 h1).2 δ hδ] with x hx
  rw [sub_zero]
  exact lt_of_le_of_lt (hb (g x) (hg x) (v x)) hx
end PositivityTheory.CW.SlopeLimitConstant
