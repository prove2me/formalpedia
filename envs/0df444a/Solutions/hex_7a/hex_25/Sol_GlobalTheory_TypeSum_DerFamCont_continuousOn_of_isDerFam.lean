-- Prove2me | solution 1 for GlobalTheory.TypeSum.DerFamCont.continuousOn_of_isDerFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:34.863737+00:00
-- url     : https://prove2.me/submissions/032c6b15-c0af-4e84-9965-0393b2f605c2

import Mathlib
import Definitions.hex_cc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotMemOfMulExp
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOne
import Definitions.hex_8b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOnRightDerivativeFamilyModerateGrowth
import Theorems.hex_fe.hex_eb.Thm_GlobalTheory_TypeSum_DerFamCont_exists_chart_UJ
import Theorems.hex_e4.hex_a8.Thm_GlobalTheory_TypeSum_DerFamCont_tendsto_prod
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_5d.hex_c2.Thm_GlobalTheory_TypeSum_inv_mem_UJ
import Theorems.hex_ce.hex_63.Thm_GlobalTheory_TypeSum_inv_mul_UJ
import Theorems.hex_7b.hex_c1.Thm_GlobalTheory_TypeSum_mul_inv_UJ
import Theorems.hex_e2.hex_8d.Thm_GlobalTheory_TypeSum_mul_mem_UJ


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
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.DerFamCont
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.TypeSum.DerFamCont
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (N : ℕ) (F : List (Mx n) → Mx n → ℂ),
    IsDerFam ε F → FamGrowth ε N F →
    ∀ l : List (Mx n), (∀ Y ∈ l, Y ∈ lieSet ε) → ContinuousOn (F l) (UJset ε) := by
  intro n ε N F hF hG l hl g₀ hg₀
  obtain ⟨d, Y, Ψ, hY, hΨ, hE⟩ := exists_chart_UJ ε
  have ht : Tendsto (fun g => g₀⁻¹ * g) (𝓝[UJset ε] g₀) (𝓝 1) := by
    have := ((continuous_const (y := g₀⁻¹)).matrix_mul continuous_id).tendsto g₀
    rw [id, inv_mul_UJ hg₀] at this
    exact this.mono_left nhdsWithin_le_nhds
  have key := tendsto_prod (ε := ε) (f := F l) (L := 𝓝[UJset ε] g₀) (g₀ := g₀) (c := F l g₀) (N := N)
    (fun X hX => by
      obtain ⟨C, hC⟩ := hG (X :: l) (List.forall_mem_cons.2 ⟨hX, hl⟩)
      exact ⟨F (X :: l), C, hF l hl X hX, hC⟩)
    d Y (fun g => Ψ (g₀⁻¹ * g)) (fun _ => g₀) hY (fun i => tendsto_pi_nhds.1 (hΨ.comp ht) i) (fun _ => hg₀)
    tendsto_const_nhds tendsto_const_nhds
  refine key.congr' ?_
  filter_upwards [ht.eventually hE, self_mem_nhdsWithin] with g q hg
  rw [q (mul_mem_UJ (inv_mem_UJ hg₀) hg), ← Matrix.mul_assoc, mul_inv_UJ hg₀, Matrix.one_mul]
end GlobalTheory.TypeSum.DerFamCont
