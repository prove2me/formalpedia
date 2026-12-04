-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.gaussNorm_le_one_of_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:06:11.201334+00:00
-- url     : https://prove2.me/submissions/adf1f8c9-0ff1-4e16-84b3-2efbd1f3ff4f

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Theorems.hex_58.hex_58.Thm_GroundTheory_PAdicHodge_Robba_eventually_mem_Ioo
import Theorems.hex_22.hex_9e.Thm_GroundTheory_PAdicHodge_Robba_exists_gaussNorm_pow_le_family
import Theorems.hex_61.hex_0a.Thm_GroundTheory_PAdicHodge_Robba_gaussNorm_sum_le
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_40.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_tendsto
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_61.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_pos
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_2d.hex_74.Thm_GroundTheory_PAdicHodge_Robba_tendsto_gaussNorm_norm1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {ψ : Robba K →+* Robba K} {Q : ℕ} (hψ : IsGaussScaling ψ Q)
    (hQ : 0 < Q) {ι : Type*} [Fintype ι] {x : ι → Robba K} (hx : x ≠ 0)
    {B : Matrix ι ι (Robba K)} (hB : ∀ i j, B i j ∈ intBounded K) {l : Robba K}
    (hl : l ∈ bounded K) (h : ∀ i, l * x i = ∑ j, B i j * ψ (x j)) : norm1 l ≤ 1 := by
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 hx
  have hne : Nonempty ι := ⟨i₁⟩
  obtain ⟨n₀, hn₀⟩ := exists_gaussNorm_pow_le_family x hQ
  have hzpow : Tendsto (fun ρ : ℝ => ρ ^ (((Q : ℤ) - 1) * n₀)) (𝓝[<] 1) (𝓝 1) := by
    have := ((continuousAt_zpow₀ (1 : ℝ) (((Q : ℤ) - 1) * n₀) (Or.inl one_ne_zero)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa using this
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hBε : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ i j, gaussNorm (B i j).coeff ρ < 1 + ε :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (tendsto_gaussNorm_norm1 (hB i j).1).eventually_lt_const (by linarith [(hB i j).2])
  have hbound : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), gaussNorm l.coeff ρ ≤ (1 + ε) * ρ ^ (((Q : ℤ) - 1) * n₀) := by
    filter_upwards [hn₀, hBε, eventually_mem_Ioo, eventually_all.2 fun i => (x i).eventually_convergesAt,
      eventually_all.2 fun i => eventually_all.2 fun j => (B i j).eventually_convergesAt,
      l.eventually_convergesAt, eventually_all.2 fun j => (ψ (x j)).eventually_convergesAt,
      eventually_all.2 fun j => hψ (x j)] with ρ h1 h2 hρ cx cB cl cψ hψρ
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => gaussNorm (x i).coeff ρ
    set X := gaussNorm (x i₀).coeff ρ
    have hx1 : (x i₁).coeff ≠ 0 := fun h0 => hi₁ (Robba.ext h0)
    have hX : 0 < X := lt_of_lt_of_le (gaussNorm_pos hρ.1 (cx i₁) hx1) (hi₀ i₁)
    have hz : 0 ≤ ρ ^ (((Q : ℤ) - 1) * n₀) := by have := hρ.1; positivity
    have key := gaussNorm_sum_le Finset.univ (fun j => B i₀ j * ψ (x j)) hρ.1
      (C := (1 + ε) * ρ ^ (((Q : ℤ) - 1) * n₀) * X) (by positivity)
      (fun j _ => convergesAt_mul hρ.1 (cB i₀ j) (cψ j)) (fun j _ => by
        rw [gaussNorm_mul hρ.1 (cB i₀ j) (cψ j), hψρ j]
        calc gaussNorm (B i₀ j).coeff ρ * gaussNorm (x j).coeff (ρ ^ Q)
            ≤ (1 + ε) * (ρ ^ (((Q : ℤ) - 1) * n₀) * gaussNorm (x j).coeff ρ) :=
              mul_le_mul (h2 i₀ j).le (h1 j) (gaussNorm_nonneg (by have := hρ.1; positivity))
                (by linarith)
          _ ≤ (1 + ε) * (ρ ^ (((Q : ℤ) - 1) * n₀) * X) := by gcongr; exact hi₀ j
          _ = _ := by ring)
    rw [← h i₀, gaussNorm_mul hρ.1 cl (cx i₀)] at key
    have := key.2
    rw [mul_le_mul_iff_left₀ hX] at this
    exact this
  have hlim := hzpow.const_mul (1 + ε)
  rw [mul_one] at hlim
  exact le_of_tendsto_of_tendsto (tendsto_gaussNorm_norm1 hl) hlim hbound
end GroundTheory.PAdicHodge.Robba
