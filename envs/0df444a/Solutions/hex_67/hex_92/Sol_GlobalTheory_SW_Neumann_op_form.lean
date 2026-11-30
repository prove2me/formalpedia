-- Prove2me | solution 1 for GlobalTheory.SW.Neumann.op_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:58:23.674384+00:00
-- url     : https://prove2.me/submissions/503470c4-a3aa-4209-bff5-7ebd8c091ffd

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsOpenFrames
import Theorems.hex_ba.hex_82.Thm_GlobalTheory_SW_Neumann_diffOn_tsum
import Theorems.hex_1a.hex_ad.Thm_GlobalTheory_SW_Neumann_isOpen_frames
import Theorems.hex_eb.hex_e4.Thm_GlobalTheory_SW_Neumann_fac_pos
import Theorems.hex_30.hex_b5.Thm_GlobalTheory_SW_Neumann_fac_cont
import Theorems.hex_a0.hex_c8.Thm_GlobalTheory_SW_Neumann_pnorm_le_iff
import Theorems.hex_76.hex_09.Thm_GlobalTheory_SW_Neumann_op_bound
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical Topology
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Neumann
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
variable {X} {Δ : Subgroup (GL (Fin r) E)} {𝓛 : Set (Lt E r)} {μ : GL (Fin r) E → Lt E r → ℂ}
  {la : Wt X.Ψ r} {C : Lt E r → Lt E r → ℂ} {a θ : ℝ}
namespace GlobalTheory.SW.Neumann
theorem _root_.solution (ha : 0 < a)
    (hμ : ∀ γ ∈ Δ, ∀ L ∈ 𝓛, mapL γ L ∈ 𝓛 ∧ ‖μ γ L‖ = 1)
    (hC : ∀ L ∈ 𝓛, Summable (fun L' : {L' // L' ∈ 𝓛 ∧ L' ≠ L} => ‖C L L'.1‖) ∧
      ∑' L' : {L' // L' ∈ 𝓛 ∧ L' ≠ L}, ‖C L L'.1‖ ≤ θ * a)
    (hinv : ∀ γ ∈ Δ, ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛,
      C (mapL γ L) (mapL γ L') * μ γ L * conj (μ γ L') = C L L')
    {G : Lt E r → Frame X.Ψ r → ℂ} (hG : IsForm X Δ 𝓛 μ la G) :
    IsForm X Δ 𝓛 μ la (op X 𝓛 C a G) := by
  obtain ⟨B, hB⟩ := hG.bdd
  have hB' : ∀ L ∈ 𝓛, ∀ x ∈ X.dom, ‖G L x‖ ≤ max B 0 * (fac X la x)⁻¹ := fun L hL x hx =>
    (pnorm_le_iff X la _ hx _).1 ((hB L hL x hx).trans (le_max_left _ _))
  refine ⟨fun L hL => ?_, fun L hL x hx b hb => ?_, fun γ hγ L hL x hx => ?_,
    θ * max B 0, fun L hL x hx => ?_⟩
  · refine DifferentiableOn.const_mul (diffOn_tsum (isOpen_frames X) (fac_cont X la)
      (fun L' => (hG.hol _ L'.2.1).const_mul _) ((hC L hL).1.mul_right (max B 0))
      (fun L' => mul_nonneg (norm_nonneg _) (le_max_right _ _)) fun L' x hx => ?_) _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB' _ L'.2.1 x hx) (norm_nonneg _)
  · unfold op
    rw [mul_left_comm, ← tsum_mul_left (a := bchar la b)]
    congr 1
    refine tsum_congr fun L' => ?_
    rw [hG.bor _ L'.2.1 x hx b hb]; ring
  · have he : ∀ L', (L' ∈ 𝓛 ∧ L' ≠ L) ↔ (mapE γ L' ∈ 𝓛 ∧ mapE γ L' ≠ mapL γ L) := by
      intro L'
      refine and_congr ⟨fun h => (hμ γ hγ L' h).1, fun h => ?_⟩ (mapE γ).injective.ne_iff.symm
      have := (hμ γ⁻¹ (Δ.inv_mem hγ) _ h).1
      rwa [show mapL γ⁻¹ (mapE γ L') = L' from (mapE γ).left_inv L'] at this
    unfold op
    rw [mul_left_comm, ← tsum_mul_left (a := (μ γ L)⁻¹),
      ← ((mapE γ).subtypeEquiv he).tsum_eq]
    congr 1
    refine tsum_congr fun L' => ?_
    change C (mapL γ L) (mapL γ L'.1) * G (mapL γ L'.1) (lact γ x) = _
    rw [hG.aut γ hγ _ L'.2.1 x hx, ← hinv γ hγ L hL _ L'.2.1,
      ← Complex.inv_eq_conj (hμ γ hγ _ L'.2.1).2]
    have h0 : μ γ L ≠ 0 := norm_ne_zero_iff.1 (by rw [(hμ γ hγ L hL).2]; exact one_ne_zero)
    field_simp
  · rw [pnorm_le_iff X la _ hx, mul_assoc]
    exact op_bound ha hC (mul_nonneg (le_max_right _ _) (inv_pos.2 (fac_pos X la hx)).le)
      (fun L hL => hB' L hL x hx) hL
end GlobalTheory.SW.Neumann
