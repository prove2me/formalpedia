-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.BaseEtale.exists_good_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:16:14.75368+00:00
-- url     : https://prove2.me/submissions/b76ad6d0-c036-4608-8b22-f4668f903a7e

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_27.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventh
import Theorems.hex_79.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_exists_analytic_root
import Theorems.hex_4b.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_exists_sep_poly
import Theorems.hex_41.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_isMultiHomog_finset_prod
import Theorems.hex_67.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_ev_ne_zero_of_orbit
import Theorems.hex_82.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_fr_orbit
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_simple_root_value
import Theorems.hex_bf.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_exists_isRep
import Theorems.hex_d9.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_polyVal_of_rep
import Theorems.hex_bc.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_ev_den
import Theorems.hex_8d.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_analyticAt_ev
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_8c.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_zero_4d4e53901f14
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
  {κ : K → K'} {v : (Σ k, ι k) → (Σ k, ι' k)}
namespace GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
theorem _root_.solution [CharZero Ω] (hv : IsBlockMap κ v) (x' : (Σ k, ι' k) → Ω)
    (hle : blockFnField (x' ∘ v) ≤ blockFnField x')
    (hpos : 0 < (blockFnField (x' ∘ v)).relfinrank (blockFnField x')) {t : Ω} (ht : t ∈ blockFnField x') :
    ∃ (E : MRing ι) (a : K → ℕ), IsMultiHomog E a ∧ aeval (x' ∘ v) E ≠ 0 ∧
      ∀ b' ∈ mcPts (mCoordIdeal x'), ∀ wb, SameOrbit wb (b' ∘ v) → ev E wb ≠ 0 → ∀ τ₀, IsValueAt x' t b' τ₀ →
        ∃ (U : Set ((Σ k, ι k) → ℂ)) (ε : ℝ) (r : ((Σ k, ι k) → ℂ) → ℂ), IsOpen U ∧ wb ∈ U ∧ 0 < ε ∧
          AnalyticOnNhd ℂ r U ∧ ∀ b'' ∈ mcPts (mCoordIdeal x'), ∀ w' ∈ U, SameOrbit w' (b'' ∘ v) →
            ∀ τ, IsValueAt x' t b'' τ → ‖τ - τ₀‖ < ε → τ = r w' := by
  obtain ⟨μ, A, B, hμ, hA, hB, hid, hroot⟩ := exists_sep_poly hle hpos ht
  obtain ⟨n₁, d₁, g₁, h₁, r₁⟩ := exists_isRep _ hμ
  obtain ⟨n₂, d₂, g₂, h₂, r₂⟩ := exists_isRep _ hA
  obtain ⟨n₃, d₃, g₃, h₃, r₃⟩ := exists_isRep _ hB
  have m₁ := isMultiHomog_finset_prod (Finset.range n₁) h₁ d₁ fun e _ => (r₁.2 e).2.1
  have m₂ := isMultiHomog_finset_prod (Finset.range n₂) h₂ d₂ fun e _ => (r₂.2 e).2.1
  have m₃ := isMultiHomog_finset_prod (Finset.range n₃) h₃ d₃ fun e _ => (r₃.2 e).2.1
  have mE := isMultiHomog_mul (isMultiHomog_mul m₁ m₂) m₃
  refine ⟨_, _, mE, ?_, ?_⟩
  · simp only [map_mul, map_prod]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun e _ => (r₁.2 e).2.2.1)
      (Finset.prod_ne_zero_iff.2 fun e _ => (r₂.2 e).2.2.1)) (Finset.prod_ne_zero_iff.2 fun e _ => (r₃.2 e).2.2.1)
  intro b' hb' wb ho hE τ₀ hτ₀
  have hE' := ev_ne_zero_of_orbit mE ho hE
  have split : ∀ {f₁ f₂ f₃ : MRing ι} {w : (Σ k, ι k) → ℂ}, ev (f₁ * f₂ * f₃) w ≠ 0 →
      ev f₁ w ≠ 0 ∧ ev f₂ w ≠ 0 ∧ ev f₃ w ≠ 0 := fun {f₁ f₂ f₃ w} h => by
    have h' : ev f₁ w * ev f₂ w * ev f₃ w ≠ 0 := by simpa [ev] using h
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h'), right_ne_zero_of_mul (left_ne_zero_of_mul h'),
      right_ne_zero_of_mul h'⟩
  obtain ⟨e₁, e₂, e₃⟩ := split hE'
  have p₁ := polyVal_of_rep hv x' r₁ (ev_den e₁)
  have p₂ := polyVal_of_rep hv x' r₂ (ev_den e₂)
  have p₃ := polyVal_of_rep hv x' r₃ (ev_den e₃)
  obtain ⟨k₀, k₁⟩ := simple_root_value hb' p₁ p₂ p₃ hid hτ₀ hroot
  have orb : ∀ {w w' : (Σ k, ι k) → ℂ}, SameOrbit w w' → valPoly n₁ g₁ h₁ w = valPoly n₁ g₁ h₁ w' :=
    fun ho => Finset.sum_congr rfl fun e _ => by rw [fr_orbit (r₁.2 e).1 (r₁.2 e).2.1 ho]
  rw [← orb ho] at k₀ k₁
  have hw₁ := (split hE).1
  obtain ⟨U, ε, r, hU, hw, hε, han, huniq⟩ := exists_analytic_root (fun e w => fr (g₁ e) (h₁ e) w) n₁ wb τ₀
    (fun e he => (analyticAt_ev _ wb).div (analyticAt_ev _ wb) (ev_den hw₁ e he)) k₀ k₁
  refine ⟨U ∩ {w | ev (∏ e ∈ Finset.range n₁, h₁ e) w ≠ 0}, ε, r,
    hU.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const), ⟨hw, hw₁⟩, hε,
    han.mono Set.inter_subset_left, ?_⟩
  intro b'' hb'' w' hw' ho' τ hτ hlt
  have p := polyVal_of_rep hv x' r₁ (ev_den (ev_ne_zero_of_orbit m₁ ho' hw'.2))
  have h0 := p.eval hτ
  rw [hroot] at h0
  have h1 := isValueAt_zero hb'' h0
  rw [← orb ho'] at h1
  exact huniq w' hw'.1 τ hlt h1
end GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
