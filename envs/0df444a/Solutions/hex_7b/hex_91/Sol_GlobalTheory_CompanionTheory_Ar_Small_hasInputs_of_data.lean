-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.hasInputs_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:57:59.214399+00:00
-- url     : https://prove2.me/submissions/e4ef5d7d-1249-4ad3-9b34-ace592f4d56f

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_38.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CombLineHEqExp
import Theorems.hex_39.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Small_coef_sub_smul
import Theorems.hex_c9.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Small_combLine_line_a
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Small_FinBounds_mul_nat
import Theorems.hex_a9.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_Small_combLine_h_eq_exp
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small
namespace GlobalTheory.CompanionTheory.Ar.Small
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] (N : ℕ) (R : RootModel Ψ N) (Λ : ℝ) (G : GenModel R Λ) (lam nu : Wt Ψ N) (n' n₀ : Option (Ψ × Fin N) → ℤ) (q₀ μ k : ℕ) (a₁ aτ aσ : R.K → ℤ) (τ σ ε : R.Ω) (u : MRing R.ι) (S : Finset ℕ) (e a b c : ℕ → ℝ) (A P R₀ cinf cc C s₀ : ℝ) (κ : (G.F →+* ℂ) → ℝ) (h₁ h' hτ hσ ρ : ((Σ k, R.ι k) → ℂ) → ℝ), 0 < q₀ → 0 < μ → (∀ j, (n' j : ℝ) = R.coef lam 0 j) → (∀ j, (n₀ j : ℝ) = q₀ * R.coef nu (-1) j) → (∀ x, ((8 * μ : ℕ) : ℤ) * a₁ x = ((8 * μ : ℕ) : ℤ) * (combLine (R.line 1) n').a x + ((3 * μ : ℕ) : ℤ) * aτ x + k * aσ x) → τ ≠ 0 → σ ≠ 0 → ε ≠ 0 → ε ∈ chartLatNm R.y (combLine (R.line 1) n₀).a 1 → IsFormOff (mCoordIdeal R.y) u → (∀ p ∈ S, p.Prime) → (∀ p, 0 ≤ c p) → (∀ p, p ∉ S → c p = 0) → (∀ p : ℕ, p.Prime → (((8 * μ : ℕ) : ℝ) * (e p + a p) + k * b p) * Real.log p ≤ ((8 * μ : ℕ) : ℝ) * c p) → (∀ (p : ℕ) [Fact p.Prime], FinBounds R.y G.w a₁ (combLine (R.line 1) n').a aτ aσ τ σ (8 * μ) (3 * μ) k u p (e p) (a p) (b p)) → (∀ sg, κ (NumberField.ComplexEmbedding.conjugate sg) = κ sg) → (∀ sg : G.F →+* ℂ, ∀ z ∈ mcPts (mCoordIdeal R.y), LiesOver R.y sg z → aeval z u ≠ 0 → 0 < h₁ z ∧ 0 < h' z ∧ 0 < hτ z ∧ 0 < hσ z ∧ h₁ z ^ (8 * μ) = h' z ^ (8 * μ) * hτ z ^ (3 * μ) * hσ z ^ k ∧ (∀ v : G.I → ℂ, (∀ i, HasVal R.y a₁ (G.w i) z (v i)) → v ≠ 0 ∧ Real.exp (-(A + 3 * ρ z) / 2) * h₁ z ≤ G.L.h fun x => v x.2) ∧ ValLe R.y aτ τ z (Real.exp (4 * (2 * P - ρ z) + R₀) * hτ z) ∧ ValLe R.y aσ σ z (Real.exp (κ sg) * hσ z)) → 0 ≤ C → 0 < s₀ → (∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ z ∈ mcPts (mCoordIdeal R.y), aeval z u ≠ 0 → ∀ x : ℂ, HasVal R.y (combLine (R.line 1) n₀).a ε z x → x ≠ 0 → s / q₀ * Real.log ‖x‖ + R.weight (scale s) (lam - s • nu) s z ≤ C * s + Real.log (h' z)) → ((8 * μ : ℕ) : ℝ) * (A / 2 + 3 * P) + ((3 * μ : ℕ) : ℝ) * R₀ + k * embMean κ ≤ ((8 * μ : ℕ) : ℝ) * cinf → ∑ p ∈ S, c p + cinf ≤ cc → G.HasInputs (fun s => lam - s • nu) cc := by
  intro Ψ _ N R Λ G lam nu n' n₀ q₀ μ k a₁ aτ aσ τ σ ε u S e a b c A P R₀ cinf cc C s₀ κ h₁ h' hτ hσ ρ
    hq₀ hμ hn' hn₀ hdeg hτ0 hσ0 hε0 hεint hu hS hc0 hcS hcge hfin hκ harch hC hs₀ hmain hcinf hcc
  have hq₀' : (0:ℝ) < q₀ := by exact_mod_cast hq₀
  have hμ' : (0:ℝ) < μ := by exact_mod_cast hμ
  have h8μ : (0:ℝ) < 8 * μ := by linarith
  obtain ⟨N₀, hN₀, hN₀1⟩ : ∃ N₀ : ℕ, (q₀:ℝ) / (8 * μ) / s₀ < N₀ ∧ 1 ≤ N₀ :=
    ⟨⌈(q₀:ℝ) / (8 * μ) / s₀⌉₊ + 1, by push_cast; linarith [Nat.le_ceil ((q₀:ℝ) / (8 * μ) / s₀)], by omega⟩
  refine ⟨C, hC, fun n => (q₀:ℝ) / (8 * μ) / ((n + N₀ : ℕ) : ℝ), ?_, ?_, ?_⟩
  · intro n
    have hpos : (0:ℝ) < ((n + N₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + N₀)
    exact div_pos (div_pos hq₀' h8μ) hpos
  · exact (tendsto_const_div_atTop_nhds_zero_nat ((q₀:ℝ) / (8 * μ))).comp (tendsto_add_atTop_nat N₀)
  intro n
  dsimp only
  have htN : N₀ ≤ n + N₀ := by omega
  generalize n + N₀ = t at htN ⊢
  have ht' : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht0 : (0:ℝ) ≤ t := ht'.le
  have hspos : 0 < (q₀:ℝ) / (8 * μ) / t := div_pos (div_pos hq₀' h8μ) ht'
  have hsle : (q₀:ℝ) / (8 * μ) / t ≤ s₀ := by
    rw [div_le_iff₀ ht']
    have h1 : (q₀:ℝ) / (8 * μ) / s₀ < t := lt_of_lt_of_le hN₀ (by exact_mod_cast htN)
    have h2 := (div_lt_iff₀ hs₀).mp h1
    linarith
  have hqs : ((8 * μ * t : ℕ) : ℝ) * ((q₀:ℝ) / (8 * μ) / t) = q₀ := by
    have hμne : (μ:ℝ) ≠ 0 := hμ'.ne'
    have htne : (t:ℝ) ≠ 0 := ht'.ne'
    push_cast
    field_simp
  have hm : ∀ j, ((((8 * μ * t : ℕ) : ℤ) * n' j - n₀ j : ℤ) : ℝ) =
      ((8 * μ * t : ℕ) : ℝ) * R.coef (lam - ((q₀:ℝ) / (8 * μ) / t) • nu) ((q₀:ℝ) / (8 * μ) / t) j := by
    intro j
    rw [coef_sub_smul, ← hn' j]
    have h0 := hn₀ j
    have hqs' := hqs
    push_cast at h0 hqs' ⊢
    linear_combination (-1:ℝ) * h0 + R.coef nu (-1) j * hqs'
  refine ⟨8 * μ * t, fun j => ((8 * μ * t : ℕ) : ℤ) * n' j - n₀ j,
    Nat.mul_pos (Nat.mul_pos (by norm_num) hμ) (by omega), hm, ⟨?_⟩⟩
  refine GlobalTheory.CompanionTheory.Ar.Small.SectionInputs.mk a₁ (combLine (R.line 1) n').a aτ aσ (combLine (R.line 1) n₀).a τ σ ε
    (3 * μ * t) (k * t) 1 u S e a b c A P R₀ κ cinf G.L_deg ?_ ?_ (by ring) hτ0 hσ0 hε0 hεint hu hS hc0 hcS ?_
    ?_ hκ ?_ ?_ hcc
  · intro x
    have h0 := hdeg x
    push_cast at h0 ⊢
    linear_combination (t:ℤ) * h0
  · intro x
    rw [combLine_line_a R 1 n' x, combLine_line_a R 1 n₀ x, combLine_line_a R _ _ x,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    push_cast
    ring
  · intro p hp
    calc _ = (t:ℝ) * ((((8 * μ : ℕ) : ℝ) * (e p + a p) + k * b p) * Real.log p) := by push_cast; ring
      _ ≤ (t:ℝ) * (((8 * μ : ℕ) : ℝ) * c p) := mul_le_mul_of_nonneg_left (hcge p hp) ht0
      _ = _ := by push_cast; ring
  · intro p _
    exact (hfin p).mul_nat t
  · intro sg
    unfold GlobalTheory.CompanionTheory.Ar.Small.ArchBounds
    intro z hz hlies hu'
    obtain ⟨p1, p2, p3, p4, hpow, hv, hτv, hσv⟩ := harch sg z hz hlies hu'
    refine ⟨h₁ z, h' z, hτ z, hσ z, ρ z, p1, p2, p3, p4, ?_, hv, hτv, hσv, ?_⟩
    · rw [pow_mul (h₁ z) (8 * μ) t, pow_mul (h' z) (8 * μ) t, pow_mul (hτ z) (3 * μ) t, pow_mul (hσ z) k t,
        hpow, mul_pow, mul_pow]
    · intro x hx
      by_cases hx0 : x = 0
      · rw [hx0, norm_zero, pow_one, zero_mul]
        positivity
      · have hM := combLine_h_eq_exp R (scale ((q₀:ℝ) / (8 * μ) / t)) (lam - ((q₀:ℝ) / (8 * μ) / t) • nu)
          ((q₀:ℝ) / (8 * μ) / t) (8 * μ * t) _ hm z hz.1
        have hmn := hmain _ hspos hsle z hz hu' x hx hx0
        have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hq0 : (0:ℝ) ≤ ((8 * μ * t : ℕ) : ℝ) := Nat.cast_nonneg _
        have hq1 : ((8 * μ * t : ℕ) : ℝ) * ((q₀:ℝ) / (8 * μ) / t / q₀) = 1 := by
          rw [← mul_div_assoc, hqs, div_self hq₀'.ne']
        have key := mul_le_mul_of_nonneg_left hmn hq0
        rw [mul_add, ← mul_assoc, hq1, one_mul, mul_add] at key
        have hexp : Real.exp (((8 * μ * t : ℕ) : ℝ) * Real.log (h' z)) = h' z ^ (8 * μ * t) := by
          rw [Real.exp_nat_mul, Real.exp_log p2]
        rw [hM, pow_one, ← hexp, ← Real.exp_add, ← Real.exp_log hxpos, ← Real.exp_add]
        exact Real.exp_le_exp.mpr key
  · calc _ = (t:ℝ) * (((8 * μ : ℕ) : ℝ) * (A / 2 + 3 * P) + ((3 * μ : ℕ) : ℝ) * R₀ + k * embMean κ) := by
          push_cast; ring
      _ ≤ (t:ℝ) * (((8 * μ : ℕ) : ℝ) * cinf) := mul_le_mul_of_nonneg_left hcinf ht0
      _ = _ := by push_cast; ring
end GlobalTheory.CompanionTheory.Ar.Small
