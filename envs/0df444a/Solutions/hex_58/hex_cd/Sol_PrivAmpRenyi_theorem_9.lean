-- Prove2me | solution 1 for PrivAmpRenyi.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @mischa-thisness
-- created : 2026-12-16T08:40:28.701232+00:00
-- url     : https://prove2.me/submissions/9cc884aa-9f0c-40e3-8489-fc3c8d732b6c

import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_81.hex_3d.Def_PrivAmpRenyi_Basic
import Definitions.hex_a8.hex_55.Def_PrivAmpRenyi_SandwichedRenyi
import Definitions.hex_56.hex_b3.Def_PrivAmpRenyi_Channels
import Definitions.hex_15.hex_9e.Def_PrivAmpRenyi_Randomizing
import Theorems.hex_90.hex_ea.Thm_PrivAmpRenyi_theorem_8

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace SolTheorem9

lemma tensorId_sub {A C E : Type*} (N₁ N₂ : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)
    (X : Matrix (A × E) (A × E) ℂ) :
    PrivAmpRenyi.tensorId (N₁ - N₂) X =
      PrivAmpRenyi.tensorId N₁ X - PrivAmpRenyi.tensorId N₂ X := by
  ext ⟨c₁, e₁⟩ ⟨c₂, e₂⟩
  rfl

end SolTheorem9

theorem solution {A E' C : Type} [Fintype A] [DecidableEq A] [Fintype E'] [DecidableEq E']
    [Fintype C] [DecidableEq C] {H : Type*} (p : PMF H) (hash : H → A → C)
    (n m : ℕ) (R : ℝ) (hC : Fintype.card C = 2 ^ m) (hm : (m : ℝ) = n * R)
    (hrand : PrivAmpRenyi.IsRandomizingCQ E' p hash 1)
    (ρ : Matrix (A × E') (A × E') ℂ) (hρ : PrivAmpRenyi.IsDensity ρ) (hcq : PrivAmpRenyi.IsCQ ρ)
    (q f V : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (h15 : ∀ α : ℝ, 1 < α → α ≤ 2 →
      ((n * f - n * ((α - 1) / 4) * V ^ 2 - α / (α - 1) * Real.logb 2 (1 / q) : ℝ) : EReal) ≤
        PrivAmpRenyi.condRenyiOpt α ρ)
    (hfR : 0 < f - R) (hfRV : f - R ≤ V ^ 2 / 2) :
    ENNReal.ofReal q *
        ∑' h, p h * ENNReal.ofReal (WHMultiplicativity.schattenNorm 1
          (PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel (hash h)) ρ -
            ((((2 : ℂ) ^ m)⁻¹ • (1 : Matrix C C ℂ)) ⊗ₖ PrivAmpRenyi.partialTraceA ρ))) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2)))) := by
  have _ := hq1
  have hVsq_pos : 0 < V ^ 2 := by linarith
  have hV_ne : V ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hVsq_pos
    exact lt_irrefl 0 hVsq_pos
  let α : ℝ := 1 + 2 * (f - R) / V ^ 2
  have hαm1 : α - 1 = 2 * (f - R) / V ^ 2 := by simp only [α]; ring
  have hα1 : 1 < α := by
    have : 0 < 2 * (f - R) / V ^ 2 := div_pos (by linarith) hVsq_pos
    linarith
  have hα2 : α ≤ 2 := by
    have : 2 * (f - R) / V ^ 2 ≤ 1 := (div_le_one hVsq_pos).mpr (by linarith)
    linarith
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hdiff_eq : ∀ h, PrivAmpRenyi.tensorId (PrivAmpRenyi.hashChannel (hash h)) ρ -
        ((((2 : ℂ) ^ m)⁻¹ • (1 : Matrix C C ℂ)) ⊗ₖ PrivAmpRenyi.partialTraceA ρ) =
      PrivAmpRenyi.tensorId
        (PrivAmpRenyi.hashChannel (hash h) - PrivAmpRenyi.unifChannel A C) ρ := fun h => by
    rw [SolTheorem9.tensorId_sub]
    congr 1
    ext ⟨c, e⟩ ⟨c', e'⟩
    change ((((2 : ℂ) ^ m)⁻¹ • (1 : Matrix C C ℂ)) ⊗ₖ PrivAmpRenyi.partialTraceA ρ)
        (c, e) (c', e') =
      (Matrix.trace (fun a a' => ρ (a, e) (a', e')) •
        (((Fintype.card C : ℂ))⁻¹ • (1 : Matrix C C ℂ))) c c'
    simp only [Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      PrivAmpRenyi.partialTraceA, Matrix.trace, Matrix.diag, hC, Nat.cast_pow, Nat.cast_ofNat]
    ring
  simp_rw [hdiff_eq]
  set E_sum := ∑' h, p h * ENNReal.ofReal
    (WHMultiplicativity.schattenNorm 1
      (PrivAmpRenyi.tensorId
        (PrivAmpRenyi.hashChannel (hash h) - PrivAmpRenyi.unifChannel A C) ρ))
  set L : ℝ := n * f - n * ((α - 1) / 4) * V ^ 2 - α / (α - 1) * Real.logb 2 (1 / q)
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal q * E_sum ≤
        ENNReal.ofReal (2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) *
          (2 : ℝ) ^ (((α - 1) / α) * ε)) := fun ε hε => by
    have hlt : ((L - ε : ℝ) : EReal) < PrivAmpRenyi.condRenyiOpt α ρ :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by dsimp only [L]; linarith)) (h15 α hα1 hα2)
    obtain ⟨σ, hσ_lt⟩ := lt_iSup_iff.mp hlt
    have hnot_bot : PrivAmpRenyi.condRenyi α ρ σ.1 ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hσ_lt)
    have hsupp : PrivAmpRenyi.SupportedOn ρ ((1 : Matrix A A ℂ) ⊗ₖ σ.1) := by
      unfold PrivAmpRenyi.condRenyi at hnot_bot
      split_ifs at hnot_bot with hcond
      · rcases hcond with ⟨hlt1, _⟩ | hs
        · linarith
        · exact hs
      · exact absurd rfl hnot_bot
    have hcond_eq : PrivAmpRenyi.condRenyi α ρ σ.1 =
        ((PrivAmpRenyi.sandwichedEntropy α ρ σ.1 : ℝ) : EReal) := by
      unfold PrivAmpRenyi.condRenyi
      rw [if_pos (Or.inr hsupp)]
    rw [hcond_eq, EReal.coe_lt_coe_iff] at hσ_lt
    have h8 := (PrivAmpRenyi.theorem_8 p α hα1 hα2 1 zero_le_one ρ σ.1 hρ σ.2 hsupp).2
      hash hrand hcq
    rw [Real.one_rpow, mul_one] at h8
    have hlogC : Real.logb 2 (Fintype.card C : ℝ) = (n : ℝ) * R := by
      rw [hC, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one, hm]
    have h2_le : (2 : ℝ) ^ (2 / α - 1) ≤ 2 := by
      have hexp : 2 / α - 1 ≤ 1 := by
        have : 2 / α ≤ 2 := (div_le_iff₀ hα0).mpr (by linarith)
        linarith
      calc (2 : ℝ) ^ (2 / α - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 2 := Real.rpow_one 2
    have hexp_le : (α - 1) / α *
          (Real.logb 2 (Fintype.card C) - PrivAmpRenyi.sandwichedEntropy α ρ σ.1) ≤
        -(n * ((1 / 2) * ((f - R) / V) ^ 2)) + Real.logb 2 (1 / q) + ((α - 1) / α) * ε := by
      rw [hlogC]
      have h1 : (n : ℝ) * R - PrivAmpRenyi.sandwichedEntropy α ρ σ.1 ≤ (n : ℝ) * R - (L - ε) := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (sub_pos.mpr hα1).le hα0.le)
      have h3 : (α - 1) / α * ((n : ℝ) * R - (L - ε)) =
          -(n : ℝ) * ((1 / α) * ((f - R) / V) ^ 2) + Real.logb 2 (1 / q) + ((α - 1) / α) * ε := by
        simp only [L]
        have hαm1_ne : α - 1 ≠ 0 := (sub_pos.mpr hα1).ne'
        have hstep : (α - 1) / α * ((n : ℝ) * R - ((n : ℝ) * f - (n : ℝ) * ((α - 1) / 4) * V ^ 2 -
              α / (α - 1) * Real.logb 2 (1 / q) - ε)) =
            (n : ℝ) * ((α - 1) / α * (-(f - R) + ((α - 1) / 4) * V ^ 2)) +
              Real.logb 2 (1 / q) + ((α - 1) / α) * ε := by
          field_simp [hα0.ne', hαm1_ne]; ring
        rw [hstep, hαm1]
        have hcore : 2 * (f - R) / V ^ 2 / α * (-(f - R) + 2 * (f - R) / V ^ 2 / 4 * V ^ 2) =
            -((1 / α) * ((f - R) / V) ^ 2) := by
          field_simp [hα0.ne', hV_ne]; ring
        rw [hcore]; ring
      have h4 : (1 / 2 : ℝ) ≤ 1 / α := one_div_le_one_div_of_le hα0 hα2
      have h5 : -(n : ℝ) * ((1 / α) * ((f - R) / V) ^ 2) ≤
          -(n : ℝ) * ((1 / 2) * ((f - R) / V) ^ 2) := by
        have hnn : 0 ≤ (n : ℝ) * ((f - R) / V) ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
        nlinarith
      linarith
    have hq_inv : (2 : ℝ) ^ Real.logb 2 (1 / q) = 1 / q :=
      Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hq0)
    have hmul_q : q * ((2 : ℝ) ^ (2 / α - 1) *
        (2 : ℝ) ^ ((α - 1) / α *
          (Real.logb 2 (Fintype.card C) - PrivAmpRenyi.sandwichedEntropy α ρ σ.1))) ≤
        2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) * (2 : ℝ) ^ (((α - 1) / α) * ε) := by
      have hrpow_le : (2 : ℝ) ^ ((α - 1) / α *
            (Real.logb 2 (Fintype.card C) - PrivAmpRenyi.sandwichedEntropy α ρ σ.1)) ≤
          (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) * (1 / q) *
            (2 : ℝ) ^ (((α - 1) / α) * ε) := by
        calc (2 : ℝ) ^ ((α - 1) / α *
              (Real.logb 2 (Fintype.card C) - PrivAmpRenyi.sandwichedEntropy α ρ σ.1))
          _ ≤ (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2)) + Real.logb 2 (1 / q) +
                ((α - 1) / α) * ε) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) * (2 : ℝ) ^ Real.logb 2 (1 / q) *
                (2 : ℝ) ^ (((α - 1) / α) * ε) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
          _ = (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) * (1 / q) *
                (2 : ℝ) ^ (((α - 1) / α) * ε) := by rw [hq_inv]
      have hprod := mul_le_mul h2_le hrpow_le (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hprod hq0.le
      have hsimp : q * (2 * ((2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) * (1 / q) *
          (2 : ℝ) ^ (((α - 1) / α) * ε))) =
          2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) * (2 : ℝ) ^ (((α - 1) / α) * ε) := by
        field_simp [hq0.ne']
      linarith
    calc ENNReal.ofReal q * E_sum
      _ ≤ ENNReal.ofReal q * ENNReal.ofReal ((2 : ℝ) ^ (2 / α - 1) *
            (2 : ℝ) ^ ((α - 1) / α *
              (Real.logb 2 (Fintype.card C) - PrivAmpRenyi.sandwichedEntropy α ρ σ.1))) := by
          gcongr
      _ = ENNReal.ofReal (q * ((2 : ℝ) ^ (2 / α - 1) *
            (2 : ℝ) ^ ((α - 1) / α *
              (Real.logb 2 (Fintype.card C) - PrivAmpRenyi.sandwichedEntropy α ρ σ.1)))) :=
          (ENNReal.ofReal_mul hq0.le).symm
      _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2))) *
            (2 : ℝ) ^ (((α - 1) / α) * ε)) := ENNReal.ofReal_le_ofReal hmul_q
  have hfin : ENNReal.ofReal q * E_sum ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound_eps 1 zero_lt_one)
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  set target : ℝ := 2 * (2 : ℝ) ^ (-(n * ((1 / 2) * ((f - R) / V) ^ 2)))
  have htend : Filter.Tendsto (fun ε : ℝ => target * (2 : ℝ) ^ (((α - 1) / α) * ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds target) := by
    have hcont : Continuous (fun ε : ℝ => target * (2 : ℝ) ^ (((α - 1) / α) * ε)) :=
      continuous_const.mul (continuous_const.rpow (continuous_const.mul continuous_id)
        (fun _ => Or.inl (by norm_num)))
    have h0 : target * (2 : ℝ) ^ (((α - 1) / α) * (0 : ℝ)) = target := by simp
    conv_rhs => rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound_eps ε hε)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h)
