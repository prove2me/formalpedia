-- Prove2me | solution 1 for GMCPBandit.Regret.whole_estimate_on_good_path
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:30:23.243157+00:00
-- url     : https://prove2.me/submissions/77aa88d1-4841-4977-851d-795275bade34

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_4f.hex_cc.Thm_GMCPBandit_Regret_whole_sample_oracle_error
import Theorems.hex_1e.hex_d8.Thm_GMCPBandit_Regret_arm_eq_of_accurate

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

end GMCPBandit.Regret

open GMCPBandit.Regret

open Classical in
theorem solution {Ω : Type*} {d K : ℕ} [NeZero K] (𝒳 : Set (Fin d → ℝ))
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b σ σ2 σ3 : ℝ)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (hdom : ∀ s, 1 ≤ s → X s ω ∈ 𝒳) (hrew : ∀ s, 1 ≤ s → ∀ k, |R s ω k| ≤ Rmax)
    (k : Fin K) (t : ℕ) (ht : 1 ≤ t) (κ1 ε p τ c : ℝ)
    (hcurv : ∀ ξ : Fin d → ℝ, l1 ξ ≤ b → ∀ u : Fin d → ℝ,
      l1 (restrictTo (supp (β k))ᶜ u) ≤ 3 * l1 (restrictTo (supp (β k)) u) →
      κ1 * l1 (restrictTo (supp (β k)) u) ^ 2 * t ≤
        ∑ s ∈ Finset.Icc 1 t, (optRegion 𝒳 ν g β θ.h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
          iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ) * (X s ω ⬝ᵥ u) ^ 2)
    (hexp : (((Finset.Icc 1 t).filter (fun s => explore θ.t0 (fun s => V s ω) s)).card : ℝ) ≤
      ε * t / 2)
    (hacc : (((Finset.Icc 1 t).filter (fun s => ∃ j : Fin K, θ.h / 4 <
      |meanFn ν g (X s ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j (s - 1) ω) -
        meanFn ν g (X s ω ⬝ᵥ β j)|)).card : ℝ) ≤ ε * t / 2)
    (hU : p * t / 2 < (((Finset.Icc 1 t).filter
      (fun s => X s ω ∈ optRegion 𝒳 ν g β θ.h k)).card : ℝ))
    (hp : 0 < p) (hεp : ε ≤ p / 4)
    (hscore : ∀ i, |∑ s ∈ wholeSet (arm ν g sel tb θ X R V A ω) k t,
      deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i| ≤ τ)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ lam2 θ.lam20 d t * (p * t / 4) / 4)
    (hc : 2 * c = κ1 - 16 * σ2 * xmax ^ 2 * ε) (hc0 : 0 < c) (hlam : 0 < lam2 θ.lam20 d t)
    (hca : 15 ≤ c * θ.a)
    (hβmin : 5 * lam2 θ.lam20 d t / c + θ.a * lam2 θ.lam20 d t ≤ βmin) :
    l1 (betaWhole ν g sel tb θ X R V A k t ω - β k) ≤ 16 * τ / (c * p * t) := by
  obtain ⟨hxmax, -, -, -, hb, hdomx, -, hβm, hl1⟩ := hA1
  set U := optRegion 𝒳 ν g β θ.h k with hUdef
  set W := wholeSet (arm ν g sel tb θ X R V A ω) k t with hW
  set Aset := Finset.Icc 1 t with hAset
  set Bad := Aset.filter (fun s => explore θ.t0 (fun s => V s ω) s ∨ ∃ j : Fin K, θ.h / 4 <
      |meanFn ν g (X s ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j (s - 1) ω) -
        meanFn ν g (X s ω ⬝ᵥ β j)|) with hBaddef
  set lam := lam2 θ.lam20 d t with hlamdef
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hcardA : (Aset.card : ℝ) = t := by simp [hAset]
  have hWA : W ⊆ Aset := by
    intro s hs; simp only [hW, wholeSet] at hs; exact (Finset.mem_filter.mp hs).1
  set E1 := Aset.filter (fun s => explore θ.t0 (fun s => V s ω) s) with hE1
  set E2 := Aset.filter (fun s => ∃ j : Fin K, θ.h / 4 <
      |meanFn ν g (X s ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j (s - 1) ω) -
        meanFn ν g (X s ω ⬝ᵥ β j)|) with hE2
  have hBadc : (Bad.card : ℝ) ≤ ε * Aset.card := by
    rw [hcardA]
    have h1 : Bad = E1 ∪ E2 := by
      rw [hBaddef, hE1, hE2, Finset.filter_or]
    have h2 := Finset.card_union_le E1 E2
    rw [← h1] at h2
    have h3 : (Bad.card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) := by exact_mod_cast h2
    linarith
  have hBad : ∀ s ∈ Aset, X s ω ∈ U → s ∉ W → s ∈ Bad := by
    intro s hs hsU hsW
    by_contra hn
    apply hsW
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    rw [hBaddef, Finset.mem_filter, not_and, not_or] at hn
    obtain ⟨hne, hna⟩ := hn hs
    push Not at hna
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have harm := arm_eq_of_accurate 𝒳 ν g β sel tb htb θ X R V A ω s' k hne hsU
      (fun j => by simpa using hna j)
    simp only [hW, wholeSet, Finset.mem_filter]
    exact ⟨hs, harm⟩
  -- size of the whole sample
  have hUsub : Aset.filter (fun s => X s ω ∈ U) ⊆ W ∪ Bad := by
    intro s hs
    rw [Finset.mem_filter] at hs
    by_cases hsW : s ∈ W
    · exact Finset.mem_union_left _ hsW
    · exact Finset.mem_union_right _ (hBad s hs.1 hs.2 hsW)
  have hWcard : p * t / 4 ≤ (W.card : ℝ) := by
    have h1 := (Finset.card_le_card hUsub).trans (Finset.card_union_le W Bad)
    have h2 : (((Aset.filter (fun s => X s ω ∈ U)).card : ℕ) : ℝ) ≤ W.card + Bad.card := by
      exact_mod_cast h1
    have h3 : ε * t ≤ p * t / 4 := by nlinarith
    rw [hcardA] at hBadc
    linarith
  have hWpos : (0 : ℝ) < W.card := lt_of_lt_of_le (by positivity) hWcard
  have hWne : W.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hWpos
  -- apply the deterministic oracle bound
  have hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ConvexOn ℝ Set.univ (fun η => negLogDens g r η) :=
    fun r hr => ⟨(hA5.2.2.2 r hr).1, (hA5.2.2.2 r hr).2.1⟩
  have hσ2 : ∀ r ∈ Set.Icc (-Rmax) Rmax, ∀ η : ℝ, |η| ≤ b * xmax →
      iteratedDeriv 2 (fun η => negLogDens g r η) η ≤ σ2 :=
    fun r hr η hη => ((hA5.2.2.2 r hr).2.2 η hη).2.1.le
  have hsupp : ∀ j, j ∉ supp (β k) → β k j = 0 := by
    intro j hj
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    exact hj
  have hγ : ∀ i, |(∑ s ∈ W, deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω i) /
      W.card| ≤ τ / W.card := by
    intro i
    rw [abs_div, abs_of_pos hWpos]
    exact div_le_div_of_nonneg_right (hscore i) hWpos.le
  have hγlam : τ / W.card ≤ lam / 4 := by
    rw [div_le_iff₀ hWpos]
    have : lam * (p * t / 4) / 4 ≤ lam / 4 * W.card := by
      have := mul_le_mul_of_nonneg_left hWcard hlam.le
      linarith
    linarith
  have hmain := whole_sample_oracle_error g Rmax b sel hsel hF xmax σ2 hxmax.le hσ2 Aset W Bad
    hWA hWne (fun s => X s ω) (fun s => R s ω k)
    (fun s hs i => hdomx _ (hdom s (Finset.mem_Icc.mp hs).1) i)
    (fun s hs => abs_le.mp (hrew s (Finset.mem_Icc.mp hs).1 k)) U hBad ε hBadc
    (supp (β k)) (β k) (hl1 k) hsupp κ1
    (fun ξ hξ u hu => by rw [hcardA]; exact hcurv ξ hξ u hu)
    c hc hc0 lam θ.a hlam hca (τ / W.card) (div_nonneg hτ0 hWpos.le) hγ hγlam
    (fun j hj => hβmin.trans (hβm k j hj))
  have hbw : betaWhole ν g sel tb θ X R V A k t ω =
      estOn sel lam θ.a W (fun s => X s ω) (fun s => R s ω k) := rfl
  rw [hbw]
  refine hmain.trans ?_
  have hq : τ / W.card ≤ τ / (p * t / 4) :=
    div_le_div_of_nonneg_left hτ0 (by positivity) hWcard
  calc 4 * (τ / W.card) / c ≤ 4 * (τ / (p * t / 4)) / c := by gcongr
    _ = 16 * τ / (c * p * t) := by field_simp; ring

