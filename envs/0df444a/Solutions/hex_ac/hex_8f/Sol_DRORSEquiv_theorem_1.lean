-- Prove2me | solution 1 for DRORSEquiv.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T17:00:01.133115+00:00
-- url     : https://prove2.me/submissions/0984e5d6-d795-4f09-8611-87d1cd63014c

import Mathlib
import Definitions.hex_f2.hex_f5.Def_DRORSEquiv_IsRSOptimal
import Definitions.hex_f3.hex_15.Def_DRORSEquiv_IsDROOptimal
import Definitions.hex_85.hex_08.Def_DRORSEquiv_rsValue
import Definitions.hex_f0.hex_0e.Def_DRORSEquiv_subdiff
import Definitions.hex_59.hex_76.Def_DRORSEquiv_empiricalOptimum
import Definitions.hex_91.hex_c4.Def_DRORSEquiv_tauBar
import Definitions.hex_87.hex_aa.Def_DRORSEquiv_thetaBar

set_option autoImplicit false

open DRORSEquiv

namespace P2M_ac8fbc56

open scoped ENNReal

variable {E Ω : Type*} [AddCommGroup E] [Module ℝ E] {S : ℕ}

/-- Core averaging identity in `EReal`. -/
lemma smul_avg (hS : 0 < S) (c : EReal) : ((1 / (S : ℝ) : ℝ) : EReal) * (S • c) = c := by
  rw [EReal.nsmul_eq_mul]
  have hSc : ((S : ℕ) : EReal) = ((S : ℝ) : EReal) := by norm_cast
  rw [hSc, ← mul_assoc, ← EReal.coe_mul, one_div,
    inv_mul_cancel₀ (by exact_mod_cast hS.ne')]
  simp

lemma wcl_zero (M : Model E Ω S) (hS : 0 < S) (x : E) :
    worstCaseLoss M x 0 = ⨆ z ∈ M.Z, ((M.f x z : ℝ) : EReal) := by
  unfold worstCaseLoss
  simp only [zero_mul, sub_zero]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact smul_avg hS _

lemma tauBar_le_wcl0 (M : Model E Ω S) (hS : 0 < S) {x : E} (hx : x ∈ M.X) :
    tauBar M ≤ worstCaseLoss M x 0 := by
  rw [wcl_zero M hS x]
  exact iInf₂_le x hx

lemma rsValue_le {M : Model E Ω S} {τ k : ℝ} {x : E} (h : IsFeasible M τ x k) :
    rsValue M τ ≤ ENNReal.ofReal k := by
  exact iInf_le_of_le x (iInf_le_of_le k (iInf_le _ h))

lemma rsValue_eq {M : Model E Ω S} {τ k : ℝ} {x : E} (h : IsRSOptimal M τ x k) :
    rsValue M τ = ENNReal.ofReal k := by
  refine le_antisymm (rsValue_le h.1) ?_
  refine le_iInf fun x' => le_iInf fun k' => le_iInf fun hfeas => ?_
  exact ENNReal.ofReal_le_ofReal (h.2 x' k' hfeas)

lemma rsOpt_k_pos (M : Model E Ω S) (hS : 0 < S) {t τrs k : ℝ} {x : E}
    (ht : tauBar M = (t : EReal)) (hlt : τrs < t) (h : IsRSOptimal M τrs x k) : 0 < k := by
  rcases eq_or_lt_of_le h.1.2.1 with hk | hk
  swap
  · exact hk
  · exfalso
    have hk0 : k = 0 := hk.symm
    have hfeas := h.1
    rw [hk0] at hfeas
    have hwcl : worstCaseLoss M x 0 ≤ (τrs : EReal) := hfeas.2.2
    have hchain := (tauBar_le_wcl0 M hS hfeas.1).trans hwcl
    rw [ht] at hchain
    exact absurd (EReal.coe_le_coe_iff.mp hchain) (not_le.mpr hlt)

lemma exists_wcl0_le (M : Model E Ω S) (hS : 0 < S) {t : ℝ}
    (ht : tauBar M = (t : EReal)) {τ : ℝ} (hτ : t < τ) :
    ∃ x ∈ M.X, worstCaseLoss M x 0 ≤ (τ : EReal) := by
  have hlt : tauBar M < (τ : EReal) := by rw [ht]; exact_mod_cast hτ
  unfold tauBar at hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨x, hx⟩ := hlt
  rw [iInf_lt_iff] at hx
  obtain ⟨hxX, hxlt⟩ := hx
  refine ⟨x, hxX, ?_⟩
  rw [wcl_zero M hS x]
  exact le_of_lt hxlt

lemma rsValue_zero_of_gt (M : Model E Ω S) (hS : 0 < S) {t : ℝ}
    (ht : tauBar M = (t : EReal)) {τ : ℝ} (hτ : t < τ) : rsValue M τ = 0 := by
  obtain ⟨x, hx, hwcl⟩ := exists_wcl0_le M hS ht hτ
  have : rsValue M τ ≤ ENNReal.ofReal 0 := rsValue_le ⟨hx, le_refl 0, hwcl⟩
  simpa using this

lemma rsVal_coe {M : Model E Ω S} {τ k : ℝ} (h : rsValue M τ = ENNReal.ofReal k)
    (hk : 0 ≤ k) : ((rsValue M τ : ℝ≥0∞) : EReal) = (k : EReal) := by
  rw [h, EReal.coe_ennreal_ofReal, max_eq_left hk]

lemma mul_sum_fin {ι : Type*} (s : Finset ι) (c : EReal) (hc0 : 0 ≤ c) (hct : c ≠ ⊤)
    (g : ι → EReal) : c * ∑ i ∈ s, g i = ∑ i ∈ s, c * g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has,
      EReal.left_distrib_of_nonneg_of_ne_top hc0 hct, ih]

/-- The sup-sum bound: `τ̄ ≤ h(x,k) + k·θ̄` for every `x ∈ X` and `k ≥ 0`. -/
lemma supsum_bound (M : Model E Ω S) (hS : 0 < S) {t : ℝ} (ht : tauBar M = (t : EReal))
    {x' : E} (hx' : x' ∈ M.X) {k' : ℝ} (hk' : 0 ≤ k') :
    (t : EReal) ≤ worstCaseLoss M x' k' + (k' : EReal) * thetaBar M := by
  have hC : (t : EReal) ≤ ⨆ z ∈ M.Z, ((M.f x' z : ℝ) : EReal) := by
    rw [← ht]; exact iInf₂_le x' hx'
  refine hC.trans ?_
  have hk'0 : (0 : EReal) ≤ (k' : ℝ) := by exact_mod_cast hk'
  have hper : ∀ s : Fin S, (⨆ z ∈ M.Z, ((M.f x' z : ℝ) : EReal))
      ≤ (⨆ z ∈ M.Z, ((M.f x' z - k' * M.ρ z (M.zhat s) : ℝ) : EReal))
        + (k' : EReal) * ⨆ z ∈ M.Z, ((M.ρ z (M.zhat s) : ℝ) : EReal) := by
    intro s
    refine iSup₂_le (fun z hz => ?_)
    have hAz : ((M.f x' z - k' * M.ρ z (M.zhat s) : ℝ) : EReal)
        ≤ ⨆ z ∈ M.Z, ((M.f x' z - k' * M.ρ z (M.zhat s) : ℝ) : EReal) :=
      le_iSup₂ (f := fun z (_ : z ∈ M.Z) => ((M.f x' z - k' * M.ρ z (M.zhat s) : ℝ) : EReal)) z hz
    have hBz : ((M.ρ z (M.zhat s) : ℝ) : EReal)
        ≤ ⨆ z ∈ M.Z, ((M.ρ z (M.zhat s) : ℝ) : EReal) :=
      le_iSup₂ (f := fun z (_ : z ∈ M.Z) => ((M.ρ z (M.zhat s) : ℝ) : EReal)) z hz
    have heq : ((M.f x' z : ℝ) : EReal)
        = ((M.f x' z - k' * M.ρ z (M.zhat s) : ℝ) : EReal)
          + ((k' * M.ρ z (M.zhat s) : ℝ) : EReal) := by
      rw [← EReal.coe_add]; norm_num
    rw [heq]
    refine add_le_add hAz ?_
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hBz hk'0
  have hsum : (S : ℕ) • (⨆ z ∈ M.Z, ((M.f x' z : ℝ) : EReal))
      ≤ ∑ s : Fin S, ((⨆ z ∈ M.Z, ((M.f x' z - k' * M.ρ z (M.zhat s) : ℝ) : EReal))
        + (k' : EReal) * ⨆ z ∈ M.Z, ((M.ρ z (M.zhat s) : ℝ) : EReal)) := by
    have hsc : ∑ _s : Fin S, (⨆ z ∈ M.Z, ((M.f x' z : ℝ) : EReal))
        = (S : ℕ) • (⨆ z ∈ M.Z, ((M.f x' z : ℝ) : EReal)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← hsc]
    exact Finset.sum_le_sum (fun s _ => hper s)
  have hmul := mul_le_mul_of_nonneg_left hsum
    (show (0 : EReal) ≤ ((1 / (S : ℝ) : ℝ) : EReal) by positivity)
  rw [smul_avg hS] at hmul
  refine hmul.trans ?_
  rw [Finset.sum_add_distrib,
    ← mul_sum_fin _ (k' : EReal) hk'0 (EReal.coe_ne_top k')
      (fun s => ⨆ z ∈ M.Z, ((M.ρ z (M.zhat s) : ℝ) : EReal)),
    EReal.left_distrib_of_nonneg_of_ne_top (by positivity) (by simp)]
  unfold worstCaseLoss thetaBar
  congr 1
  rw [← mul_assoc, EReal.mul_comm ((1 / (S : ℝ) : ℝ) : EReal) (k' : EReal), mul_assoc]

lemma thetaBar_nonneg (M : Model E Ω S) (hS : 0 < S) (hzhat : ∀ s, M.zhat s ∈ M.Z)
    (hρ0 : ∀ z, M.ρ z z = 0) : 0 ≤ thetaBar M := by
  unfold thetaBar
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg (fun s _ => ?_)
  refine le_trans ?_ (le_iSup₂ (f := fun z (_ : z ∈ M.Z) => ((M.ρ z (M.zhat s) : ℝ) : EReal))
    (M.zhat s) (hzhat s))
  rw [hρ0]; exact le_refl 0

/-- Part (a), left-edge case: `θ = 0` works when nothing is feasible below `τrs`. -/
lemma part_a_leftedge (M : Model E Ω S) (τrs : ℝ)
    (hLE : ∀ τ : ℝ, τ < τrs → rsValue M τ = ⊤) :
    ∀ (x : E) (k : ℝ), IsRSOptimal M τrs x k → IsDROOptimal M 0 τrs k x := by
  intro x k hopt
  refine ⟨hopt.1, ?_⟩
  intro τ' k' x' hfeas'
  simp only [mul_zero, add_zero]
  by_contra hcon
  push_neg at hcon
  have htop : rsValue M τ' = ⊤ := hLE τ' hcon
  have hle : rsValue M τ' ≤ ENNReal.ofReal k' := rsValue_le hfeas'
  rw [htop] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

/-- Part (b). -/
lemma part_b (M : Model E Ω S) (hS : 0 < S) {t : ℝ} (ht : tauBar M = (t : EReal)) (τrs : ℝ) :
    ∀ (x : E) (k : ℝ), IsRSOptimal M τrs x k → ∀ α ∈ subdiff (rsValue M) τrs,
      (τrs < t → α < 0) ∧ (α < 0 → IsDROOptimal M (-1 / α) τrs k x) := by
  intro x k hopt α hα
  obtain ⟨hαfin, hαsub⟩ := hα
  have hrk : rsValue M τrs = ENNReal.ofReal k := rsValue_eq hopt
  have hk0 : 0 ≤ k := hopt.1.2.1
  have hcoe : ((rsValue M τrs : ℝ≥0∞) : EReal) = (k : EReal) := rsVal_coe hrk hk0
  constructor
  · -- τrs < t → α < 0
    intro hlt
    have hkpos : 0 < k := rsOpt_k_pos M hS ht hlt hopt
    have hrv1 : rsValue M (t + 1) = 0 := rsValue_zero_of_gt M hS ht (lt_add_one t)
    have hsub := hαsub (t + 1)
    rw [hrv1, hcoe] at hsub
    -- hsub : (k:EReal) + ((α*(t+1-τrs)):EReal) ≤ ((0:ℝ≥0∞):EReal)
    rw [EReal.coe_ennreal_zero, ← EReal.coe_add, ← EReal.coe_zero,
      EReal.coe_le_coe_iff] at hsub
    -- hsub : k + α*(t+1-τrs) ≤ 0
    have hpos : (0 : ℝ) < t + 1 - τrs := by linarith
    have hprodneg : α * (t + 1 - τrs) < 0 := by linarith
    rcases mul_neg_iff.mp hprodneg with ⟨_, hbad⟩ | ⟨hgood, _⟩
    · linarith
    · exact hgood
  · intro hαneg
    refine ⟨hopt.1, ?_⟩
    intro τ' k' x' hfeas'
    have hk'0 : 0 ≤ k' := hfeas'.2.1
    have h1 : rsValue M τ' ≤ ENNReal.ofReal k' := rsValue_le hfeas'
    have h1' : ((rsValue M τ' : ℝ≥0∞) : EReal) ≤ (k' : EReal) := by
      rw [show (k' : EReal) = ((ENNReal.ofReal k' : ℝ≥0∞) : EReal) by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hk'0]]
      exact_mod_cast h1
    have hsub := hαsub τ'
    rw [hcoe] at hsub
    have hchain : (k : EReal) + ((α * (τ' - τrs) : ℝ) : EReal) ≤ (k' : EReal) := hsub.trans h1'
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hchain
    -- hchain : k + α*(τ'-τrs) ≤ k'
    have hα0 : α ≠ 0 := ne_of_lt hαneg
    set θ := -1 / α with hθdef
    have hθ : 0 < θ := by
      rw [hθdef, div_pos_iff]; right; exact ⟨by norm_num, hαneg⟩
    have hαθ : α * θ = -1 := by rw [hθdef]; field_simp
    have hm : (k + α * (τ' - τrs)) * θ ≤ k' * θ := mul_le_mul_of_nonneg_right hchain hθ.le
    have hexp : (k + α * (τ' - τrs)) * θ = k * θ + (α * θ) * (τ' - τrs) := by ring
    rw [hexp, hαθ] at hm
    show τrs + k * θ ≤ τ' + k' * θ
    linarith [hm]

lemma avg_two (hS : 0 < S) {a b : ℝ} (ha0 : (0 : EReal) ≤ (a : ℝ)) (hb0 : (0 : EReal) ≤ (b : ℝ))
    (C u v : Fin S → EReal) (h : ∀ s, C s ≤ (a : EReal) * u s + (b : EReal) * v s) :
    ((1 / (S : ℝ) : ℝ) : EReal) * ∑ s, C s
      ≤ (a : EReal) * (((1 / (S : ℝ) : ℝ) : EReal) * ∑ s, u s)
        + (b : EReal) * (((1 / (S : ℝ) : ℝ) : EReal) * ∑ s, v s) := by
  calc ((1 / (S : ℝ) : ℝ) : EReal) * ∑ s, C s
      ≤ ((1 / (S : ℝ) : ℝ) : EReal) * ∑ s, ((a : EReal) * u s + (b : EReal) * v s) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => h s)) (by positivity)
    _ = (a : EReal) * (((1 / (S : ℝ) : ℝ) : EReal) * ∑ s, u s)
        + (b : EReal) * (((1 / (S : ℝ) : ℝ) : EReal) * ∑ s, v s) := by
        rw [Finset.sum_add_distrib, ← mul_sum_fin _ _ ha0 (EReal.coe_ne_top a) u,
          ← mul_sum_fin _ _ hb0 (EReal.coe_ne_top b) v,
          EReal.left_distrib_of_nonneg_of_ne_top (by positivity) (by simp)]
        congr 1 <;>
          rw [← mul_assoc, EReal.mul_comm ((1 / (S : ℝ) : ℝ) : EReal) _, mul_assoc]

lemma feasible_convex (M : Model E Ω S) (hS : 0 < S) (hX : Convex ℝ M.X)
    (hf : ∀ z ∈ M.Z, ConvexOn ℝ M.X (fun x => M.f x z))
    {τ₁ τ₂ k₁ k₂ a b : ℝ} {x₁ x₂ : E}
    (h₁ : IsFeasible M τ₁ x₁ k₁) (h₂ : IsFeasible M τ₂ x₂ k₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFeasible M (a * τ₁ + b * τ₂) (a • x₁ + b • x₂) (a * k₁ + b * k₂) := by
  refine ⟨hX h₁.1 h₂.1 ha hb hab,
    add_nonneg (mul_nonneg ha h₁.2.1) (mul_nonneg hb h₂.2.1), ?_⟩
  have ha0 : (0 : EReal) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb0 : (0 : EReal) ≤ (b : ℝ) := by exact_mod_cast hb
  -- per-s convexity bound
  have hper : ∀ s : Fin S,
      (⨆ z ∈ M.Z, ((M.f (a • x₁ + b • x₂) z - (a * k₁ + b * k₂) * M.ρ z (M.zhat s) : ℝ) : EReal))
      ≤ (a : EReal) * (⨆ z ∈ M.Z, ((M.f x₁ z - k₁ * M.ρ z (M.zhat s) : ℝ) : EReal))
        + (b : EReal) * (⨆ z ∈ M.Z, ((M.f x₂ z - k₂ * M.ρ z (M.zhat s) : ℝ) : EReal)) := by
    intro s
    refine iSup₂_le (fun z hz => ?_)
    have hfz : M.f (a • x₁ + b • x₂) z ≤ a * M.f x₁ z + b * M.f x₂ z := by
      have := (hf z hz).2 h₁.1 h₂.1 ha hb hab
      simpa [smul_eq_mul] using this
    have hpt : (M.f (a • x₁ + b • x₂) z - (a * k₁ + b * k₂) * M.ρ z (M.zhat s) : ℝ)
        ≤ a * (M.f x₁ z - k₁ * M.ρ z (M.zhat s)) + b * (M.f x₂ z - k₂ * M.ρ z (M.zhat s)) := by
      nlinarith [hfz, ha, hb]
    calc ((M.f (a • x₁ + b • x₂) z - (a * k₁ + b * k₂) * M.ρ z (M.zhat s) : ℝ) : EReal)
        ≤ ((a * (M.f x₁ z - k₁ * M.ρ z (M.zhat s))
            + b * (M.f x₂ z - k₂ * M.ρ z (M.zhat s)) : ℝ) : EReal) := by exact_mod_cast hpt
      _ = (a : EReal) * ((M.f x₁ z - k₁ * M.ρ z (M.zhat s) : ℝ) : EReal)
          + (b : EReal) * ((M.f x₂ z - k₂ * M.ρ z (M.zhat s) : ℝ) : EReal) := by
            push_cast [EReal.coe_mul]; ring_nf
      _ ≤ (a : EReal) * (⨆ z ∈ M.Z, ((M.f x₁ z - k₁ * M.ρ z (M.zhat s) : ℝ) : EReal))
          + (b : EReal) * (⨆ z ∈ M.Z, ((M.f x₂ z - k₂ * M.ρ z (M.zhat s) : ℝ) : EReal)) := by
            gcongr
            · exact le_iSup₂ (f := fun z (_ : z ∈ M.Z) =>
                ((M.f x₁ z - k₁ * M.ρ z (M.zhat s) : ℝ) : EReal)) z hz
            · exact le_iSup₂ (f := fun z (_ : z ∈ M.Z) =>
                ((M.f x₂ z - k₂ * M.ρ z (M.zhat s) : ℝ) : EReal)) z hz
  calc worstCaseLoss M (a • x₁ + b • x₂) (a * k₁ + b * k₂)
    ≤ (a : EReal) * worstCaseLoss M x₁ k₁ + (b : EReal) * worstCaseLoss M x₂ k₂ :=
      avg_two hS ha0 hb0 _ _ _ hper
  _ ≤ (a : EReal) * (τ₁ : EReal) + (b : EReal) * (τ₂ : EReal) := by
      gcongr
      · exact h₁.2.2
      · exact h₂.2.2
  _ = ((a * τ₁ + b * τ₂ : ℝ) : EReal) := by push_cast [EReal.coe_mul]; ring_nf

lemma rsValue_le2 (M : Model E Ω S) {τ k : ℝ} {x : E} (h : IsFeasible M τ x k) :
    rsValue M τ ≤ ENNReal.ofReal k :=
  iInf_le_of_le x (iInf_le_of_le k (iInf_le _ h))

lemma rsValue_toReal_coe (M : Model E Ω S) {τ : ℝ} (h : rsValue M τ < ⊤) :
    rsValue M τ = ENNReal.ofReal (rsValue M τ).toReal :=
  (ENNReal.ofReal_toReal h.ne).symm

lemma conv_ineq (M : Model E Ω S) (hS : 0 < S) (hX : Convex ℝ M.X)
    (hf : ∀ z ∈ M.Z, ConvexOn ℝ M.X (fun x => M.f x z))
    {τ₁ τ₂ a b : ℝ} (hτ₁ : rsValue M τ₁ < ⊤) (hτ₂ : rsValue M τ₂ < ⊤)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (rsValue M (a * τ₁ + b * τ₂)).toReal
      ≤ a * (rsValue M τ₁).toReal + b * (rsValue M τ₂).toReal := by
  set g₁ := (rsValue M τ₁).toReal with hg₁def
  set g₂ := (rsValue M τ₂).toReal with hg₂def
  have hg₁0 : 0 ≤ g₁ := ENNReal.toReal_nonneg
  have hg₂0 : 0 ≤ g₂ := ENNReal.toReal_nonneg
  have hmid : rsValue M (a * τ₁ + b * τ₂) ≤ ENNReal.ofReal (a * g₁ + b * g₂) := by
    refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    set η : ℝ := (ε : ℝ) with hηdef
    have hη0 : 0 < η := by exact_mod_cast hε
    have hlt1 : rsValue M τ₁ < ENNReal.ofReal (g₁ + η) := by
      rw [rsValue_toReal_coe M hτ₁]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    unfold rsValue at hlt1
    simp only [iInf_lt_iff] at hlt1
    obtain ⟨x₁, k₁, hfeas₁, hk₁⟩ := hlt1
    have hlt2 : rsValue M τ₂ < ENNReal.ofReal (g₂ + η) := by
      rw [rsValue_toReal_coe M hτ₂]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    unfold rsValue at hlt2
    simp only [iInf_lt_iff] at hlt2
    obtain ⟨x₂, k₂, hfeas₂, hk₂⟩ := hlt2
    have hk₁' : k₁ < g₁ + η := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hk₁
    have hk₂' : k₂ < g₂ + η := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hk₂
    have hfeasmid := feasible_convex M hS hX hf hfeas₁ hfeas₂ ha hb hab
    have hakb : a * k₁ + b * k₂ ≤ a * g₁ + b * g₂ + η := by
      nlinarith [mul_le_mul_of_nonneg_left hk₁'.le ha,
        mul_le_mul_of_nonneg_left hk₂'.le hb, hab, hη0]
    calc rsValue M (a * τ₁ + b * τ₂)
        ≤ ENNReal.ofReal (a * k₁ + b * k₂) := rsValue_le2 M hfeasmid
      _ ≤ ENNReal.ofReal (a * g₁ + b * g₂ + η) := ENNReal.ofReal_le_ofReal hakb
      _ = ENNReal.ofReal (a * g₁ + b * g₂) + ENNReal.ofReal η := by
          rw [ENNReal.ofReal_add (by positivity) hη0.le]
      _ = ENNReal.ofReal (a * g₁ + b * g₂) + (ε : ℝ≥0∞) := by
          rw [hηdef, ENNReal.ofReal_coe_nnreal]
  have hfin : ENNReal.ofReal (a * g₁ + b * g₂) ≠ ⊤ := ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono hfin hmid
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

lemma coe_toReal_E (M : Model E Ω S) {τ : ℝ} (h : rsValue M τ < ⊤) :
    ((rsValue M τ : ℝ≥0∞) : EReal) = (((rsValue M τ).toReal : ℝ) : EReal) := by
  conv_lhs => rw [rsValue_toReal_coe M h]
  rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]

lemma convKey (M : Model E Ω S) (hS : 0 < S) (hX : Convex ℝ M.X)
    (hf : ∀ z ∈ M.Z, ConvexOn ℝ M.X (fun x => M.f x z))
    {τ₀ τc τ₃ : ℝ} (h0 : τ₀ < τc) (h3 : τc < τ₃)
    (hd0 : rsValue M τ₀ < ⊤) (hd3 : rsValue M τ₃ < ⊤) :
    (rsValue M τc).toReal * (τ₃ - τ₀)
      ≤ (rsValue M τ₀).toReal * (τ₃ - τc) + (rsValue M τ₃).toReal * (τc - τ₀) := by
  have hD : (0:ℝ) < τ₃ - τ₀ := by linarith
  have hDne : τ₃ - τ₀ ≠ 0 := ne_of_gt hD
  have ha : (0:ℝ) ≤ (τ₃ - τc) / (τ₃ - τ₀) := by apply div_nonneg <;> linarith
  have hb : (0:ℝ) ≤ (τc - τ₀) / (τ₃ - τ₀) := by apply div_nonneg <;> linarith
  have hab : (τ₃ - τc) / (τ₃ - τ₀) + (τc - τ₀) / (τ₃ - τ₀) = 1 := by
    rw [← add_div, div_eq_iff hDne]; ring
  have hmix : (τ₃ - τc) / (τ₃ - τ₀) * τ₀ + (τc - τ₀) / (τ₃ - τ₀) * τ₃ = τc := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hDne]; ring
  have key := conv_ineq M hS hX hf hd0 hd3 ha hb hab
  rw [hmix] at key
  have hmul := mul_le_mul_of_nonneg_right key hD.le
  have hrw : ((τ₃ - τc) / (τ₃ - τ₀) * (rsValue M τ₀).toReal
      + (τc - τ₀) / (τ₃ - τ₀) * (rsValue M τ₃).toReal) * (τ₃ - τ₀)
      = (rsValue M τ₀).toReal * (τ₃ - τc) + (rsValue M τ₃).toReal * (τc - τ₀) := by
    field_simp
  rw [hrw] at hmul
  exact hmul

lemma subgrad_exists (M : Model E Ω S) (hS : 0 < S) (hX : Convex ℝ M.X)
    (hf : ∀ z ∈ M.Z, ConvexOn ℝ M.X (fun x => M.f x z))
    {τrs : ℝ} (hfin : rsValue M τrs < ⊤) (hpos : 0 < rsValue M τrs)
    {τ₀ : ℝ} (hτ₀ : τ₀ < τrs) (hd0 : rsValue M τ₀ < ⊤)
    {τR : ℝ} (hτR : τrs < τR) (hdR : rsValue M τR = 0) :
    ∃ α : ℝ, α < 0 ∧ α ∈ subdiff (rsValue M) τrs := by
  have hgr0 : 0 < (rsValue M τrs).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hdRlt : rsValue M τR < ⊤ := lt_top_iff_ne_top.2 (hdR ▸ ENNReal.zero_ne_top)
  set R : Set ℝ := {s | ∃ τ' : ℝ, τrs < τ' ∧ rsValue M τ' < ⊤ ∧
      s = ((rsValue M τ').toReal - (rsValue M τrs).toReal) / (τ' - τrs)} with hRdef
  have hsR_mem : ((rsValue M τR).toReal - (rsValue M τrs).toReal) / (τR - τrs) ∈ R := by
    rw [hRdef]; exact ⟨τR, hτR, hdRlt, rfl⟩
  have hsRneg : ((rsValue M τR).toReal - (rsValue M τrs).toReal) / (τR - τrs) < 0 := by
    rw [hdR]; simp only [ENNReal.toReal_zero, zero_sub]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hLlb : ∀ s ∈ R, ((rsValue M τrs).toReal - (rsValue M τ₀).toReal) / (τrs - τ₀) ≤ s := by
    rw [hRdef]; rintro s ⟨τ', hτ', hd', rfl⟩
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [convKey M hS hX hf hτ₀ hτ' hd0 hd']
  have hBdd : BddBelow R := ⟨_, hLlb⟩
  have hNe : R.Nonempty := ⟨_, hsR_mem⟩
  refine ⟨sInf R, lt_of_le_of_lt (csInf_le hBdd hsR_mem) hsRneg, hfin, fun τ' => ?_⟩
  by_cases hd' : rsValue M τ' < ⊤
  · rw [coe_toReal_E M hfin, coe_toReal_E M hd', ← EReal.coe_add, EReal.coe_le_coe_iff]
    rcases lt_trichotomy τ' τrs with hlt | heq | hgt
    · have hslb : ((rsValue M τrs).toReal - (rsValue M τ').toReal) / (τrs - τ') ≤ sInf R := by
        refine le_csInf hNe ?_
        rw [hRdef]; rintro s ⟨τ'', hτ'', hd'', rfl⟩
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [convKey M hS hX hf hlt hτ'' hd' hd'']
      rw [div_le_iff₀ (by linarith)] at hslb
      nlinarith [hslb]
    · subst heq; simp
    · have hmem' : ((rsValue M τ').toReal - (rsValue M τrs).toReal) / (τ' - τrs) ∈ R := by
        rw [hRdef]; exact ⟨τ', hgt, hd', rfl⟩
      have hrs := csInf_le hBdd hmem'
      rw [le_div_iff₀ (by linarith)] at hrs
      nlinarith [hrs]
  · have htop : rsValue M τ' = ⊤ := le_antisymm le_top (not_lt.mp hd')
    rw [htop, EReal.coe_ennreal_top]; exact le_top

end P2M_ac8fbc56

theorem solution {E Ω : Type*} [AddCommGroup E] [Module ℝ E] {S : ℕ} (M : Model E Ω S)
    (hX : Convex ℝ M.X) (hf : ∀ z ∈ M.Z, ConvexOn ℝ M.X (fun x => M.f x z))
    (hS : 0 < S) (hzhat : ∀ s, M.zhat s ∈ M.Z)
    (hρ : ∀ z w, 0 ≤ M.ρ z w) (hρ0 : ∀ z, M.ρ z z = 0)
    (t : ℝ) (ht : tauBar M = (t : EReal)) (τrs : ℝ)
    (hlo : empiricalOptimum M ≤ (τrs : EReal)) (hhi : τrs ≤ t) :
    ((τrs < t ∨ (τrs = t ∧ (thetaBar M < ⊤ ∨ ∀ τ : ℝ, τ < τrs → rsValue M τ = ⊤))) →
        ∃ θ : ℝ, 0 ≤ θ ∧ ∀ (x : E) (k : ℝ), IsRSOptimal M τrs x k → IsDROOptimal M θ τrs k x) ∧
      ∀ (x : E) (k : ℝ), IsRSOptimal M τrs x k → ∀ α ∈ subdiff (rsValue M) τrs,
        (τrs < t → α < 0) ∧ (α < 0 → IsDROOptimal M (-1 / α) τrs k x) := by
  refine ⟨?_, P2M_ac8fbc56.part_b M hS ht τrs⟩
  intro hcond
  by_cases hLE : ∀ τ : ℝ, τ < τrs → rsValue M τ = ⊤
  · exact ⟨0, le_refl _, P2M_ac8fbc56.part_a_leftedge M τrs hLE⟩
  · by_cases hfin : rsValue M τrs < ⊤
    · by_cases hz : rsValue M τrs = 0
      · -- B1: κ(τrs) = 0
        have hk0_of : ∀ (x : E) (k : ℝ), IsRSOptimal M τrs x k → k = 0 := by
          intro x k hopt
          have h0 : ENNReal.ofReal k = 0 := by rw [← P2M_ac8fbc56.rsValue_eq hopt, hz]
          rw [ENNReal.ofReal_eq_zero] at h0
          linarith [hopt.1.2.1]
        by_cases hθbarlt : thetaBar M < ⊤
        · have hθbar0 : 0 ≤ thetaBar M := P2M_ac8fbc56.thetaBar_nonneg M hS hzhat hρ0
          have hbot : thetaBar M ≠ ⊥ := by
            intro h; rw [h] at hθbar0; exact absurd hθbar0 (by simp)
          refine ⟨(thetaBar M).toReal, EReal.toReal_nonneg hθbar0, ?_⟩
          intro x k hopt
          refine ⟨hopt.1, ?_⟩
          intro τ' k' x' hfeas'
          rw [hk0_of x k hopt]
          simp only [zero_mul, add_zero]
          have hbound : (t : EReal) ≤ (τ' : EReal) + (k' : EReal) * thetaBar M := by
            refine (P2M_ac8fbc56.supsum_bound M hS ht hfeas'.1 hfeas'.2.1).trans ?_
            gcongr
            exact hfeas'.2.2
          rw [show thetaBar M = (((thetaBar M).toReal : ℝ) : EReal) from
            (EReal.coe_toReal hθbarlt.ne hbot).symm, ← EReal.coe_mul, ← EReal.coe_add,
            EReal.coe_le_coe_iff] at hbound
          linarith [hbound, hhi]
        · have hτrslt : τrs < t := by
            rcases hcond with h | ⟨heq, hor⟩
            · exact h
            · rcases hor with h | h
              · exact absurd h hθbarlt
              · exact absurd h hLE
          refine ⟨0, le_refl _, fun x k hopt => ?_⟩
          exact absurd (hk0_of x k hopt ▸ P2M_ac8fbc56.rsOpt_k_pos M hS ht hτrslt hopt)
            (lt_irrefl 0)
      · -- B2: 0 < κ(τrs) < ⊤, use a subgradient
        have hpos : 0 < rsValue M τrs := pos_iff_ne_zero.mpr hz
        obtain ⟨τ₀, hτ₀⟩ := not_forall.mp hLE
        rw [_root_.not_imp] at hτ₀
        have hd0 : rsValue M τ₀ < ⊤ := lt_top_iff_ne_top.2 hτ₀.2
        have hdR : rsValue M (t + 1) = 0 :=
          P2M_ac8fbc56.rsValue_zero_of_gt M hS ht (by linarith)
        have hτRlt : τrs < t + 1 := by linarith
        obtain ⟨α, hαneg, hαmem⟩ :=
          P2M_ac8fbc56.subgrad_exists M hS hX hf hfin hpos hτ₀.1 hd0 hτRlt hdR
        have hθ0 : (0:ℝ) ≤ -1 / α := by
          have h1 : 1 / α < 0 := div_neg_of_pos_of_neg one_pos hαneg
          rw [neg_div]; linarith
        exact ⟨-1 / α, hθ0, fun x k hopt =>
          (P2M_ac8fbc56.part_b M hS ht τrs x k hopt α hαmem).2 hαneg⟩
    · -- rsValue M τrs = ⊤: nothing feasible at τrs, so no RS-optimal
      refine ⟨0, le_refl _, fun x k hopt => ?_⟩
      exact absurd (lt_of_le_of_lt (P2M_ac8fbc56.rsValue_le hopt.1) ENNReal.ofReal_lt_top) hfin
