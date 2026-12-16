-- Prove2me | solution 1 for Chemotaxis.Paper1.paperStepSource_locallyUniform_nonDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:17:21.623085+00:00
-- url     : https://prove2.me/submissions/b900e207-4b30-4464-9e7e-beff365a8791

import Definitions.hex_c2.hex_45.Def_Chemotaxis_Paper1_WaveFrozenEllipticDep
import Definitions.hex_84.hex_d4.Def_Chemotaxis_Paper1_WavePaperTermConvergence
import Definitions.hex_72.hex_5e.Def_Chemotaxis_Paper1_WaveRotheSchauderData
import Mathlib
import Theorems.hex_db.hex_34.Thm_Chemotaxis_Paper1_deriv_diff_integral_split_le

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem InMonotoneWaveTrapSet.le_M
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ M :=
  h.trap.le_M x
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- **Continuous dependence of the frozen elliptic drift on the profile.**
For profiles in `InMonotoneWaveTrapSet κ M` (which supplies `0 ≤ u`, `u ≤ M`,
and `IsCUnifBdd u`), local-uniform convergence `seq n → u` forces local-uniform
convergence of the frozen drifts `deriv (frozenElliptic p (seq n)) →
deriv (frozenElliptic p u)`.

The ε-split: on `[-R,R]`, given `ε > 0`, choose `R'` so the kernel tail
`2 M^γ e^R e^{-R'} < ε/2`, then use loc-unif convergence on `[-R',R']` to make the
inner Lipschitz term `< ε/2`.  `deriv_diff_integral_split_le` supplies the
combined estimate. -/
theorem frozenEllipticDerivDependence (p : CMParams) {κ M : ℝ} (hM : 0 ≤ M) :
    FrozenEllipticDerivDependence p (InMonotoneWaveTrapSet κ M) := by
  intro seq u hseq hu hconv
  -- Extract trap data for u.
  have hu_cunif : IsCUnifBdd u := hu.1.1
  have hu_nn : ∀ x, 0 ≤ u x := fun x => (hu.1.2 x).1
  have hu_le : ∀ x, u x ≤ M := fun x =>
    le_trans (hu.1.2 x).2 (upperBarrier_le_M κ M x)
  -- Extract trap data for each seq n.
  have hsn_cunif : ∀ n, IsCUnifBdd (seq n) := fun n => (hseq n).1.1
  have hsn_nn : ∀ n x, 0 ≤ seq n x := fun n x => ((hseq n).1.2 x).1
  have hsn_le : ∀ n x, seq n x ≤ M := fun n x =>
    le_trans ((hseq n).1.2 x).2 (upperBarrier_le_M κ M x)
  -- The Lipschitz constant of `s ↦ s^γ` on `[0,M]`.
  have hγ1 : (1 : ℝ) ≤ p.γ := p.hγ
  set L := rpowLip p.γ M with hL
  have hL0 : 0 ≤ L := rpowLip_nonneg hγ1 hM
  have hMγ0 : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM p.γ
  -- Unfold the loc-unif conclusion.
  intro R hR ε hε
  -- (1) Choose R' ≥ R so the tail `2 M^γ e^R · e^{-R'} < ε/2`.
  set K : ℝ := 2 * M ^ p.γ * Real.exp R with hK
  have hK0 : 0 ≤ K := by positivity
  have hexp0 : Filter.Tendsto (fun R' : ℝ => Real.exp (-R')) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have htail_small : ∀ᶠ R' : ℝ in Filter.atTop, K * Real.exp (-R') < ε / 2 := by
    have hKtail : Filter.Tendsto (fun R' : ℝ => K * Real.exp (-R')) Filter.atTop (𝓝 0) := by
      have := hexp0.const_mul K
      simpa using this
    exact hKtail.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨R', htailR', hR'ge⟩ :=
    (htail_small.and (Filter.eventually_ge_atTop R)).exists
  -- (2) loc-unif convergence on `[-R',R']` with the inner tolerance `ε/(2(L+1))`.
  have hRR' : R ≤ R' := hR'ge
  have hR'0 : 0 < R' := lt_of_lt_of_le hR hRR'
  have hLp1 : (0 : ℝ) < L + 1 := by linarith
  set s0 : ℝ := ε / (2 * (L + 1)) with hs0def
  have hs0pos : 0 < s0 := by
    rw [hs0def]; positivity
  have hinner := hconv R' hR'0 s0 hs0pos
  -- (3) Combine: eventually in n, the split bound gives `< ε` on `[-R,R]`.
  filter_upwards [hinner] with n hn
  intro x hx
  -- The local sup bound `s = s0` for `|seq n - u|` on `[-R',R']`.
  have hs_bd : ∀ y ∈ Set.Icc (-R') R', |seq n y - u y| ≤ s0 := by
    intro y hy
    exact le_of_lt (hn y hy)
  -- Pointwise difference bound via `frozenElliptic_deriv_diff_abs_le`.
  have habs := frozenElliptic_deriv_diff_abs_le p
    (hsn_cunif n) (hsn_nn n) hu_cunif hu_nn x
  -- Split-integral estimate.
  have hsplit := deriv_diff_integral_split_le p (M := M) (R := R) (R' := R') (s := s0)
    hM (hsn_nn n) (hsn_le n) hu_nn hu_le hs_bd hR hRR' hx (hsn_cunif n) hu_cunif
  -- Chain: `|deriv diff| ≤ 1/2 · ∫ ≤ 1/2 · (2 L s0 + 4 M^γ e^R e^{-R'})
  --        = L s0 + 2 M^γ e^R e^{-R'} = L s0 + K e^{-R'}`.
  have hchain : |deriv (frozenElliptic p (seq n)) x - deriv (frozenElliptic p u) x|
      ≤ L * s0 + K * Real.exp (-R') := by
    refine le_trans habs ?_
    have h2 : (1 : ℝ) / 2 * (∫ y, Real.exp (-|x - y|) *
        |(seq n y) ^ p.γ - (u y) ^ p.γ|)
        ≤ 1 / 2 * (2 * (L * s0) + 4 * (M ^ p.γ * (Real.exp R * Real.exp (-R')))) :=
      mul_le_mul_of_nonneg_left hsplit (by norm_num)
    refine le_trans h2 (le_of_eq ?_)
    rw [hK]; ring
  -- Inner term `≤ ε/2`: `L s0 ≤ (L+1) s0 = ε/2`.
  have hinner_le : L * s0 ≤ ε / 2 := by
    have hstep : L * s0 ≤ (L + 1) * s0 :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hs0pos)
    have heq : (L + 1) * s0 = ε / 2 := by rw [hs0def]; field_simp
    linarith [hstep, heq.le, heq.ge]
  -- Tail strict.
  have htail_lt : K * Real.exp (-R') < ε / 2 := htailR'
  calc |deriv (frozenElliptic p (seq n)) x - deriv (frozenElliptic p u) x|
      ≤ L * s0 + K * Real.exp (-R') := hchain
    _ < ε / 2 + ε / 2 := by linarith [hinner_le, htail_lt]
    _ = ε := by ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The frozen elliptic values obey the same exponential-kernel difference
bound as their derivatives. -/
theorem frozenElliptic_diff_abs_le
    (p : CMParams) {u v : ℝ → ℝ}
    (hu : IsCUnifBdd u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hv : IsCUnifBdd v) (hv_nonneg : ∀ x, 0 ≤ v x) (x : ℝ) :
    |frozenElliptic p u x - frozenElliptic p v x| ≤
      1 / 2 * ∫ y, Real.exp (-|x - y|) *
        |(u y) ^ p.γ - (v y) ^ p.γ| := by
  have hgu : IsCUnifBdd (fun y => (u y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu hu_nonneg
  have hgv : IsCUnifBdd (fun y => (v y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hv hv_nonneg
  have hintu : Integrable
      (fun y => Real.exp (-1 * |x - y|) * (u y) ^ p.γ) :=
    by simpa [Real.sqrt_one] using
      (Psi_kernel_integrable_of_isCUnifBdd one_pos hgu x)
  have hintv : Integrable
      (fun y => Real.exp (-1 * |x - y|) * (v y) ^ p.γ) :=
    by simpa [Real.sqrt_one] using
      (Psi_kernel_integrable_of_isCUnifBdd one_pos hgv x)
  have hdiff :
      frozenElliptic p u x - frozenElliptic p v x =
        1 / 2 * ∫ y, Real.exp (-|x - y|) *
          ((u y) ^ p.γ - (v y) ^ p.γ) := by
    rw [frozenElliptic_eq_kernel_integral,
      frozenElliptic_eq_kernel_integral, ← mul_sub]
    rw [← integral_sub hintu hintv]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    have hexp : Real.exp (-1 * |x - y|) = Real.exp (-|x - y|) := by
      congr 1
      ring
    rw [hexp]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hdiff_cunif :
      IsCUnifBdd (fun y => (u y) ^ p.γ - (v y) ^ p.γ) := by
    refine ⟨hgu.1.sub hgv.1, ?_⟩
    rcases hgu.2 with ⟨Bu, hBu⟩
    rcases hgv.2 with ⟨Bv, hBv⟩
    exact ⟨Bu + Bv, fun y =>
      le_trans (abs_sub _ _) (add_le_add (hBu y) (hBv y))⟩
  have habs_cunif :
      IsCUnifBdd (fun y => |(u y) ^ p.γ - (v y) ^ p.γ|) := by
    refine ⟨hdiff_cunif.1.abs, ?_⟩
    rcases hdiff_cunif.2 with ⟨B, hB⟩
    exact ⟨B, fun y => by simpa using hB y⟩
  have henv_int : Integrable
      (fun y => Real.exp (-|x - y|) *
        |(u y) ^ p.γ - (v y) ^ p.γ|) := by
    rcases habs_cunif.2 with ⟨B, hB⟩
    have hdom : Integrable (fun y => Real.exp (-|x - y|) * B) :=
      (exp_neg_abs_sub_integrable x).mul_const B
    have hmeas : AEStronglyMeasurable
        (fun y => Real.exp (-|x - y|) *
          |(u y) ^ p.γ - (v y) ^ p.γ|) volume :=
      ((by fun_prop : Continuous fun y : ℝ =>
          Real.exp (-|x - y|)).aestronglyMeasurable).mul
        habs_cunif.1.aestronglyMeasurable
    refine Integrable.mono' hdom hmeas (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
    exact mul_le_mul_of_nonneg_left (by simpa only [abs_abs] using hB y)
      (Real.exp_nonneg _)
  calc
    |∫ y, Real.exp (-|x - y|) *
        ((u y) ^ p.γ - (v y) ^ p.γ)|
        = ‖∫ y, Real.exp (-|x - y|) *
            ((u y) ^ p.γ - (v y) ^ p.γ)‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖Real.exp (-|x - y|) *
          ((u y) ^ p.γ - (v y) ^ p.γ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y, Real.exp (-|x - y|) *
          |(u y) ^ p.γ - (v y) ^ p.γ| := by
        apply integral_congr_ae
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
/-- Local-uniform continuous dependence of the frozen elliptic value on a
trapped profile.  The proof reuses the same inner/tail kernel split as the
already proved derivative dependence. -/
theorem frozenEllipticDependence (p : CMParams) {κ M : ℝ} (hM : 0 ≤ M) :
    ∀ (seq : ℕ → ℝ → ℝ) (u : ℝ → ℝ),
      (∀ n, InMonotoneWaveTrapSet κ M (seq n)) →
      InMonotoneWaveTrapSet κ M u →
      LocallyUniformConverges seq u →
      LocallyUniformConverges (fun n => frozenElliptic p (seq n))
        (frozenElliptic p u) := by
  intro seq u hseq hu hconv
  have hu_cunif : IsCUnifBdd u := hu.trap.cunif_bdd
  have hu_nn : ∀ x, 0 ≤ u x := hu.nonneg
  have hu_le : ∀ x, u x ≤ M := hu.le_M
  have hsn_cunif : ∀ n, IsCUnifBdd (seq n) :=
    fun n => (hseq n).trap.cunif_bdd
  have hsn_nn : ∀ n x, 0 ≤ seq n x := fun n => (hseq n).nonneg
  have hsn_le : ∀ n x, seq n x ≤ M := fun n => (hseq n).le_M
  set L := rpowLip p.γ M
  have hL0 : 0 ≤ L := rpowLip_nonneg p.hγ hM
  intro R hR ε hε
  set K : ℝ := 2 * M ^ p.γ * Real.exp R
  have hK0 : 0 ≤ K := by positivity
  have hexp0 : Tendsto (fun R' : ℝ => Real.exp (-R')) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have htail_small : ∀ᶠ R' : ℝ in atTop,
      K * Real.exp (-R') < ε / 2 := by
    have hKtail : Tendsto (fun R' : ℝ => K * Real.exp (-R')) atTop (𝓝 0) := by
      simpa using hexp0.const_mul K
    exact hKtail.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨R', htailR', hRR'⟩ :=
    (htail_small.and (eventually_ge_atTop R)).exists
  have hR'0 : 0 < R' := lt_of_lt_of_le hR hRR'
  have hLp1 : 0 < L + 1 := by linarith
  let s0 : ℝ := ε / (2 * (L + 1))
  have hs0 : 0 < s0 := by dsimp [s0]; positivity
  filter_upwards [hconv R' hR'0 s0 hs0] with n hn
  intro x hx
  have hs_bd : ∀ y ∈ Set.Icc (-R') R', |seq n y - u y| ≤ s0 :=
    fun y hy => (hn y hy).le
  have habs := frozenElliptic_diff_abs_le p
    (hsn_cunif n) (hsn_nn n) hu_cunif hu_nn x
  have hsplit := deriv_diff_integral_split_le p
    (M := M) (R := R) (R' := R') (s := s0)
    hM (hsn_nn n) (hsn_le n) hu_nn hu_le hs_bd hR hRR' hx
    (hsn_cunif n) hu_cunif
  have hchain :
      |frozenElliptic p (seq n) x - frozenElliptic p u x| ≤
        L * s0 + K * Real.exp (-R') := by
    refine le_trans habs ?_
    have h2 := mul_le_mul_of_nonneg_left hsplit
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc
      1 / 2 * ∫ y, Real.exp (-|x - y|) *
            |(seq n y) ^ p.γ - (u y) ^ p.γ|
          ≤ 1 / 2 *
              (2 * (rpowLip p.γ M * s0) +
                4 * (M ^ p.γ * (Real.exp R * Real.exp (-R')))) := h2
      _ = L * s0 + K * Real.exp (-R') := by
        dsimp [L, K]
        ring
  have hinner_le : L * s0 ≤ ε / 2 := by
    have hstep : L * s0 ≤ (L + 1) * s0 :=
      mul_le_mul_of_nonneg_right (by linarith) hs0.le
    have heq : (L + 1) * s0 = ε / 2 := by
      dsimp [s0]
      field_simp [ne_of_gt hLp1]
    linarith
  calc
    |frozenElliptic p (seq n) x - frozenElliptic p u x|
        ≤ L * s0 + K * Real.exp (-R') := hchain
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyUniformConverges
theorem add {fs gs : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f)
    (hg : LocallyUniformConverges gs g) :
    LocallyUniformConverges (fun n x => fs n x + gs n x)
      (fun x => f x + g x) := by
  intro R hR ε hε
  have hε2 : 0 < ε / 2 := by linarith
  filter_upwards [hf R hR (ε / 2) hε2, hg R hR (ε / 2) hε2] with n hfn hgn
  intro x hx
  have hf' := hfn x hx
  have hg' := hgn x hx
  calc
    |(fs n x + gs n x) - (f x + g x)|
        = |(fs n x - f x) + (gs n x - g x)| := by ring_nf
    _ ≤ |fs n x - f x| + |gs n x - g x| := abs_add_le _ _
    _ < ε := by linarith
theorem neg {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f) :
    LocallyUniformConverges (fun n x => -fs n x) (fun x => -f x) := by
  intro R hR ε hε
  filter_upwards [hf R hR ε hε] with n hn
  intro x hx
  calc
    |-fs n x - -f x| = |-(fs n x - f x)| := by ring_nf
    _ = |fs n x - f x| := abs_neg _
    _ < ε := hn x hx
theorem sub {fs gs : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f)
    (hg : LocallyUniformConverges gs g) :
    LocallyUniformConverges (fun n x => fs n x - gs n x)
      (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
theorem const_mul (a : ℝ) {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f) :
    LocallyUniformConverges (fun n x => a * fs n x) (fun x => a * f x) := by
  intro R hR ε hε
  let δ : ℝ := ε / (|a| + 1)
  have hden : 0 < |a| + 1 := by nlinarith [abs_nonneg a]
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [hf R hR δ hδ] with n hn
  intro x hx
  have hsmall := hn x hx
  have hle : |a| * |fs n x - f x| ≤ |a| * δ :=
    mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg a)
  have hlt : |a| * δ < (|a| + 1) * δ :=
    mul_lt_mul_of_pos_right (by linarith) hδ
  calc
    |a * fs n x - a * f x| = |a| * |fs n x - f x| := by
      rw [← mul_sub, abs_mul]
    _ < (|a| + 1) * δ := lt_of_le_of_lt hle hlt
    _ = ε := by
      unfold δ
      field_simp [ne_of_gt hden]
theorem const_sub {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (a : ℝ)
    (hf : LocallyUniformConverges fs f) :
    LocallyUniformConverges (fun n x => a - fs n x) (fun x => a - f x) := by
  have hconst : LocallyUniformConverges (fun _ x => a) (fun x => a) := by
    intro R hR ε hε
    exact Eventually.of_forall fun _ x _ => by simpa using hε
  exact hconst.sub hf
end LocallyUniformConverges
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyBoundedOnCompacts
theorem const (a : ℝ) : LocallyBoundedOnCompacts (fun _ => a) := by
  intro R hR
  exact ⟨|a|, abs_nonneg a, fun _ _ => le_rfl⟩
theorem add {f g : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) (hg : LocallyBoundedOnCompacts g) :
    LocallyBoundedOnCompacts (fun x => f x + g x) := by
  intro R hR
  obtain ⟨Bf, hBf0, hBf⟩ := hf R hR
  obtain ⟨Bg, hBg0, hBg⟩ := hg R hR
  refine ⟨Bf + Bg, by linarith, ?_⟩
  intro x hx
  calc
    |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ Bf + Bg := add_le_add (hBf x hx) (hBg x hx)
theorem neg {f : ℝ → ℝ} (hf : LocallyBoundedOnCompacts f) :
    LocallyBoundedOnCompacts (fun x => -f x) := by
  intro R hR
  obtain ⟨B, hB0, hB⟩ := hf R hR
  exact ⟨B, hB0, fun x hx => by simpa using hB x hx⟩
theorem sub {f g : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) (hg : LocallyBoundedOnCompacts g) :
    LocallyBoundedOnCompacts (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
theorem const_mul (a : ℝ) {f : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) :
    LocallyBoundedOnCompacts (fun x => a * f x) := by
  intro R hR
  obtain ⟨B, hB0, hB⟩ := hf R hR
  refine ⟨|a| * B, mul_nonneg (abs_nonneg a) hB0, ?_⟩
  intro x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg a)
theorem mul {f g : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) (hg : LocallyBoundedOnCompacts g) :
    LocallyBoundedOnCompacts (fun x => f x * g x) := by
  intro R hR
  obtain ⟨Bf, hBf0, hBf⟩ := hf R hR
  obtain ⟨Bg, hBg0, hBg⟩ := hg R hR
  refine ⟨Bf * Bg, mul_nonneg hBf0 hBg0, ?_⟩
  intro x hx
  rw [abs_mul]
  exact mul_le_mul (hBf x hx) (hBg x hx) (abs_nonneg _) hBf0
theorem const_sub (a : ℝ) {f : ℝ → ℝ}
    (hf : LocallyBoundedOnCompacts f) :
    LocallyBoundedOnCompacts (fun x => a - f x) := by
  exact (LocallyBoundedOnCompacts.const a).sub hf
end LocallyBoundedOnCompacts
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyUniformConverges
theorem mul {fs gs : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : LocallyUniformConverges fs f)
    (hg : LocallyUniformConverges gs g)
    (hfb : LocallyBoundedOnCompacts f)
    (hgb : LocallyBoundedOnCompacts g) :
    LocallyUniformConverges (fun n x => fs n x * gs n x)
      (fun x => f x * g x) := by
  intro R hR ε hε
  obtain ⟨Bf, hBf0, hBf⟩ := hfb R hR
  obtain ⟨Bg, hBg0, hBg⟩ := hgb R hR
  let δ : ℝ := ε / (2 * (Bg + Bf + 1))
  have hden : 0 < 2 * (Bg + Bf + 1) := by nlinarith
  have hδ : 0 < δ := div_pos hε hden
  filter_upwards [hf R hR δ hδ, hg R hR δ hδ, hg R hR 1 zero_lt_one]
    with n hfn hgn hg1
  intro x hx
  have hfsmall := hfn x hx
  have hgsmall := hgn x hx
  have hgsmall1 := hg1 x hx
  have hgs_bound : |gs n x| ≤ Bg + 1 := by
    calc
      |gs n x| = |g x + (gs n x - g x)| := by ring_nf
      _ ≤ |g x| + |gs n x - g x| := abs_add_le _ _
      _ ≤ Bg + 1 := by linarith [hBg x hx, hgsmall1.le]
  have hmain :
      |fs n x * gs n x - f x * g x|
        ≤ |fs n x - f x| * |gs n x| + |f x| * |gs n x - g x| := by
    calc
      |fs n x * gs n x - f x * g x|
          = |(fs n x - f x) * gs n x + f x * (gs n x - g x)| := by ring_nf
      _ ≤ |(fs n x - f x) * gs n x| + |f x * (gs n x - g x)| :=
        abs_add_le _ _
      _ = |fs n x - f x| * |gs n x| + |f x| * |gs n x - g x| := by
        rw [abs_mul, abs_mul]
  have hterm₁ :
      |fs n x - f x| * |gs n x| ≤ δ * (Bg + 1) :=
    mul_le_mul hfsmall.le hgs_bound (abs_nonneg _) hδ.le
  have hterm₂ : |f x| * |gs n x - g x| ≤ Bf * δ :=
    mul_le_mul (hBf x hx) hgsmall.le (abs_nonneg _) hBf0
  have hsum :
      δ * (Bg + 1) + Bf * δ ≤ δ * (Bg + Bf + 1) := by
    ring_nf
    exact le_rfl
  calc
    |fs n x * gs n x - f x * g x|
        ≤ |fs n x - f x| * |gs n x| + |f x| * |gs n x - g x| := hmain
    _ ≤ δ * (Bg + 1) + Bf * δ := add_le_add hterm₁ hterm₂
    _ ≤ δ * (Bg + Bf + 1) := hsum
    _ < ε := by
      unfold δ
      have hpos : 0 < Bg + Bf + 1 := by nlinarith
      field_simp [ne_of_gt hden]
      nlinarith
end LocallyUniformConverges
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyBoundedOnCompacts
theorem of_global_bound {f : ℝ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B) :
    LocallyBoundedOnCompacts f := by
  intro R hR
  exact ⟨B, hB0, fun x _ => hB x⟩
end LocallyBoundedOnCompacts
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyUniformConverges
theorem rpow_of_nonneg_le
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a M : ℝ}
    (ha : 0 ≤ a) (_hM : 0 ≤ M)
    (h : LocallyUniformConverges fs f)
    (hfs0 : ∀ n x, 0 ≤ fs n x) (hfsM : ∀ n x, fs n x ≤ M)
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    LocallyUniformConverges
      (fun n x => (fs n x) ^ a) (fun x => (f x) ^ a) := by
  intro R hR ε hε
  have hcont : Continuous (fun s : ℝ => s ^ a) :=
    Real.continuous_rpow_const ha
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (0 : ℝ) M) hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδpow⟩ := huc ε hε
  filter_upwards [h R hR δ hδ] with n hn
  intro x hx
  have hfs_mem : fs n x ∈ Set.Icc (0 : ℝ) M :=
    ⟨hfs0 n x, hfsM n x⟩
  have hf_mem : f x ∈ Set.Icc (0 : ℝ) M :=
    ⟨hf0 x, hfM x⟩
  have hdist : dist (fs n x) (f x) < δ := by
    simpa [Real.dist_eq] using hn x hx
  have hpow := hδpow (fs n x) hfs_mem (f x) hf_mem hdist
  simpa [Real.dist_eq] using hpow
end LocallyUniformConverges
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set
open Chemotaxis

theorem solution
    (p : CMParams) {c lam M κ : ℝ}
    {us Zs Ws : ℕ → ℝ → ℝ} {u Z W : ℝ → ℝ}
    (hM : 0 < M)
    (husTrap : ∀ n, InMonotoneWaveTrapSet κ M (us n))
    (huTrap : InMonotoneWaveTrapSet κ M u)
    (hWs0 : ∀ n x, 0 ≤ Ws n x) (hWsM : ∀ n x, Ws n x ≤ M)
    (hW0 : ∀ x, 0 ≤ W x) (hWM : ∀ x, W x ≤ M)
    (hus : LocallyUniformConverges us u)
    (hZs : LocallyUniformConverges Zs Z)
    (hWs : LocallyUniformConverges Ws W)
    (hWds : LocallyUniformConverges
      (fun n x => deriv (Ws n) x) (fun x => deriv W x))
    (hbddDerivW : LocallyBoundedOnCompacts (fun x => deriv W x)) :
    LocallyUniformConverges
      (fun n => paperStepSource p c lam (us n) (Zs n) (Ws n))
      (paperStepSource p c lam u Z W) := by
  have hM0 : 0 ≤ M := hM.le
  have hV : LocallyUniformConverges
      (fun n => frozenElliptic p (us n)) (frozenElliptic p u) :=
    frozenEllipticDependence p hM0 us u husTrap huTrap hus
  have hVd : LocallyUniformConverges
      (fun n x => deriv (frozenElliptic p (us n)) x)
      (fun x => deriv (frozenElliptic p u) x) :=
    frozenEllipticDerivDependence p hM0 us u husTrap huTrap hus
  have hpowM1 : LocallyUniformConverges
      (fun n x => (Ws n x) ^ (p.m - 1))
      (fun x => (W x) ^ (p.m - 1)) :=
    hWs.rpow_of_nonneg_le (by linarith [p.hm]) hM0 hWs0 hWsM hW0 hWM
  have hpowA : LocallyUniformConverges
      (fun n x => (Ws n x) ^ p.α) (fun x => (W x) ^ p.α) :=
    hWs.rpow_of_nonneg_le (by linarith [p.hα]) hM0 hWs0 hWsM hW0 hWM
  have hpowMG : LocallyUniformConverges
      (fun n x => (Ws n x) ^ (p.m + p.γ - 1))
      (fun x => (W x) ^ (p.m + p.γ - 1)) :=
    hWs.rpow_of_nonneg_le (by linarith [p.hm, p.hγ]) hM0
      hWs0 hWsM hW0 hWM
  have hbddW : LocallyBoundedOnCompacts W :=
    LocallyBoundedOnCompacts.of_global_bound hM0 (fun x => by
      rw [abs_of_nonneg (hW0 x)]
      exact hWM x)
  have hMγ0 : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM0 p.γ
  have hbddV : LocallyBoundedOnCompacts (frozenElliptic p u) :=
    LocallyBoundedOnCompacts.of_global_bound hMγ0 (fun x => by
      rw [abs_of_nonneg (frozenElliptic_nonneg p huTrap.nonneg x)]
      exact frozenElliptic_le_rpow_of_inWaveTrapSet p hM huTrap.trap x)
  have hbddVd : LocallyBoundedOnCompacts
      (fun x => deriv (frozenElliptic p u) x) :=
    LocallyBoundedOnCompacts.of_global_bound hMγ0 (fun x =>
      le_trans
        (frozenElliptic_deriv_abs_le p huTrap.trap.cunif_bdd huTrap.nonneg x)
        (frozenElliptic_le_rpow_of_inWaveTrapSet p hM huTrap.trap x))
  have hMm10 : 0 ≤ M ^ (p.m - 1) := Real.rpow_nonneg hM0 _
  have hbddPowM1 : LocallyBoundedOnCompacts
      (fun x => (W x) ^ (p.m - 1)) :=
    LocallyBoundedOnCompacts.of_global_bound hMm10 (fun x => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hW0 x) _)]
      exact Real.rpow_le_rpow (hW0 x) (hWM x) (by linarith [p.hm]))
  have hMα0 : 0 ≤ M ^ p.α := Real.rpow_nonneg hM0 _
  have hbddPowA : LocallyBoundedOnCompacts (fun x => (W x) ^ p.α) :=
    LocallyBoundedOnCompacts.of_global_bound hMα0 (fun x => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hW0 x) _)]
      exact Real.rpow_le_rpow (hW0 x) (hWM x) (by linarith [p.hα]))
  have hMmg0 : 0 ≤ M ^ (p.m + p.γ - 1) := Real.rpow_nonneg hM0 _
  have hbddPowMG : LocallyBoundedOnCompacts
      (fun x => (W x) ^ (p.m + p.γ - 1)) :=
    LocallyBoundedOnCompacts.of_global_bound hMmg0 (fun x => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hW0 x) _)]
      exact Real.rpow_le_rpow (hW0 x) (hWM x)
        (by linarith [p.hm, p.hγ]))
  have hVdWd : LocallyUniformConverges
      (fun n x => deriv (frozenElliptic p (us n)) x * deriv (Ws n) x)
      (fun x => deriv (frozenElliptic p u) x * deriv W x) :=
    hVd.mul hWds hbddVd hbddDerivW
  have hbddVdWd : LocallyBoundedOnCompacts
      (fun x => deriv (frozenElliptic p u) x * deriv W x) :=
    hbddVd.mul hbddDerivW
  have hchemCore : LocallyUniformConverges
      (fun n => paperWaveChemCore p (us n) (Ws n))
      (paperWaveChemCore p u W) := by
    have hmul := hpowM1.mul hVdWd hbddPowM1 hbddVdWd
    have hsimpa := hmul
    exact hsimpa
  have hchem : LocallyUniformConverges
      (fun n => paperWaveChemTerm p (us n) (Ws n))
      (paperWaveChemTerm p u W) := by
    have hsimpa := hchemCore.const_mul (-(p.χ * p.m))
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  have hpowM1V : LocallyUniformConverges
      (fun n x => (Ws n x) ^ (p.m - 1) * frozenElliptic p (us n) x)
      (fun x => (W x) ^ (p.m - 1) * frozenElliptic p u x) :=
    hpowM1.mul hV hbddPowM1 hbddV
  have hleft : LocallyUniformConverges
      (fun n x => 1 - p.χ *
        ((Ws n x) ^ (p.m - 1) * frozenElliptic p (us n) x))
      (fun x => 1 - p.χ * ((W x) ^ (p.m - 1) * frozenElliptic p u x)) :=
    hpowM1V.const_mul p.χ |>.const_sub 1
  have hright : LocallyUniformConverges
      (fun n x => (Ws n x) ^ p.α - p.χ * (Ws n x) ^ (p.m + p.γ - 1))
      (fun x => (W x) ^ p.α - p.χ * (W x) ^ (p.m + p.γ - 1)) :=
    hpowA.sub (hpowMG.const_mul p.χ)
  have hbracket : LocallyUniformConverges
      (fun n => paperWaveReactionBracket p (us n) (Ws n))
      (paperWaveReactionBracket p u W) := by
    have hsimpa := hleft.sub hright
    exact hsimpa
  have hbddM1V : LocallyBoundedOnCompacts
      (fun x => (W x) ^ (p.m - 1) * frozenElliptic p u x) :=
    hbddPowM1.mul hbddV
  have hbddLeft : LocallyBoundedOnCompacts
      (fun x => 1 - p.χ * ((W x) ^ (p.m - 1) * frozenElliptic p u x)) :=
    (hbddM1V.const_mul p.χ).const_sub 1
  have hbddRight : LocallyBoundedOnCompacts
      (fun x => (W x) ^ p.α - p.χ * (W x) ^ (p.m + p.γ - 1)) :=
    hbddPowA.sub (hbddPowMG.const_mul p.χ)
  have hbddBracket : LocallyBoundedOnCompacts
      (paperWaveReactionBracket p u W) := by
    have hsimpa := hbddLeft.sub hbddRight
    exact hsimpa
  have hreaction : LocallyUniformConverges
      (fun n => paperWaveReactionTerm p (us n) (Ws n))
      (paperWaveReactionTerm p u W) := by
    have hmul := hWs.mul hbracket hbddW hbddBracket
    have hsimpa := hmul
    exact hsimpa
  have hnonlinear : LocallyUniformConverges
      (fun n x => paperWaveChemTerm p (us n) (Ws n) x +
        paperWaveReactionTerm p (us n) (Ws n) x)
      (fun x => paperWaveChemTerm p u W x + paperWaveReactionTerm p u W x) :=
    hchem.add hreaction
  have hlinear : LocallyUniformConverges
      (fun n x => lam * Zs n x) (fun x => lam * Z x) :=
    hZs.const_mul lam
  have hsum := hnonlinear.add hlinear
  have hseqEq :
      (fun n => paperStepSource p c lam (us n) (Zs n) (Ws n)) =
        fun n x => paperWaveChemTerm p (us n) (Ws n) x +
          paperWaveReactionTerm p (us n) (Ws n) x + lam * Zs n x := by
    funext n x
    unfold paperStepSource paperStepNonlinearity paperWaveChemTerm
      paperWaveChemCore paperWaveReactionTerm paperWaveReactionBracket
    ring
  have hlimitEq : paperStepSource p c lam u Z W =
      fun x => paperWaveChemTerm p u W x +
        paperWaveReactionTerm p u W x + lam * Z x := by
    funext x
    unfold paperStepSource paperStepNonlinearity paperWaveChemTerm
      paperWaveChemCore paperWaveReactionTerm paperWaveReactionBracket
    ring
  rw [hseqEq, hlimitEq]
  exact hsum
