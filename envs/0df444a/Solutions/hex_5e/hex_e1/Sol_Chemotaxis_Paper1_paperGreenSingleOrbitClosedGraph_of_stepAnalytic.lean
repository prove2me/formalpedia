-- Prove2me | solution 1 for Chemotaxis.Paper1.paperGreenSingleOrbitClosedGraph_of_stepAnalytic
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:17:42.729341+00:00
-- url     : https://prove2.me/submissions/e1789f88-34ce-4d95-8559-5ec71a1eadf4

import Definitions.hex_07.hex_c7.Def_Chemotaxis_Paper1_WavePaperRotheCompactness
import Definitions.hex_72.hex_5e.Def_Chemotaxis_Paper1_WaveRotheSchauderData
import Mathlib
import Theorems.hex_11.hex_0d.Thm_Chemotaxis_Paper1_frozenElliptic_tendsto_atBot_of_profile_tendsto
import Theorems.hex_44.hex_46.Thm_Chemotaxis_Paper1_paperStepSource_locallyUniform_nonDiagonal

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
theorem LocallyUniformConverges.comp_strictMono
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {subseq : ℕ → ℕ}
    (h : LocallyUniformConverges fs f) (hsubseq : StrictMono subseq) :
    LocallyUniformConverges (fun n => fs (subseq n)) f := by
  intro R hR ε hε
  exact hsubseq.tendsto_atTop.eventually (h R hR ε hε)
end
end Chemotaxis.Paper1
end

section
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- A clean uniform-from-pointwise+equiLipschitz lemma (the bespoke finite-grid
`ε/3`).  We use an integer grid of spacing `η = ε/(3Λ)` (or any positive spacing
if `Λ = 0`); the `Int.floor` snaps each `x ∈ [−R,R]` to the nearest grid node. -/
theorem locallyUniform_of_pointwise_of_equiLipschitz
    {z : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hpt : ∀ x, Tendsto (fun k => z k x) atTop (𝓝 (f x)))
    (hzL : ∀ k, ∀ x y, |z k x - z k y| ≤ Λ * |x - y|)
    (hfL : ∀ x y, |f x - f y| ≤ Λ * |x - y|) :
    LocallyUniformConverges z f := by
  intro R hR ε hε
  -- grid spacing η > 0 with Λ·η ≤ ε/3
  set η : ℝ := ε / (3 * (Λ + 1)) with hη_def
  have hη_pos : 0 < η := by
    rw [hη_def]
    apply div_pos hε
    positivity
  have hΛη : Λ * η ≤ ε / 3 := by
    have h3 : (0:ℝ) < 3 * (Λ + 1) := by positivity
    have hηeq : η = ε / (3 * (Λ + 1)) := hη_def
    have hηval : Λ * η = Λ * ε / (3 * (Λ + 1)) := by rw [hηeq]; ring
    rw [hηval, div_le_iff₀ h3]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    nlinarith [hΛ, hε]
  -- the finite set of grid nodes covering [−R,R]: g i = -R + i·η, i ∈ Finset.range (Nnode+1)
  obtain ⟨Nnode, hNnode⟩ := exists_nat_gt (2 * R / η)
  -- node positions
  set node : ℕ → ℝ := fun i => -R + (i : ℝ) * η with hnode_def
  -- every x ∈ [−R,R] is within η of some node i ≤ Nnode
  have hcover : ∀ x ∈ Set.Icc (-R) R, ∃ i : ℕ, i ≤ Nnode ∧ |x - node i| ≤ η := by
    intro x hx
    rw [Set.mem_Icc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    -- i = ⌊(x+R)/η⌋
    set t : ℝ := (x + R) / η with ht_def
    have ht_nonneg : 0 ≤ t := by
      rw [ht_def]; apply div_nonneg _ hη_pos.le; linarith
    set i : ℕ := ⌊t⌋₊ with hi_def
    refine ⟨i, ?_, ?_⟩
    · -- i ≤ Nnode
      have hi_le_t : (i : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_le : t ≤ 2 * R / η := by
        rw [ht_def]
        have hnum : x + R ≤ 2 * R := by nlinarith [hx2]
        gcongr
      have hiR : (i : ℝ) < (Nnode : ℝ) := lt_of_le_of_lt (le_trans hi_le_t ht_le) hNnode
      have : i < Nnode := by exact_mod_cast hiR
      exact le_of_lt this
    · -- |x - node i| ≤ η : i = ⌊t⌋, so x+R ∈ [iη, (i+1)η)
      have hi_le_t : (i : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_lt : t < (i : ℝ) + 1 := Nat.lt_floor_add_one t
      have hlow : (i : ℝ) * η ≤ x + R := by
        have := mul_le_mul_of_nonneg_right hi_le_t hη_pos.le
        rwa [ht_def, div_mul_cancel₀ _ (ne_of_gt hη_pos)] at this
      have hhigh : x + R < ((i : ℝ) + 1) * η := by
        have := (mul_lt_mul_of_pos_right ht_lt hη_pos)
        rwa [ht_def, div_mul_cancel₀ _ (ne_of_gt hη_pos)] at this
      rw [hnode_def]
      rw [abs_le]
      constructor <;> [nlinarith [hlow]; nlinarith [hhigh]]
  -- For each node i ≤ Nnode, pointwise convergence gives N_i with |z k (node i) - f (node i)| < ε/3
  have hpt3 : ∀ i : ℕ, ∀ᶠ k in atTop, |z k (node i) - f (node i)| < ε / 3 := by
    intro i
    -- turn tendsto into |·| < ε/3
    have h2 := Metric.tendsto_atTop.mp (hpt (node i)) (ε/3) (by linarith)
    obtain ⟨N, hN⟩ := h2
    rw [eventually_atTop]
    exact ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩
  -- common N over the finite node set {0,…,Nnode}
  have hfin : ∀ᶠ k in atTop, ∀ i : ℕ, i ≤ Nnode → |z k (node i) - f (node i)| < ε / 3 := by
    have : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (Nnode + 1),
        |z k (node i) - f (node i)| < ε / 3 := by
      apply (eventually_all_finset (Finset.range (Nnode + 1))).mpr
      intro i _; exact hpt3 i
    filter_upwards [this] with k hk i hi
    exact hk i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  -- finish: ε/3 triangle
  filter_upwards [hfin] with k hk x hx
  obtain ⟨i, hi_le, hxnode⟩ := hcover x hx
  have hnode_conv := hk i hi_le
  -- |z k x − f x| ≤ |z k x − z k node| + |z k node − f node| + |f node − f x|
  have hΛstep : Λ * |x - node i| ≤ ε / 3 :=
    le_trans (by gcongr) hΛη
  have hΛstep' : Λ * |node i - x| ≤ ε / 3 := by
    rw [abs_sub_comm]; exact hΛstep
  have hL1 : |z k x - z k (node i)| ≤ ε / 3 :=
    le_trans (hzL k x (node i)) hΛstep
  have hL3 : |f (node i) - f x| ≤ ε / 3 :=
    le_trans (hfL (node i) x) hΛstep'
  have htri1 : |z k x - f x|
      ≤ |z k x - z k (node i)| + |z k (node i) - f (node i)| + |f (node i) - f x| := by
    have e : z k x - f x
        = (z k x - z k (node i)) + (z k (node i) - f (node i)) + (f (node i) - f x) := by
      ring
    rw [e]
    calc |(z k x - z k (node i)) + (z k (node i) - f (node i)) + (f (node i) - f x)|
        ≤ |(z k x - z k (node i)) + (z k (node i) - f (node i))| + |f (node i) - f x| :=
          abs_add_le _ _
      _ ≤ |z k x - z k (node i)| + |z k (node i) - f (node i)| + |f (node i) - f x| := by
          have := abs_add_le (z k x - z k (node i)) (z k (node i) - f (node i))
          linarith
  have : |z k x - z k (node i)| + |z k (node i) - f (node i)| + |f (node i) - f x|
      < ε := by linarith [hL1, hL3, hnode_conv]
  linarith [htri1, this]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set MeasureTheory
namespace Chemotaxis.Paper1
/-- A profile represented by a Green convolution of a continuous source is C²
for the purposes of the stationary Grönwall route. -/
theorem stationaryC2Regularity_of_greenRepresentation
    {c lam : ℝ} {U R : ℝ → ℝ}
    (hR_cont : Continuous R)
    (hRhi : ∀ x,
      IntegrableOn (gWeight (greenRootPlus c lam) R) (Ioi x))
    (hRlo : ∀ x,
      IntegrableOn (gWeight (greenRootMinus c lam) R) (Iic x))
    (hgreen : U = fun x => greenConv c lam R x) :
    Differentiable ℝ U ∧ Differentiable ℝ (deriv U) := by
  have hG_diff : Differentiable ℝ (greenConv c lam R) :=
    fun x =>
      (greenConv_hasDerivAt
        (c := c) (lam := lam) (H := R) hR_cont hRhi hRlo x).differentiableAt
  have hG_deriv_eq :
      deriv (greenConv c lam R) = fun x => greenConvDeriv c lam R x :=
    funext fun x =>
      (greenConv_hasDerivAt
        (c := c) (lam := lam) (H := R) hR_cont hRhi hRlo x).deriv
  have hGd_diff : Differentiable ℝ (deriv (greenConv c lam R)) := by
    rw [hG_deriv_eq]
    intro x
    exact (greenConvDeriv_hasDerivAt
      (c := c) (lam := lam) (H := R) hR_cont hRhi hRlo x).differentiableAt
  constructor
  · simpa [hgreen] using hG_diff
  · simpa [hgreen] using hGd_diff
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- **Loc-unif upgrade of the pointwise Helly limit (FULLY BUILT).**
Given a subsequence `gs ∘ subseq` converging pointwise to `g`, with the shared
uniform Lipschitz bound `Λ` on the iterates and on `g`, the committed
finite-grid lemma `locallyUniform_of_pointwise_of_equiLipschitz` upgrades the
convergence to local-uniform. -/
theorem locallyUniform_of_helly_pointwise
    {gs : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {subseq : ℕ → ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hpt : ∀ x, Tendsto (fun n => gs (subseq n) x) atTop (𝓝 (g x)))
    (hgsL : ∀ k, ∀ x y, |gs k x - gs k y| ≤ Λ * |x - y|)
    (hgL : ∀ x y, |g x - g y| ≤ Λ * |x - y|) :
    LocallyUniformConverges (fun n => gs (subseq n)) g :=
  locallyUniform_of_pointwise_of_equiLipschitz hΛ hpt
    (fun n => hgsL (subseq n)) hgL
end Chemotaxis.Paper1
end
end

section
open Filter Topology Set
namespace Chemotaxis.Paper1
/-- **Helly pointwise selection — PROVED.**
Discharges the carried `HellyPointwiseSelection Λ` hypothesis.  From any
uniformly `Λ`-Lipschitz, uniformly `Λ`-bounded sequence `gs`, a `StrictMono`
subsequence converges *pointwise at every real `x`* to a limit `g` inheriting the
Lipschitz bound `Λ`. -/
theorem helly_pointwise_selection (Λ : ℝ) : HellyPointwiseSelection Λ := by
  intro gs hLip hB
  -- diagonal subsequence converging at every rational
  obtain ⟨φ, hφ, f₀, hrat⟩ := helly_rational_diagonal gs hB
  -- a nonnegative Lipschitz constant is needed for the squeeze
  have hΛ0 : 0 ≤ Λ := le_trans (abs_nonneg _) (hB 0 0)
  -- STEP 1: the subsequence is `CauchySeq` at every real `x`
  have hcauchy : ∀ x : ℝ, CauchySeq (fun n => gs (φ n) x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    -- pick a rational `q` close to `x`: `|x - q| < ε / (4Λ + 4)`
    set δ : ℝ := ε / (4 * Λ + 4) with hδ
    have hden : (0 : ℝ) < 4 * Λ + 4 := by linarith
    have hδpos : 0 < δ := by positivity
    obtain ⟨q, hq⟩ := exists_rat_near x hδpos
    -- the rational sequence is itself Cauchy (it converges)
    have hqCauchy : CauchySeq (fun n => gs (φ n) (q : ℝ)) :=
      (hrat q).cauchySeq
    rw [Metric.cauchySeq_iff] at hqCauchy
    obtain ⟨N, hN⟩ := hqCauchy (ε / 3) (by linarith)
    refine ⟨N, ?_⟩
    intro m hm n hn
    -- the three-term Lipschitz squeeze
    have hxm : |gs (φ m) x - gs (φ m) (q : ℝ)| ≤ Λ * |x - q| := hLip (φ m) x q
    have hxn : |gs (φ n) x - gs (φ n) (q : ℝ)| ≤ Λ * |x - q| := hLip (φ n) x q
    have hmid : dist (gs (φ m) (q : ℝ)) (gs (φ n) (q : ℝ)) < ε / 3 := hN m hm n hn
    rw [Real.dist_eq] at hmid ⊢
    -- bound `Λ * |x - q|` by `ε / 4`
    have hLqbound : Λ * |x - q| ≤ ε / 4 := by
      have hqlt : |x - (q : ℝ)| < δ := hq
      have : Λ * |x - (q : ℝ)| ≤ Λ * δ := by
        apply mul_le_mul_of_nonneg_left (le_of_lt hqlt) hΛ0
      have hδeq : δ * (4 * Λ + 4) = ε := by
        rw [hδ]; field_simp
      have hΛδ : Λ * δ ≤ ε / 4 := by
        have hδ0 : 0 ≤ δ := hδpos.le
        nlinarith [hδeq, hδ0, hΛ0]
      linarith
    -- triangle inequality
    have htri : |gs (φ m) x - gs (φ n) x|
        ≤ |gs (φ m) x - gs (φ m) (q : ℝ)|
          + |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)|
          + |gs (φ n) (q : ℝ) - gs (φ n) x| := by
      calc |gs (φ m) x - gs (φ n) x|
          = |(gs (φ m) x - gs (φ m) (q : ℝ))
              + (gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ))
              + (gs (φ n) (q : ℝ) - gs (φ n) x)| := by ring_nf
        _ ≤ |(gs (φ m) x - gs (φ m) (q : ℝ))
              + (gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ))|
              + |gs (φ n) (q : ℝ) - gs (φ n) x| := abs_add_le _ _
        _ ≤ (|gs (φ m) x - gs (φ m) (q : ℝ)|
              + |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)|)
              + |gs (φ n) (q : ℝ) - gs (φ n) x| := by
              gcongr; exact abs_add_le _ _
    -- rewrite the last term as a flipped distance
    have hxn' : |gs (φ n) (q : ℝ) - gs (φ n) x| ≤ Λ * |x - q| := by
      rw [abs_sub_comm]; exact hxn
    have hmid' : |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)| < ε / 3 := hmid
    -- assemble: ≤ ε/4 + ε/3 + ε/4 < ε
    calc |gs (φ m) x - gs (φ n) x|
        ≤ |gs (φ m) x - gs (φ m) (q : ℝ)|
            + |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)|
            + |gs (φ n) (q : ℝ) - gs (φ n) x| := htri
      _ < ε / 4 + ε / 3 + ε / 4 := by
            have h1 : |gs (φ m) x - gs (φ m) (q : ℝ)| ≤ ε / 4 := le_trans hxm hLqbound
            have h3 : |gs (φ n) (q : ℝ) - gs (φ n) x| ≤ ε / 4 := le_trans hxn' hLqbound
            linarith
      _ ≤ ε := by linarith
  -- STEP 2: define the pointwise limit `g`
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  refine ⟨φ, hφ, g, hg, ?_⟩
  -- STEP 3: the Lipschitz bound passes to the limit
  intro x y
  have htend : Tendsto (fun n => |gs (φ n) x - gs (φ n) y|) atTop
      (𝓝 (|g x - g y|)) := by
    have := ((hg x).sub (hg y)).abs
    simpa using this
  refine le_of_tendsto htend ?_
  filter_upwards with n
  exact hLip (φ n) x y
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyUniformConverges
theorem const (f : ℝ → ℝ) :
    LocallyUniformConverges (fun _ => f) f := by
  intro R hR ε hε
  exact Eventually.of_forall fun _ x _ => by simpa using hε
theorem tendstoLocallyUniformlyOn_univ
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : LocallyUniformConverges fs f) :
    TendstoLocallyUniformlyOn fs f atTop (Set.univ : Set ℝ) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _hx
  let R : ℝ := |x| + 1
  have hR : 0 < R := by
    dsimp [R]
    nlinarith [abs_nonneg x]
  refine ⟨Metric.ball x 1, ?_, ?_⟩
  · simpa [nhdsWithin_univ] using Metric.ball_mem_nhds x zero_lt_one
  filter_upwards [h R hR ε hε] with n hn
  intro y hy
  have hy_dist : |y - x| < 1 := by
    simpa [Real.dist_eq] using hy
  have hy_abs_lt : |y| < R := by
    have htri : |y| ≤ |y - x| + |x| := by
      calc
        |y| = |(y - x) + x| := by ring_nf
        _ ≤ |y - x| + |x| := abs_add_le _ _
    calc
      |y| ≤ |y - x| + |x| := htri
      _ < 1 + |x| := by linarith
      _ = R := by ring
  have hyR : y ∈ Set.Icc (-R) R := abs_le.mp hy_abs_lt.le
  simpa [Real.dist_eq, abs_sub_comm] using hn y hyR
end LocallyUniformConverges
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem paperStepSource_self_eq_crossSource
    {p : CMParams} {c lam : ℝ} {U : ℝ → ℝ}
    (hU_cunif : IsCUnifBdd U)
    (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_deriv : ∀ x, HasDerivAt U (deriv U x) x) :
    paperStepSource p c lam U U U = crossSource p lam U U U := by
  funext x
  have hU_pow_deriv : HasDerivAt (fun y => (U y) ^ p.m)
      (deriv U x * p.m * (U x) ^ (p.m - 1)) x :=
    (hU_deriv x).rpow_const (Or.inr p.hm)
  have hV'' := frozenElliptic_deriv_deriv_eq p hU_cunif hU_nonneg x
  have hV_deriv : HasDerivAt (deriv (frozenElliptic p U))
      (frozenElliptic p U x - (U x) ^ p.γ) x := by
    exact (frozenElliptic_deriv_differentiableAt p
      hU_cunif hU_nonneg x).hasDerivAt.congr_deriv hV''
  have hprod := hU_pow_deriv.mul hV_deriv
  have hflux_deriv :
      deriv (fun t => (U t) ^ p.m * deriv (frozenElliptic p U) t) x =
        deriv U x * p.m * (U x) ^ (p.m - 1) *
            deriv (frozenElliptic p U) x +
          (U x) ^ p.m * (frozenElliptic p U x - (U x) ^ p.γ) := by
    have hfun_eq :
        (fun t => (U t) ^ p.m * deriv (frozenElliptic p U) t) =
          (fun t => (U t) ^ p.m) * deriv (frozenElliptic p U) := by
      ext t
      simp [Pi.mul_apply]
    rw [hfun_eq]
    exact hprod.deriv
  have hpow_m : U x * (U x) ^ (p.m - 1) = (U x) ^ p.m :=
    mul_rpow_sub_one p.m p.hm (hU_nonneg x)
  have hpow_m' : (U x) ^ (p.m - 1) * U x = (U x) ^ p.m := by
    rw [mul_comm, hpow_m]
  have hmg : 1 ≤ p.m + p.γ := by linarith [p.hm, p.hγ]
  have hpow_mγ_sum :
      U x * (U x) ^ (p.m + p.γ - 1) = (U x) ^ (p.m + p.γ) :=
    mul_rpow_sub_one (p.m + p.γ) hmg (hU_nonneg x)
  have hpow_add :
      (U x) ^ (p.m + p.γ) = (U x) ^ p.m * (U x) ^ p.γ := by
    by_cases hx : U x = 0
    · have hm_pos : 0 < p.m := lt_of_lt_of_le zero_lt_one p.hm
      have hγ_pos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
      have hsum_pos : 0 < p.m + p.γ := by linarith
      simp [hx, ne_of_gt hm_pos, ne_of_gt hγ_pos, ne_of_gt hsum_pos]
    · have hxpos : 0 < U x :=
        lt_of_le_of_ne (hU_nonneg x) (fun h0 => hx h0.symm)
      rw [← Real.rpow_add hxpos]
  have hpow_mγ :
      U x * (U x) ^ (p.m + p.γ - 1) =
        (U x) ^ p.m * (U x) ^ p.γ := by
    rw [hpow_mγ_sum, hpow_add]
  have hpow_mγ' :
      (U x) ^ (p.m + p.γ - 1) * U x =
        (U x) ^ p.m * (U x) ^ p.γ := by
    rw [mul_comm, hpow_mγ]
  have hpow_m_nf :
      (U x) ^ (-1 + p.m) * U x = (U x) ^ p.m := by
    convert hpow_m' using 2
    ring_nf
  have hpow_mγ_nf :
      U x * (U x) ^ (-1 + p.m + p.γ) =
        (U x) ^ p.m * (U x) ^ p.γ := by
    convert hpow_mγ using 2
    ring_nf
  have hterm_m :
      p.χ * (U x) ^ (-1 + p.m) * U x * frozenElliptic p U x =
        p.χ * frozenElliptic p U x * (U x) ^ p.m := by
    rw [mul_assoc p.χ ((U x) ^ (-1 + p.m)) (U x), hpow_m_nf]
    ring
  have hterm_mγ :
      p.χ * U x * (U x) ^ (-1 + p.m + p.γ) =
        p.χ * ((U x) ^ p.m * (U x) ^ p.γ) := by
    calc
      p.χ * U x * (U x) ^ (-1 + p.m + p.γ)
          = p.χ * (U x * (U x) ^ (-1 + p.m + p.γ)) := by ring
      _ = p.χ * ((U x) ^ p.m * (U x) ^ p.γ) := by
        rw [hpow_mγ_nf]
  unfold paperStepSource paperStepNonlinearity crossSource reactionFun
  rw [hflux_deriv]
  ring_nf
  rw [hterm_m, hterm_mγ]
  ring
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
theorem paperStepRBoundFromLambda_nonneg
    {c lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    0 ≤ paperStepRBoundFromLambda c lam Λ := by
  unfold paperStepRBoundFromLambda
  have hD : 0 < 2 * (greenDelta c lam)⁻¹ :=
    mul_pos (by norm_num) (inv_pos.mpr (greenDelta_pos (c := c) hlam))
  exact div_nonneg hΛ hD.le
theorem paperStepC2Bound_nonneg
    {c lam M Λ : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) :
    0 ≤ paperStepC2Bound c lam M Λ := by
  unfold paperStepC2Bound
  have hR := paperStepRBoundFromLambda_nonneg (c := c) (lam := lam) hlam hΛ
  have hc : 0 ≤ |c| * Λ := mul_nonneg (abs_nonneg c) hΛ
  have hl : 0 ≤ |lam| * M := mul_nonneg (abs_nonneg lam) hM
  linarith
theorem paperStep_R_abs_le_from_lambda
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ y, |ha.R y| ≤ paperStepRBoundFromLambda c lam Λ := by
  obtain ⟨B, hB, hΛeq⟩ := ha.R_bound
  let D : ℝ := 2 * (greenDelta c lam)⁻¹
  have hDpos : 0 < D := by
    dsimp [D]
    exact mul_pos (by norm_num) (inv_pos.mpr (greenDelta_pos (c := c) hlam))
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hBeq : B = Λ / D := by
    rw [eq_div_iff hDne]
    rw [hΛeq]
    ring
  intro y
  simpa [paperStepRBoundFromLambda, D, hBeq] using hB y
theorem paperStep_hasDerivAt_value
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x, HasDerivAt W (deriv W x) x := by
  intro x
  have hgc := greenConv_hasDerivAt
    (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo x
  rw [ha.green_repr]
  simpa [hgc.deriv] using hgc
theorem paperStep_hasDerivAt_deriv
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x,
      HasDerivAt (fun y => deriv W y) (iteratedDeriv 2 W x) x := by
  intro x
  have hderiv_fun :
      (fun y => deriv W y) = fun y => greenConvDeriv c lam ha.R y := by
    funext y
    have hgc := greenConv_hasDerivAt
      (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo y
    have hrepr := congrArg (fun f : ℝ → ℝ => deriv f y) ha.green_repr
    have hrepr' : deriv W y = deriv (fun x => greenConv c lam ha.R x) y := by
      simpa using hrepr
    rw [hrepr', hgc.deriv]
  have hgc2 := greenConvDeriv_hasDerivAt
    (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo x
  have hiter : iteratedDeriv 2 W x = greenConvDeriv2 c lam ha.R x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    change deriv (fun y => deriv W y) x = greenConvDeriv2 c lam ha.R x
    rw [hderiv_fun]
    exact hgc2.deriv
  rw [hderiv_fun, hiter]
  exact hgc2
theorem paperStep_second_deriv_le
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam) (_hM : 0 ≤ M) (_hΛ : 0 ≤ Λ)
    (hW : ∀ x, |W x| ≤ M)
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x, |iteratedDeriv 2 W x| ≤ paperStepC2Bound c lam M Λ := by
  intro x
  have hEq := paperStep_iteratedDeriv_two_eq (c := c) (lam := lam) hlam ha x
  have hR := paperStep_R_abs_le_from_lambda (c := c) (lam := lam) hlam ha x
  have hD := paperStep_deriv_le (c := c) (lam := lam) hlam ha x
  have hDmul : |c| * |deriv W x| ≤ |c| * Λ :=
    mul_le_mul_of_nonneg_left hD (abs_nonneg c)
  have hWmul : |lam| * |W x| ≤ |lam| * M :=
    mul_le_mul_of_nonneg_left (hW x) (abs_nonneg lam)
  rw [hEq]
  have htri₁ :
      |-ha.R x - c * deriv W x + lam * W x|
        ≤ |-ha.R x - c * deriv W x| + |lam * W x| :=
    abs_add_le _ _
  have htri₂ :
      |-ha.R x - c * deriv W x| ≤ |-ha.R x| + |-(c * deriv W x)| :=
    abs_add_le _ _
  calc
    |-ha.R x - c * deriv W x + lam * W x|
        ≤ |-ha.R x - c * deriv W x| + |lam * W x| := htri₁
    _ ≤ (|-ha.R x| + |-(c * deriv W x)|) + |lam * W x| := by
      exact add_le_add htri₂ le_rfl
    _ = |ha.R x| + |c| * |deriv W x| + |lam| * |W x| := by
      rw [abs_neg, abs_neg, abs_mul, abs_mul]
    _ ≤ paperStepC2Bound c lam M Λ := by
      unfold paperStepC2Bound
      linarith
theorem tendsto_zero_mul_of_bounded_left_atBot
    {f g : ℝ → ℝ} {C : ℝ}
    (_hC0 : 0 ≤ C) (hf : ∀ x, |f x| ≤ C)
    (hg : Tendsto g atBot (𝓝 0)) :
    Tendsto (fun x => f x * g x) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hgabs : Tendsto (fun x => |g x|) atBot (𝓝 0) := by
    simpa using hg.abs
  refine squeeze_zero
    (f := fun x => ‖f x * g x‖)
    (g := fun x => C * |g x|)
    (fun x => norm_nonneg (f x * g x)) ?_ ?_
  · intro x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)
  · simpa using hgabs.const_mul C
theorem tendsto_zero_mul_of_bounded_right_atBot
    {f g : ℝ → ℝ} {C : ℝ}
    (hC0 : 0 ≤ C) (hg : ∀ x, |g x| ≤ C)
    (hf : Tendsto f atBot (𝓝 0)) :
    Tendsto (fun x => f x * g x) atBot (𝓝 0) := by
  have h := tendsto_zero_mul_of_bounded_left_atBot
    (f := g) (g := f) hC0 hg hf
  simpa [mul_comm] using h
/-- Pointwise continuity of the whole-line Green convolution with respect to
uniformly bounded pointwise source convergence.  This is the DCT bridge used to
thread a Rothe-limit Green representation from the per-step representations. -/
theorem greenConv_tendsto_of_source_tendsto_of_uniform_bound
    {c lam : ℝ} (hlam : 0 < lam) {Rs : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {B : ℝ}
    (hRs_cont : ∀ n, Continuous (Rs n))
    (hR_cont : Continuous R)
    (hRs_bound : ∀ n y, |Rs n y| ≤ B)
    (hR_bound : ∀ y, |R y| ≤ B)
    (hRs_lim : ∀ y, Tendsto (fun n : ℕ => Rs n y) atTop (𝓝 (R y))) :
    ∀ x, Tendsto (fun n : ℕ => greenConv c lam (Rs n) x) atTop
      (𝓝 (greenConv c lam R x)) := by
  intro x
  let F : ℕ → ℝ → ℝ := fun n t => greenKernel c lam (-t) * Rs n (x + t)
  let G : ℝ → ℝ := fun t => greenKernel c lam (-t) * R (x + t)
  let bound : ℝ → ℝ := fun t => |greenKernel c lam (-t)| * B
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (R 0)) (hR_bound 0)
  have hbound_int : Integrable bound := by
    have hK : Integrable (fun t => |greenKernel c lam (-t)|) :=
      ((greenKernel_integrable (c := c) hlam).abs).comp_neg
    simpa [bound] using hK.mul_const B
  have hF_meas :
      ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (F n) volume := by
    refine Eventually.of_forall ?_
    intro n
    exact ((greenKernel_continuous (c := c) (lam := lam)).comp
        (continuous_neg.comp continuous_id) |>.mul
      ((hRs_cont n).comp (continuous_const.add continuous_id))).aestronglyMeasurable
  have h_bound :
      ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂volume, ‖F n t‖ ≤ bound t := by
    refine Eventually.of_forall ?_
    intro n
    refine Eventually.of_forall ?_
    intro t
    dsimp [F, bound]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hRs_bound n (x + t)) (abs_nonneg _)
  have h_lim :
      ∀ᵐ t ∂volume, Tendsto (fun n : ℕ => F n t) atTop (𝓝 (G t)) := by
    refine Eventually.of_forall ?_
    intro t
    exact (hRs_lim (x + t)).const_mul (greenKernel c lam (-t))
  have hInt_tendsto :
      Tendsto (fun n : ℕ => ∫ t, F n t) atTop (𝓝 (∫ t, G t)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := atTop) (F := F) (f := G)
      bound hF_meas h_bound hbound_int h_lim
  have hseq :
      (fun n : ℕ => ∫ t, F n t)
        = fun n : ℕ => greenConv c lam (Rs n) x := by
    funext n
    exact (greenConv_eq_translated_integral_of_bounded
      (c := c) (lam := lam) hlam (hRs_cont n) (hRs_bound n) x).symm
  have htarget : (∫ t, G t) = greenConv c lam R x := by
    exact (greenConv_eq_translated_integral_of_bounded
      (c := c) (lam := lam) hlam hR_cont hR_bound x).symm
  simpa [hseq, htarget] using hInt_tendsto
theorem greenConv_tendsto_of_source_locallyUniform_of_uniform_bound
    {c lam : ℝ} (hlam : 0 < lam) {Rs : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {B : ℝ}
    (hRs_cont : ∀ n, Continuous (Rs n))
    (hR_cont : Continuous R)
    (hRs_bound : ∀ n y, |Rs n y| ≤ B)
    (hR_bound : ∀ y, |R y| ≤ B)
    (hRs_lim : LocallyUniformConverges Rs R) :
    ∀ x, Tendsto (fun n : ℕ => greenConv c lam (Rs n) x) atTop
      (𝓝 (greenConv c lam R x)) :=
  greenConv_tendsto_of_source_tendsto_of_uniform_bound
    (c := c) (lam := lam) hlam hRs_cont hR_cont hRs_bound hR_bound
    (fun y => hRs_lim.tendsto_at y)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
namespace Chemotaxis.Paper1
noncomputable section
open Filter Topology MeasureTheory Real Set
/-- A bounded antitone real profile has finite limits at both spatial tails. -/
theorem antitone_tendsto_atBot_atTop_of_bdd
    {U : ℝ → ℝ}
    (hanti : Antitone U)
    (hbddAbove : BddAbove (Set.range U))
    (hbddBelow : BddBelow (Set.range U)) :
    (∃ L, Tendsto U atBot (𝓝 L)) ∧
      (∃ L, Tendsto U atTop (𝓝 L)) := by
  exact ⟨⟨⨆ x, U x, tendsto_atBot_ciSup hanti hbddAbove⟩,
    ⟨⨅ x, U x, tendsto_atTop_ciInf hanti hbddBelow⟩⟩
/-- Barbalat-type one-sided tail lemma used for monotone trap profiles: an
antitone `C²` profile with a finite left limit and bounded second derivative has
first derivative tending to zero at `-∞`. -/
theorem antitone_deriv_tendsto_atBot_zero_of_tail_of_second_bound
    {U : ℝ → ℝ} {L C : ℝ}
    (hanti : Antitone U)
    (hlim : Tendsto U atBot (𝓝 L))
    (hU_diff : Differentiable ℝ U)
    (hU'_diff : Differentiable ℝ (deriv U))
    (hC_nonneg : 0 ≤ C)
    (hU''_bound : ∀ x, |deriv (deriv U) x| ≤ C) :
    Tendsto (fun x => deriv U x) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * (C + 1)) with hδ_def
  have hC1_pos : 0 < C + 1 := by linarith
  have hden_pos : 0 < 2 * (C + 1) := by positivity
  have hδ_pos : 0 < δ := by
    rw [hδ_def]
    exact div_pos hε hden_pos
  have hCδ_le : C * δ ≤ ε / 2 := by
    rw [hδ_def]
    have hden_ne : 2 * (C + 1) ≠ 0 := ne_of_gt hden_pos
    field_simp [hden_ne]
    nlinarith [hC_nonneg, hε.le]
  set drop : ℝ := (ε / 2) * δ with hdrop_def
  have hdrop_pos : 0 < drop := by
    rw [hdrop_def]
    positivity
  set η : ℝ := drop / 4 with hη_def
  have hη_pos : 0 < η := by
    rw [hη_def]
    positivity
  have htail_event :
      ∀ᶠ x in atBot, dist (U x) L < η :=
    Metric.tendsto_nhds.mp hlim η hη_pos
  rcases Filter.eventually_atBot.mp htail_event with ⟨A, hA⟩
  rw [Filter.eventually_atBot]
  refine ⟨A - δ, ?_⟩
  intro x hx
  rw [Real.dist_eq, sub_zero]
  have hnonpos : deriv U x ≤ 0 := hanti.deriv_nonpos
  have hgt : -ε < deriv U x := by
    by_contra hnot
    have hxder : deriv U x ≤ -ε := le_of_not_gt hnot
    have hderiv_lip : ∀ y,
        |deriv U y - deriv U x| ≤ C * |y - x| := by
      intro y
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (s := Set.univ) (f := deriv U) (C := C)
        (fun z _hz => hU'_diff z)
        (fun z _hz => by
          simpa [Real.norm_eq_abs] using hU''_bound z)
        convex_univ (by simp : y ∈ (Set.univ : Set ℝ))
        (by simp : x ∈ (Set.univ : Set ℝ))
      have hmv' : |deriv U x - deriv U y| ≤ C * |x - y| := by
        simpa [Real.norm_eq_abs, dist_eq_norm] using hmv
      simpa [abs_sub_comm] using hmv'
    have hderiv_le : ∀ y, x ≤ y → y ≤ x + δ → deriv U y ≤ -(ε / 2) := by
      intro y hxy hyδ
      have hyabs : |y - x| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
        linarith
      have hlip := hderiv_lip y
      have hdiff_le : deriv U y - deriv U x ≤ ε / 2 := by
        have hCabs : C * |y - x| ≤ C * δ :=
          mul_le_mul_of_nonneg_left hyabs hC_nonneg
        have hle_abs : deriv U y - deriv U x ≤ |deriv U y - deriv U x| :=
          le_abs_self _
        linarith
      linarith
    have hdrop_le : U (x + δ) - U x ≤ -drop := by
      have hseg := (convex_Icc x (x + δ)).image_sub_le_mul_sub_of_deriv_le
        hU_diff.continuous.continuousOn hU_diff.differentiableOn
        (C := -(ε / 2))
        (fun y hy => by
          have hyIoo : y ∈ Ioo x (x + δ) := by
            simpa [interior_Icc] using hy
          exact hderiv_le y hyIoo.1.le hyIoo.2.le)
        x (by simp [hδ_pos.le])
        (x + δ) (by simp [hδ_pos.le])
        (by linarith : x ≤ x + δ)
      have hsub : x + δ - x = δ := by ring_nf
      rw [hsub] at hseg
      rw [hdrop_def]
      linarith
    have habs_ge : drop ≤ |U (x + δ) - U x| := by
      have hnonpos_drop : U (x + δ) - U x ≤ 0 := by linarith [hdrop_le, hdrop_pos]
      rw [abs_of_nonpos hnonpos_drop]
      linarith
    have hxA : x ≤ A := by linarith [hx, hδ_pos.le]
    have hxδA : x + δ ≤ A := by linarith [hx]
    have hx_tail : dist (U x) L < η := hA x hxA
    have hxδ_tail : dist (U (x + δ)) L < η := hA (x + δ) hxδA
    have hx_abs : |U x - L| < η := by
      simpa [Real.dist_eq] using hx_tail
    have hxδ_abs : |U (x + δ) - L| < η := by
      simpa [Real.dist_eq] using hxδ_tail
    have habs_lt : |U (x + δ) - U x| < drop := by
      calc
        |U (x + δ) - U x|
            = |(U (x + δ) - L) + (L - U x)| := by ring_nf
        _ ≤ |U (x + δ) - L| + |L - U x| := abs_add_le _ _
        _ = |U (x + δ) - L| + |U x - L| := by rw [abs_sub_comm L (U x)]
        _ < η + η := add_lt_add hxδ_abs hx_abs
        _ < drop := by
          rw [hη_def]
          linarith [hdrop_pos]
    exact (not_lt_of_ge habs_ge habs_lt).elim
  rw [abs_lt]
  exact ⟨hgt, lt_of_le_of_lt hnonpos hε⟩
theorem frozenChemFlux_deriv_tendsto_atBot_zero_of_profile_tails
    {p : CMParams} {κ M : ℝ} {U : ℝ → ℝ} {L : ℝ}
    (hM : 0 < M)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hU_diff : Differentiable ℝ U)
    (hUlim : Tendsto U atBot (𝓝 L))
    (hVlim : Tendsto (frozenElliptic p U) atBot (𝓝 (L ^ p.γ)))
    (hD1 : Tendsto (fun x => deriv U x) atBot (𝓝 0)) :
    Tendsto
      (fun x => deriv
        (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
      atBot (𝓝 0) := by
  have hbare : InMonotoneWaveTrapSet κ M U := hU
  have hUcb : IsCUnifBdd U := hbare.trap.cunif_bdd
  have hUnonneg : ∀ x, 0 ≤ U x := hbare.nonneg
  have hVdiff : ∀ x, DifferentiableAt ℝ (deriv (frozenElliptic p U)) x :=
    fun x => frozenElliptic_deriv_differentiableAt p hUcb hUnonneg x
  have hVderiv_bound : ∀ x, |deriv (frozenElliptic p U) x| ≤ M ^ p.γ := by
    intro x
    calc
      |deriv (frozenElliptic p U) x| ≤ frozenElliptic p U x :=
        frozenElliptic_deriv_abs_le p hUcb hUnonneg x
      _ ≤ M ^ p.γ :=
        frozenElliptic_le_rpow_of_inWaveTrapSet p hM hbare.trap x
  have hMγ_nonneg : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM.le p.γ
  have hD1V :
      Tendsto
        (fun x => deriv U x * deriv (frozenElliptic p U) x)
        atBot (𝓝 0) :=
    tendsto_zero_mul_of_bounded_right_atBot hMγ_nonneg hVderiv_bound hD1
  have hm1_nonneg : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hpow_m1 :
      Tendsto (fun x => (U x) ^ (p.m - 1)) atBot
        (𝓝 (L ^ (p.m - 1))) :=
    hUlim.rpow_const (Or.inr hm1_nonneg)
  have hterm1 :
      Tendsto
        (fun x =>
          deriv U x * p.m * (U x) ^ (p.m - 1) *
            deriv (frozenElliptic p U) x)
        atBot (𝓝 0) := by
    have hbase :
        Tendsto
          (fun x =>
            (deriv U x * deriv (frozenElliptic p U) x) *
              (U x) ^ (p.m - 1))
          atBot (𝓝 0) := by
      simpa using hD1V.mul hpow_m1
    have hscaled := hbase.const_mul p.m
    convert hscaled using 1
    · ext x; ring_nf
    · ring_nf
  have hpow_m :
      Tendsto (fun x => (U x) ^ p.m) atBot (𝓝 (L ^ p.m)) :=
    hUlim.rpow_const (Or.inr (le_trans zero_le_one p.hm))
  have hpow_γ :
      Tendsto (fun x => (U x) ^ p.γ) atBot (𝓝 (L ^ p.γ)) :=
    hUlim.rpow_const (Or.inr (le_trans zero_le_one p.hγ))
  have hdiffV :
      Tendsto
        (fun x => frozenElliptic p U x - (U x) ^ p.γ)
        atBot (𝓝 0) := by
    simpa using hVlim.sub hpow_γ
  have hterm2 :
      Tendsto
        (fun x => (U x) ^ p.m *
          (frozenElliptic p U x - (U x) ^ p.γ))
        atBot (𝓝 0) := by
    simpa using hpow_m.mul hdiffV
  have hflux_eq :
      (fun x => deriv
        (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
      =
      fun x =>
        deriv U x * p.m * (U x) ^ (p.m - 1) *
            deriv (frozenElliptic p U) x +
          (U x) ^ p.m * (frozenElliptic p U x - (U x) ^ p.γ) := by
    funext x
    have hU_pow_deriv : HasDerivAt (fun y => (U y) ^ p.m)
        (deriv U x * p.m * (U x) ^ (p.m - 1)) x :=
      (hU_diff x).hasDerivAt.rpow_const (Or.inr p.hm)
    have hV'' := frozenElliptic_deriv_deriv_eq p hUcb hUnonneg x
    have hV_deriv : HasDerivAt (deriv (frozenElliptic p U))
        (frozenElliptic p U x - (U x) ^ p.γ) x := by
      exact (hVdiff x).hasDerivAt.congr_deriv hV''
    have hprod := hU_pow_deriv.mul hV_deriv
    have hfun_eq :
        (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) =
        (fun y => (U y) ^ p.m) * deriv (frozenElliptic p U) := by
      ext y
      simp [Pi.mul_apply]
    rw [hfun_eq, hprod.deriv]
  simpa [hflux_eq] using hterm1.add hterm2
theorem crossSource_tendsto_atBot_of_profile_tail_and_deriv_tail
    {p : CMParams} {lam κ M : ℝ} {U : ℝ → ℝ} {L : ℝ}
    (hM : 0 < M)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hU_diff : Differentiable ℝ U)
    (hUlim : Tendsto U atBot (𝓝 L))
    (hD1 : Tendsto (fun x => deriv U x) atBot (𝓝 0)) :
    ∃ LR, Tendsto (crossSource p lam U U U) atBot (𝓝 LR) := by
  have hbare : InMonotoneWaveTrapSet κ M U := hU
  have hVlim :
      Tendsto (frozenElliptic p U) atBot (𝓝 (L ^ p.γ)) :=
    frozenElliptic_tendsto_atBot_of_profile_tendsto p
      hbare.trap.cunif_bdd hbare.nonneg hUlim
  have hflux :
      Tendsto
        (fun x => deriv
          (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
        atBot (𝓝 0) :=
    frozenChemFlux_deriv_tendsto_atBot_zero_of_profile_tails
      (p := p) (κ := κ) (M := M) (U := U) (L := L)
      hM hU hU_diff hUlim hVlim hD1
  have hα_nonneg : 0 ≤ p.α := le_trans zero_le_one p.hα
  have hpow :
      Tendsto (fun x => (U x) ^ p.α) atBot (𝓝 (L ^ p.α)) :=
    hUlim.rpow_const (Or.inr hα_nonneg)
  have hreact :
      Tendsto (fun x => reactionFun p.α (U x)) atBot
        (𝓝 (reactionFun p.α L)) := by
    unfold reactionFun
    exact hUlim.mul (tendsto_const_nhds.sub hpow)
  refine ⟨reactionFun p.α L + lam * L, ?_⟩
  have hmain :
      Tendsto
        (fun x =>
          reactionFun p.α (U x) + lam * U x
            - p.χ *
              deriv
                (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
        atBot (𝓝 (reactionFun p.α L + lam * L)) := by
    have hflux_scaled :
        Tendsto
          (fun x =>
            p.χ *
              deriv
                (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
          atBot (𝓝 0) := by
      simpa using hflux.const_mul p.χ
    simpa using (hreact.add (hUlim.const_mul lam)).sub hflux_scaled
  exact hmain
end
end Chemotaxis.Paper1
end

section
open Filter Topology Set MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Derivative data and global first/second derivative bounds inherited by a
bounded whole-line Green limit.  This is shared by the parameterized and the
single-orbit closed-graph specializations. -/
theorem greenLimit_derivative_data
    {c lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    {U R : ℝ → ℝ} {B : ℝ}
    (hUgreen : U = fun x => greenConv c lam R x)
    (hRcont : Continuous R) (hRbound : ∀ x, |R x| ≤ B)
    (hUabs : ∀ x, |U x| ≤ M) :
    (∀ x, HasDerivAt U (deriv U x) x) ∧
      (∀ x, HasDerivAt (fun y => deriv U y) (iteratedDeriv 2 U x) x) ∧
      ∃ C1 C2, 0 ≤ C1 ∧ 0 ≤ C2 ∧
        (∀ x, |deriv U x| ≤ C1) ∧
        ∀ x, |iteratedDeriv 2 U x| ≤ C2 := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (R 0)) (hRbound 0)
  have hRhi : ∀ x,
      IntegrableOn (gWeight (greenRootPlus c lam) R) (Set.Ioi x) :=
    fun x => gWeight_integrableOn_Ioi_of_bounded
      (greenRootPlus_pos (c := c) hlam) hRcont hRbound x
  have hRlo : ∀ x,
      IntegrableOn (gWeight (greenRootMinus c lam) R) (Set.Iic x) :=
    fun x => gWeight_integrableOn_Iic_of_bounded
      (greenRootMinus_neg (c := c) hlam) hRcont hRbound x
  have hUhas : ∀ x, HasDerivAt U (deriv U x) x := by
    intro x
    have hgc := greenConv_hasDerivAt
      (c := c) (lam := lam) hRcont hRhi hRlo x
    rw [hUgreen]
    simpa [hgc.deriv] using hgc
  have hUderivEq :
      (fun x => deriv U x) = fun x => greenConvDeriv c lam R x := by
    funext x
    have hgc := greenConv_hasDerivAt
      (c := c) (lam := lam) hRcont hRhi hRlo x
    have heq := congrArg (fun f : ℝ → ℝ => deriv f x) hUgreen
    exact heq.trans hgc.deriv
  have hUiterEq : ∀ x,
      iteratedDeriv 2 U x = greenConvDeriv2 c lam R x := by
    intro x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
    change deriv (fun y => deriv U y) x = greenConvDeriv2 c lam R x
    rw [hUderivEq]
    exact (greenConvDeriv_hasDerivAt
      (c := c) (lam := lam) hRcont hRhi hRlo x).deriv
  have hUhas2 : ∀ x,
      HasDerivAt (fun y => deriv U y) (iteratedDeriv 2 U x) x := by
    intro x
    rw [hUderivEq, hUiterEq]
    exact greenConvDeriv_hasDerivAt
      (c := c) (lam := lam) hRcont hRhi hRlo x
  let C1 : ℝ := 2 * (greenDelta c lam)⁻¹ * B
  have hC10 : 0 ≤ C1 := by
    dsimp [C1]
    exact mul_nonneg
      (mul_nonneg (by norm_num)
        (inv_pos.mpr (greenDelta_pos (c := c) hlam)).le)
      hB0
  have hC1 : ∀ x, |deriv U x| ≤ C1 := by
    intro x
    have hbd := greenConvDeriv_abs_le
      (c := c) (lam := lam) hlam hRbound hRhi hRlo x
    simpa [C1, hUderivEq] using hbd
  have hUsecond : ∀ x,
      iteratedDeriv 2 U x = -R x - c * deriv U x + lam * U x := by
    intro x
    have hsolve :
        iteratedDeriv 2 U x + c * deriv U x - lam * U x = -R x := by
      rw [hUiterEq x, congrFun hUderivEq x, congrFun hUgreen x]
      exact greenConv_solves (c := c) (lam := lam) hlam (H := R) x
    linarith
  let C2 : ℝ := B + |c| * C1 + |lam| * M
  have hC20 : 0 ≤ C2 := by
    dsimp [C2]
    positivity
  have hC2 : ∀ x, |iteratedDeriv 2 U x| ≤ C2 := by
    intro x
    rw [hUsecond x]
    calc
      |-R x - c * deriv U x + lam * U x|
          ≤ |-R x - c * deriv U x| + |lam * U x| := abs_add_le _ _
      _ ≤ (|-R x| + |-(c * deriv U x)|) + |lam * U x| := by
        exact add_le_add (abs_add_le _ _) le_rfl
      _ = |R x| + |c| * |deriv U x| + |lam| * |U x| := by
        rw [abs_neg, abs_neg, abs_mul, abs_mul]
      _ ≤ C2 := by
        dsimp [C2]
        have hc := mul_le_mul_of_nonneg_left (hC1 x) (abs_nonneg c)
        have hl := mul_le_mul_of_nonneg_left (hUabs x) (abs_nonneg lam)
        linarith [hRbound x]
  exact ⟨hUhas, hUhas2, C1, C2, hC10, hC20, hC1, hC2⟩
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Set Topology
open Chemotaxis

theorem solution
    (p : CMParams) (c lam M κ Λ : ℝ)
    (hM : 0 < M) (hΛ : 0 ≤ Λ) (hlam : 0 < lam)
    (u : ℝ → ℝ) (hu : InMonotoneWaveTrapSet κ M u)
    (z : ℕ → ℝ → ℝ)
    (hanalytic : ∀ k,
      PaperStepAnalytic p c lam M κ Λ u (z k) (z (k + 1)))
    (hnew0 : ∀ k x, 0 ≤ z (k + 1) x)
    (hnewM : ∀ k x, z (k + 1) x ≤ M)
    (W : ℝ → ℝ) (hW : InMonotoneWaveTrapSet κ M W)
    (ks : ℕ → ℕ) (_hks : Tendsto ks atTop atTop)
    (hold : LocallyUniformConverges (fun n => z (ks n)) W)
    (hnew : LocallyUniformConverges (fun n => z (ks n + 1)) W)
    (hdiag : u = W) :
    (∀ x, paperImplicitStepOp p c (1 / lam) u W x = W x) ∧
      Differentiable ℝ W ∧ Differentiable ℝ (deriv W) ∧
      PaperGreenSourceTailData c lam W := by
  let Zs : ℕ → ℝ → ℝ := fun n => z (ks n)
  let Ws : ℕ → ℝ → ℝ := fun n => z (ks n + 1)
  let A : ∀ n, PaperStepAnalytic p c lam M κ Λ u (Zs n) (Ws n) :=
    fun n => hanalytic (ks n)
  let C2 : ℝ := paperStepC2Bound c lam M Λ
  let Q : ℝ := max Λ C2
  have hC2 : 0 ≤ C2 := paperStepC2Bound_nonneg hlam hM.le hΛ
  have hQ : 0 ≤ Q := by
    rcases le_total Λ C2 with h | h
    · simpa [Q, max_eq_right h] using hC2
    · simpa [Q, max_eq_left h] using hΛ
  have hderivLip : ∀ n x y,
      |deriv (Ws n) x - deriv (Ws n) y| ≤ Q * |x - y| := by
    intro n x y
    have hdiff : Differentiable ℝ (fun t => deriv (Ws n) t) :=
      fun t => (paperStep_hasDerivAt_deriv (A n) t).differentiableAt
    have hbound : ∀ t, |deriv (fun s => deriv (Ws n) s) t| ≤ C2 := by
      intro t
      rw [(paperStep_hasDerivAt_deriv (A n) t).deriv]
      exact paperStep_second_deriv_le hlam hM.le hΛ
        (fun y => by
          rw [abs_of_nonneg (hnew0 (ks n) y)]
          exact hnewM (ks n) y)
        (A n) t
    exact le_trans (abs_sub_le_of_deriv_abs_le_core hdiff hbound x y)
      (mul_le_mul_of_nonneg_right (le_max_right Λ C2) (abs_nonneg _))
  have hderivBdd : ∀ n x, |deriv (Ws n) x| ≤ Q := by
    intro n x
    exact le_trans (paperStep_deriv_le hlam (A n) x) (le_max_left Λ C2)
  obtain ⟨sub, hsub, D, hDpt, hDLip⟩ :=
    helly_pointwise_selection Q (fun n x => deriv (Ws n) x)
      hderivLip hderivBdd
  have hDLU : LocallyUniformConverges
      (fun n x => deriv (Ws (sub n)) x) D :=
    locallyUniform_of_helly_pointwise hQ hDpt hderivLip hDLip
  have hWsub : LocallyUniformConverges (fun n => Ws (sub n)) W := by
    simpa [Ws] using hnew.comp_strictMono hsub
  have hWhas : ∀ x, HasDerivAt W (D x) x := by
    intro x
    exact hasDerivAt_of_tendstoLocallyUniformlyOn
      (𝕜 := ℝ) (l := atTop) (s := (Set.univ : Set ℝ))
      (f := fun n => Ws (sub n)) (g := W)
      (f' := fun n x => deriv (Ws (sub n)) x) (g' := D)
      isOpen_univ hDLU.tendstoLocallyUniformlyOn_univ
      (Eventually.of_forall fun n y _hy =>
        paperStep_hasDerivAt_value (A (sub n)) y)
      (fun y _hy => hWsub.tendsto_at y) (Set.mem_univ x)
  have hD_eq : D = fun x => deriv W x := by
    funext x
    exact (hWhas x).deriv.symm
  have hWd : LocallyUniformConverges
      (fun n x => deriv (Ws (sub n)) x) (fun x => deriv W x) := by
    simpa [hD_eq] using hDLU
  have hderivW : ∀ x, |deriv W x| ≤ Λ := by
    intro x
    rw [← congrFun hD_eq x]
    refine le_of_tendsto (hDpt x).abs ?_
    exact Eventually.of_forall fun n => paperStep_deriv_le hlam (A (sub n)) x
  have hbddDerivW : LocallyBoundedOnCompacts (fun x => deriv W x) :=
    LocallyBoundedOnCompacts.of_global_bound hΛ hderivW
  have hold' : LocallyUniformConverges (fun n => Zs (sub n)) W := by
    simpa [Zs] using hold.comp_strictMono hsub
  have hconst : LocallyUniformConverges (fun _ : ℕ => u) u :=
    LocallyUniformConverges.const u
  have hsource : LocallyUniformConverges
      (fun n => paperStepSource p c lam u (Zs (sub n)) (Ws (sub n)))
      (paperStepSource p c lam u W W) :=
    paperStepSource_locallyUniform_nonDiagonal p hM
      (fun _ => hu) hu
      (fun n x => hnew0 (ks (sub n)) x)
      (fun n x => hnewM (ks (sub n)) x)
      hW.nonneg hW.le_M hconst hold' hWsub hWd hbddDerivW
  have hRlu : LocallyUniformConverges
      (fun n => (A (sub n)).R) (paperStepSource p c lam u W W) := by
    have heq : (fun n => (A (sub n)).R) =
        fun n => paperStepSource p c lam u (Zs (sub n)) (Ws (sub n)) := by
      funext n
      exact (A (sub n)).source_eq
    simpa [heq] using hsource
  let B : ℝ := paperStepRBoundFromLambda c lam Λ
  have hRbound : ∀ x, |paperStepSource p c lam u W W x| ≤ B := by
    intro x
    refine le_of_tendsto (hRlu.tendsto_at x).abs ?_
    exact Eventually.of_forall fun n =>
      paperStep_R_abs_le_from_lambda hlam (A (sub n)) x
  have hRcont : Continuous (paperStepSource p c lam u W W) :=
    continuous_of_locallyUniform (fun n => (A (sub n)).R_cont) hRlu
  have hWgreen : W = fun x =>
      greenConv c lam (paperStepSource p c lam u W W) x := by
    funext x
    have hseqGreen : Tendsto
        (fun n => greenConv c lam (A (sub n)).R x) atTop (𝓝 (W x)) := by
      have heq : (fun n => Ws (sub n) x) =
          fun n => greenConv c lam (A (sub n)).R x := by
        funext n
        exact congrFun (A (sub n)).green_repr x
      simpa [heq] using hWsub.tendsto_at x
    have hlimitGreen :=
      greenConv_tendsto_of_source_locallyUniform_of_uniform_bound
        (c := c) (lam := lam) hlam (fun n => (A (sub n)).R_cont)
        hRcont
        (fun n x => paperStep_R_abs_le_from_lambda hlam (A (sub n)) x)
        hRbound hRlu x
    exact tendsto_nhds_unique hseqGreen hlimitGreen
  have hRhi : ∀ x, MeasureTheory.IntegrableOn
      (gWeight (greenRootPlus c lam) (paperStepSource p c lam u W W))
        (Set.Ioi x) :=
    fun x => gWeight_integrableOn_Ioi_of_bounded
      (greenRootPlus_pos (c := c) hlam) hRcont hRbound x
  have hRlo : ∀ x, MeasureTheory.IntegrableOn
      (gWeight (greenRootMinus c lam) (paperStepSource p c lam u W W))
        (Set.Iic x) :=
    fun x => gWeight_integrableOn_Iic_of_bounded
      (greenRootMinus_neg (c := c) hlam) hRcont hRbound x
  obtain ⟨hWdiff, hWderivDiff⟩ :=
    stationaryC2Regularity_of_greenRepresentation
      hRcont hRhi hRlo hWgreen
  have hWabs : ∀ x, |W x| ≤ M := by
    intro x
    rw [abs_of_nonneg (hW.nonneg x)]
    exact hW.le_M x
  have hWgreenDiag : W = fun x =>
      greenConv c lam (paperStepSource p c lam W W W) x := by
    simpa only [hdiag] using hWgreen
  have hRcontDiag : Continuous (paperStepSource p c lam W W W) := by
    simpa only [hdiag] using hRcont
  have hRboundDiag : ∀ x, |paperStepSource p c lam W W W x| ≤ B := by
    simpa only [hdiag] using hRbound
  obtain ⟨hWhas, hWhas2, C1, C2, hC10, hC20, hC1, hC2⟩ :=
    greenLimit_derivative_data hlam hM.le hWgreenDiag hRcontDiag
      hRboundDiag hWabs
  have hbddAbove : BddAbove (Set.range W) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hW.le_M x
  have hbddBelow : BddBelow (Set.range W) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hW.nonneg x
  obtain ⟨⟨LW, hWlim⟩, _⟩ :=
    antitone_tendsto_atBot_atTop_of_bdd hW.antitone hbddAbove hbddBelow
  have hsecondBound : ∀ x, |deriv (deriv W) x| ≤ C2 := by
    intro x
    rw [(hWhas2 x).deriv]
    exact hC2 x
  have hD1 : Tendsto (fun x => deriv W x) atBot (nhds 0) :=
    antitone_deriv_tendsto_atBot_zero_of_tail_of_second_bound
      hW.antitone hWlim (fun x => (hWhas x).differentiableAt)
      (fun x => (hWhas2 x).differentiableAt) hC20 hsecondBound
  obtain ⟨LR, hcrossTail⟩ :=
    crossSource_tendsto_atBot_of_profile_tail_and_deriv_tail
      (p := p) (lam := lam) (M := M) hM hW
      (fun x => (hWhas x).differentiableAt) hWlim hD1
  have hdiagSource :
      paperStepSource p c lam W W W = crossSource p lam W W W :=
    paperStepSource_self_eq_crossSource
      hW.trap.cunif_bdd hW.nonneg hWhas
  have hRtail : Tendsto (paperStepSource p c lam W W W) atBot (nhds LR) := by
    rw [hdiagSource]
    exact hcrossTail
  have hsourceTail : PaperGreenSourceTailData c lam W :=
    ⟨paperStepSource p c lam W W W, B, LR, hRcontDiag, hRboundDiag,
      hRtail, hWgreenDiag⟩
  exact
    ⟨paperImplicitStepOp_of_greenConv_source hlam rfl hWgreen
      hRcont hRhi hRlo,
      hWdiff, hWderivDiff, hsourceTail⟩
