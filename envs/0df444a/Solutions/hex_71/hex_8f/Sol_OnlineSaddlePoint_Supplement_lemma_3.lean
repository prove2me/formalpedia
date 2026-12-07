-- Prove2me | solution 1 for OnlineSaddlePoint.Supplement.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:02:12.306786+00:00
-- url     : https://prove2.me/submissions/bb696cef-0004-4f78-8f89-8208717ea60d

import Mathlib
import Definitions.hex_06.hex_6a.Def_OnlineSaddlePoint_cumPayoff
import Definitions.hex_8a.hex_79.Def_OnlineSaddlePoint_minimaxValue
import Definitions.hex_ef.hex_97.Def_OnlineSaddlePoint_IsConvexConcaveOn
import Definitions.hex_9b.hex_61.Def_OnlineSaddlePoint_IsLipschitzPayoff
import Definitions.hex_ac.hex_f1.Def_OnlineSaddlePoint_Supplement_regularizedPayoff

open OnlineSaddlePoint
open OnlineSaddlePoint.Supplement

open OnlineSaddlePoint

/-- **Lemma 3 (regularized vs unregularized game value).** Rivera Cardoso, Wang, Xu,
arXiv:1806.08301v3, Lemma 3, p.12: "Let `X ⊆ ℝ^{d₁}`, `Y ⊆ ℝ^{d₂}` be convex and compact sets. Let
`{𝓛_t}_{t=1}^T` be any sequence of convex-concave functions where `𝓛_t : X × Y → ℝ` for all
`t = 1, ..., T`. Let `x̄_{T+1} ∈ arg min_{x∈X} max_{y∈Y} ∑_{t=1}^T 𝓛̄_t(x, y)`,
`ȳ_{T+1} ∈ arg max_{y∈Y} min_{x∈X} ∑_{t=1}^T 𝓛̄_t(x, y)`. It holds that
`−(T/η) R_Y(ȳ_{T+1}) ≤ min_{x∈X} max_{y∈Y} ∑_{t=1}^T 𝓛_t(x, y) − min_{x∈X} max_{y∈Y} ∑_{t=1}^T 𝓛̄_t(x, y)
≤ (T/η) R_X(x̄_{T+1})`."

Here `𝓛_t = 𝓛̄_t + (1/η)R_X − (1/η)R_Y` (p.12), and the standing assumptions of §4.2 (p.11) hold:
each `𝓛̄_t` is convex-concave and `G_𝓛̄`-Lipschitz, `R_X`, `R_Y` are strongly convex (modulus `1`),
Lipschitz and nonnegative on `X`, `Y`, and `η > 0`.

**Formalization Note.** The printed "`{𝓛_t}` be any sequence of convex-concave functions" is read as
the observed `𝓛̄_t`: the conclusion is about `𝓛̄_t` and the regularized `𝓛_t`, and the proof (p.13)
uses that `∑ 𝓛̄_t` has a saddle point. `ℝ^{d₁}`, `ℝ^{d₂}` with any norm are arbitrary real normed
spaces. "Strongly convex" is Mathlib's `StrongConvexOn _ 1` (the proof of Theorem 2 on p.12 uses that
`𝓛_t` is `1/η`-strongly convex-concave). The regularizers' Lipschitz condition is stated on `X`
(`|R(a) − R(b)| ≤ G_R ‖a − b‖`), implied by the paper's `‖∇R‖_* ≤ G_R` on the convex set. The
arg min/arg max memberships are written out with `sSup`/`sInf` exactly as in `IsSPFTLRun`.
Convexity of `X`, `Y` is carried by `StrongConvexOn`; nonemptiness by `x̄ ∈ X`, `ȳ ∈ Y`. -/
theorem solution {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Set E) (Y : Set F) (Lbar : ℕ → E → F → ℝ) (RX : E → ℝ) (RY : F → ℝ)
    (η Gbar GRX GRY : ℝ) (T : ℕ) (xbar : E) (ybar : F)
    (hX : IsCompact X) (hY : IsCompact Y) (hη : 0 < η)
    (hcc : ∀ t ∈ Finset.Icc 1 T, IsConvexConcaveOn X Y (Lbar t))
    (hlip : ∀ t ∈ Finset.Icc 1 T, IsLipschitzPayoff X Y Gbar (Lbar t))
    (hRXsc : StrongConvexOn X 1 RX) (hRYsc : StrongConvexOn Y 1 RY)
    (hRXlip : 0 ≤ GRX ∧ ∀ a ∈ X, ∀ b ∈ X, |RX a - RX b| ≤ GRX * ‖a - b‖)
    (hRYlip : 0 ≤ GRY ∧ ∀ a ∈ Y, ∀ b ∈ Y, |RY a - RY b| ≤ GRY * ‖a - b‖)
    (hRXnn : ∀ a ∈ X, 0 ≤ RX a) (hRYnn : ∀ b ∈ Y, 0 ≤ RY b)
    (hxbar : xbar ∈ X ∧ ∀ x' ∈ X, sSup ((fun y' => cumPayoff Lbar T xbar y') '' Y) ≤
      sSup ((fun y' => cumPayoff Lbar T x' y') '' Y))
    (hybar : ybar ∈ Y ∧ ∀ y' ∈ Y, sInf ((fun x' => cumPayoff Lbar T x' y') '' X) ≤
      sInf ((fun x' => cumPayoff Lbar T x' ybar) '' X)) :
    -((T : ℝ) / η * RY ybar) ≤
        minimaxValue X Y (cumPayoff (regularizedPayoff Lbar RX RY η) T) -
          minimaxValue X Y (cumPayoff Lbar T) ∧
      minimaxValue X Y (cumPayoff (regularizedPayoff Lbar RX RY η) T) -
          minimaxValue X Y (cumPayoff Lbar T) ≤ (T : ℝ) / η * RX xbar := by
            classical
            set f : E → F → ℝ := cumPayoff Lbar T with hfdef
            set g : E → F → ℝ := cumPayoff (regularizedPayoff Lbar RX RY η) T with hgdef
            set c : ℝ := (T : ℝ) / η with hcdef
            have hc : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) hη.le
            have hXne : X.Nonempty := ⟨xbar, hxbar.1⟩
            have hYne : Y.Nonempty := ⟨ybar, hybar.1⟩
            have hXc : Convex ℝ X := hRXsc.1
            have hYc : Convex ℝ Y := hRYsc.1
            have hg : ∀ x y, g x y = f x y + c * RX x - c * RY y := by
              intro x y
              simp only [hgdef, hfdef, cumPayoff, regularizedPayoff, Finset.sum_add_distrib,
                Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hcdef]
              simp
              ring
            set L : ℝ := (T : ℝ) * Gbar with hLdef
            have hfl : ∀ x1 ∈ X, ∀ x2 ∈ X, ∀ y1 ∈ Y, ∀ y2 ∈ Y,
                |f x1 y1 - f x2 y2| ≤ L * (‖x1 - x2‖ + ‖y1 - y2‖) := by
              intro x1 hx1 x2 hx2 y1 hy1 y2 hy2
              simp only [hfdef, cumPayoff, ← Finset.sum_sub_distrib]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              refine le_trans (Finset.sum_le_sum (fun t ht => (hlip t ht).2 x1 hx1 x2 hx2 y1 hy1 y2 hy2)) ?_
              simp [hLdef]
              exact le_of_eq (by ring)
            have hfconv : ∀ y ∈ Y, ∀ x1 ∈ X, ∀ x2 ∈ X, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
                f (a • x1 + b • x2) y ≤ a * f x1 y + b * f x2 y := by
              intro y hy x1 hx1 x2 hx2 a b ha hb hab
              simp only [hfdef, cumPayoff, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum (fun t ht => ((hcc t ht).1 y hy).2 hx1 hx2 ha hb hab)
            have hfconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y => f x y) := by
              intro x hx
              refine ⟨hYc, ?_⟩
              intro y1 hy1 y2 hy2 a b ha hb hab
              simp only [hfdef, cumPayoff, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_le_sum (fun t ht => ((hcc t ht).2 x hx).2 hy1 hy2 ha hb hab)
            obtain ⟨Dx, hDx⟩ := hX.isBounded.subset_closedBall xbar
            obtain ⟨Dy, hDy⟩ := hY.isBounded.subset_closedBall ybar
            have hDx' : ∀ x ∈ X, ‖x - xbar‖ ≤ Dx := fun x hx => by
              have := hDx hx; rwa [Metric.mem_closedBall, dist_eq_norm] at this
            have hDy' : ∀ y ∈ Y, ‖y - ybar‖ ≤ Dy := fun y hy => by
              have := hDy hy; rwa [Metric.mem_closedBall, dist_eq_norm] at this
            have hfB : ∀ x ∈ X, ∀ y ∈ Y, |f x y| ≤ |f xbar ybar| + |L| * (Dx + Dy) := by
              intro x hx y hy
              have h1 := hfl x hx xbar hxbar.1 y hy ybar hybar.1
              have h2 : L * (‖x - xbar‖ + ‖y - ybar‖) ≤ |L| * (Dx + Dy) :=
                le_trans (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity))
                  (mul_le_mul_of_nonneg_left (add_le_add (hDx' x hx) (hDy' y hy)) (abs_nonneg L))
              have h3 := abs_sub_abs_le_abs_sub (f x y) (f xbar ybar)
              linarith
            have hRXB : ∀ x ∈ X, |RX x| ≤ |RX xbar| + GRX * Dx := by
              intro x hx
              have h1 := hRXlip.2 x hx xbar hxbar.1
              have h2 := mul_le_mul_of_nonneg_left (hDx' x hx) hRXlip.1
              have h3 := abs_sub_abs_le_abs_sub (RX x) (RX xbar)
              linarith
            have hRYB : ∀ y ∈ Y, |RY y| ≤ |RY ybar| + GRY * Dy := by
              intro y hy
              have h1 := hRYlip.2 y hy ybar hybar.1
              have h2 := mul_le_mul_of_nonneg_left (hDy' y hy) hRYlip.1
              have h3 := abs_sub_abs_le_abs_sub (RY y) (RY ybar)
              linarith
            have hgB : ∀ x ∈ X, ∀ y ∈ Y, |g x y| ≤ (|f xbar ybar| + |L| * (Dx + Dy)) +
                c * (|RX xbar| + GRX * Dx) + c * (|RY ybar| + GRY * Dy) := by
              intro x hx y hy
              rw [hg]
              have h1 := hfB x hx y hy
              have h2 := mul_le_mul_of_nonneg_left (hRXB x hx) hc
              have h3 := mul_le_mul_of_nonneg_left (hRYB y hy) hc
              have h4 := abs_add_le (f x y + c * RX x) (-(c * RY y))
              have h5 := abs_add_le (f x y) (c * RX x)
              rw [abs_mul, abs_of_nonneg hc] at h5
              rw [abs_neg, abs_mul, abs_of_nonneg hc] at h4
              rw [sub_eq_add_neg]
              linarith
            have key : ∀ (h : E → F → ℝ) (B : ℝ), (∀ x ∈ X, ∀ y ∈ Y, |h x y| ≤ B) →
                (∀ x ∈ X, ∀ y ∈ Y, h x y ≤ sSup ((fun y' => h x y') '' Y)) ∧
                (∀ x ∈ X, minimaxValue X Y h ≤ sSup ((fun y' => h x y') '' Y)) ∧
                (∀ y ∈ Y, ∀ x ∈ X, sInf ((fun x' => h x' y) '' X) ≤ h x y) := by
              intro h B hB
              have hba : ∀ x ∈ X, BddAbove ((fun y' => h x y') '' Y) := by
                intro x hx
                refine ⟨B, ?_⟩
                rintro _ ⟨y, hy, rfl⟩
                exact (abs_le.1 (hB x hx y hy)).2
              have h1 : ∀ x ∈ X, ∀ y ∈ Y, h x y ≤ sSup ((fun y' => h x y') '' Y) := fun x hx y hy =>
                le_csSup (hba x hx) ⟨y, hy, rfl⟩
              refine ⟨h1, ?_, ?_⟩
              · intro x hx
                unfold minimaxValue
                apply csInf_le
                · refine ⟨-B, ?_⟩
                  rintro _ ⟨x', hx', rfl⟩
                  exact le_trans (abs_le.1 (hB x' hx' ybar hybar.1)).1 (h1 x' hx' ybar hybar.1)
                · exact ⟨x, hx, rfl⟩
              · intro y hy x hx
                apply csInf_le
                · refine ⟨-B, ?_⟩
                  rintro _ ⟨x', hx', rfl⟩
                  exact (abs_le.1 (hB x' hx' y hy)).1
                · exact ⟨x, hx, rfl⟩
            have kf := key f _ hfB
            have kg := key g _ hgB
            -- minimax
            have hmm : ∀ α, α < minimaxValue X Y f → ∃ y0 ∈ Y, ∀ x ∈ X, α ≤ f x y0 := by
              intro α hα
              have hex : ∀ x, ∃ y, x ∈ X → y ∈ Y ∧ α < f x y := by
                intro x
                by_cases hx : x ∈ X
                · obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
                    exists_lt_of_lt_csSup (hYne.image _) (lt_of_lt_of_le hα (kf.2.1 x hx))
                  exact ⟨y, fun _ => ⟨hy, hlt⟩⟩
                · exact ⟨ybar, fun h => absurd h hx⟩
              choose yf hyf using hex
              set L' := |L| + 1 with hL'def
              have hL' : 0 < L' := by positivity
              obtain ⟨t, htX, hcov⟩ := hX.elim_nhds_subcover
                (fun x => Metric.ball x ((f x (yf x) - α) / L')) (by
                  intro x hx
                  apply Metric.ball_mem_nhds
                  apply div_pos _ hL'
                  linarith [(hyf x hx).2])
              have hcov' : ∀ x ∈ X, ∃ i : {x // x ∈ t}, α < f x (yf i.1) := by
                intro x hx
                have := hcov hx
                simp only [Set.mem_iUnion] at this
                obtain ⟨x0, hx0t, hxb⟩ := this
                refine ⟨⟨x0, hx0t⟩, ?_⟩
                have hx0 := htX x0 hx0t
                have hd := hfl x hx x0 hx0 (yf x0) (hyf x0 hx0).1 (yf x0) (hyf x0 hx0).1
                rw [sub_self, norm_zero, add_zero] at hd
                rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hL'] at hxb
                have h1 : L * ‖x - x0‖ ≤ L' * ‖x - x0‖ :=
                  mul_le_mul_of_nonneg_right (by linarith [le_abs_self L]) (norm_nonneg _)
                show α < f x (yf x0)
                linarith [(abs_le.1 hd).1, (abs_le.1 hd).2]
              let yi : {x // x ∈ t} → F := fun i => yf i.1
              have hyiY : ∀ i, yi i ∈ Y := fun i => (hyf i.1 (htX i.1 i.2)).1
              let K : Set ({x // x ∈ t} → ℝ) := {z | ∃ x ∈ X, ∀ i, f x (yi i) ≤ z i}
              let O : Set ({x // x ∈ t} → ℝ) := Set.univ.pi (fun _ => Set.Iio α)
              have hKc : Convex ℝ K := by
                rintro z1 ⟨x1, hx1, h1⟩ z2 ⟨x2, hx2, h2⟩ a b ha hb hab
                refine ⟨a • x1 + b • x2, hXc hx1 hx2 ha hb hab, fun i => ?_⟩
                have := hfconv (yi i) (hyiY i) x1 hx1 x2 hx2 a b ha hb hab
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                have := mul_le_mul_of_nonneg_left (h1 i) ha
                have := mul_le_mul_of_nonneg_left (h2 i) hb
                linarith
              have hOc : Convex ℝ O := convex_pi (fun _ _ => convex_Iio α)
              have hOo : IsOpen O := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Iio)
              have hdisj : Disjoint O K := by
                rw [Set.disjoint_left]
                rintro z hzO ⟨x, hx, hz⟩
                obtain ⟨i, hi⟩ := hcov' x hx
                have := hzO i (Set.mem_univ _)
                simp only [Set.mem_Iio] at this
                linarith [hz i]
              obtain ⟨φ, u, hφO, hφK⟩ := geometric_hahn_banach_open hOc hOo hKc hdisj
              let e : {x // x ∈ t} → {x // x ∈ t} → ℝ := fun i j => if i = j then 1 else 0
              obtain ⟨lam, hlamdef⟩ : ∃ lam : {x // x ∈ t} → ℝ, ∀ i, lam i = φ (e i) := ⟨_, fun _ => rfl⟩
              have hφ : ∀ z, φ z = ∑ i, z i * lam i := by
                intro z
                have := LinearMap.pi_apply_eq_sum_univ (φ : ({x // x ∈ t} → ℝ) →ₗ[ℝ] ℝ) z
                simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
                rw [this]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [hlamdef]
              have hb0 : (fun i => f xbar (yi i)) ∈ K := ⟨xbar, hxbar.1, fun i => le_rfl⟩
              have hlam : ∀ i, 0 ≤ lam i := by
                intro i
                by_contra hneg
                push Not at hneg
                set s := (φ (fun i => f xbar (yi i)) - u + 1) / (-lam i) with hs
                have hu0 := hφK _ hb0
                have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
                have hz : (fun i => f xbar (yi i)) + s • e i ∈ K := by
                  refine ⟨xbar, hxbar.1, fun j => ?_⟩
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
                  split_ifs <;> nlinarith
                have h1 := hφK _ hz
                rw [map_add, map_smul, smul_eq_mul, ← hlamdef] at h1
                have h2 : s * lam i = -(φ (fun i => f xbar (yi i)) - u + 1) := by
                  have hne : lam i ≠ 0 := hneg.ne
                  rw [hs]; field_simp
                linarith
              set S := ∑ i, lam i with hSdef
              have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => hlam i)
              have hconst : ∀ c', c' < α → c' * S < u := by
                intro c' hc'
                have := hφO (fun _ => c') (fun i _ => hc')
                rw [hφ] at this
                rwa [hSdef, Finset.mul_sum]
              have hK : ∀ x ∈ X, u ≤ ∑ i, f x (yi i) * lam i := by
                intro x hx
                have := hφK (fun i => f x (yi i)) ⟨x, hx, fun _ => le_rfl⟩
                rwa [hφ] at this
              have hSpos : 0 < S := by
                rcases hS0.lt_or_eq with h | h
                · exact h
                · exfalso
                  have hall : ∀ i, lam i = 0 := by
                    intro i
                    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hlam i)).1 h.symm i (Finset.mem_univ _)
                  have h1 := hconst (α - 1) (by linarith)
                  have h2 := hK xbar hxbar.1
                  simp [hall] at h2
                  rw [← h] at h1
                  linarith
              have hαS : α * S ≤ u := by
                by_contra hcon
                push Not at hcon
                have := hconst (u / S) (by rw [div_lt_iff₀ hSpos]; exact hcon)
                rw [div_mul_cancel₀ _ hSpos.ne'] at this
                exact lt_irrefl _ this
              let μ : {x // x ∈ t} → ℝ := fun i => lam i / S
              have hμ0 : ∀ i ∈ Finset.univ, 0 ≤ μ i := fun i _ => div_nonneg (hlam i) hS0
              have hμ1 : ∑ i ∈ Finset.univ, μ i = 1 := by
                simp only [μ]; rw [← Finset.sum_div, ← hSdef]; exact div_self hSpos.ne'
              refine ⟨∑ i, μ i • yi i, hYc.sum_mem hμ0 hμ1 (fun i _ => hyiY i), fun x hx => ?_⟩
              have hj := (hfconc x hx).le_map_sum hμ0 hμ1 (fun i _ => hyiY i)
              refine le_trans ?_ hj
              simp only [smul_eq_mul, μ]
              have : ∑ i, lam i / S * f x (yi i) = (∑ i, f x (yi i) * lam i) / S := by
                rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
              rw [this, le_div_iff₀ hSpos]
              linarith [hK x hx]
            have hVf : minimaxValue X Y f = sSup ((fun y' => f xbar y') '' Y) := by
              refine le_antisymm (kf.2.1 xbar hxbar.1) ?_
              unfold minimaxValue
              refine le_csInf (hXne.image _) ?_
              rintro _ ⟨x', hx', rfl⟩
              exact hxbar.2 x' hx'
            have hsaddle : minimaxValue X Y f ≤ sInf ((fun x' => f x' ybar) '' X) := by
              by_contra hcon
              push Not at hcon
              obtain ⟨y0, hy0, h0⟩ := hmm ((sInf ((fun x' => f x' ybar) '' X) + minimaxValue X Y f) / 2)
                (by linarith)
              have h1 : (sInf ((fun x' => f x' ybar) '' X) + minimaxValue X Y f) / 2 ≤
                  sInf ((fun x' => f x' y0) '' X) := by
                refine le_csInf (hXne.image _) ?_
                rintro _ ⟨x', hx', rfl⟩
                exact h0 x' hx'
              have h2 := hybar.2 y0 hy0
              linarith
            constructor
            · have : minimaxValue X Y f - c * RY ybar ≤ minimaxValue X Y g := by
                unfold minimaxValue
                refine le_csInf (hXne.image _) ?_
                rintro _ ⟨x, hx, rfl⟩
                have h1 := kg.1 x hx ybar hybar.1
                rw [hg] at h1
                have h2 := kf.2.2 ybar hybar.1 x hx
                have h3 := mul_nonneg hc (hRXnn x hx)
                unfold minimaxValue at hsaddle
                linarith
              linarith
            · have h1 := kg.2.1 xbar hxbar.1
              have h2 : sSup ((fun y' => g xbar y') '' Y) ≤ sSup ((fun y' => f xbar y') '' Y) + c * RX xbar := by
                refine csSup_le (hYne.image _) ?_
                rintro _ ⟨y, hy, rfl⟩
                simp only
                rw [hg]
                have := kf.1 xbar hxbar.1 y hy
                have := mul_nonneg hc (hRYnn y hy)
                linarith
              linarith
