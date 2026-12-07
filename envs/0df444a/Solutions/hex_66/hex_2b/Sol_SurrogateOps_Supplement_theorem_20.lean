-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_20
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:40:05.748156+00:00
-- url     : https://prove2.me/submissions/4b90a0e5-8a07-4778-85db-f10cb69082ef

import Mathlib
import Definitions.hex_82.hex_a5.Def_SurrogateOps_FunAccNear
import Definitions.hex_6c.hex_93.Def_SurrogateOps_GradAccNear
import Definitions.hex_ae.hex_b0.Def_SurrogateOps_HessAccNear

namespace SurrogateOps.Supplement

/-- **Theorem 20 (Hessian accuracy near `x0`).** Chen, Hare, Jarry-Bolduc, Error Analysis of
Surrogate Models Constructed through Operations on Sub-models, arXiv:2112.08411v1, Theorem 20, p.12.
For `F = f₁⋯f_n` and `F̃_Δ = f̃_{1,Δ}⋯f̃_{n,Δ}`, if each class provides order-`N^f_i` function,
order-`N^g_i` gradient and order-`N^h_i` Hessian accuracy of `f_i` near `x0`, then `{F̃_Δ}` provides
order-`N^{fgh}_F` Hessian accuracy of `F` near `x0`, `N^{fgh}_F = min{N^f_i, N^g_i, N^h_i : i = 1, …, n}`.

**Formalization Note.** `Fin n` replaces `{1, …, n}`; `IsLeast (Set.range Nf ∪ Set.range Ng ∪
Set.range Nh) NF` says `NF` is the minimum of all orders and forces `n ≥ 1`. `∇²f̃_{i,Δ}(x)` must exist
on `B_Δ(x0)`; `hm` states that (`ContDiffAt`: every `C²` model qualifies). -/
theorem theorem_20_p2o_stage3 {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (fm : Fin n → ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar NF : ℝ) (Nf Ng Nh κf κg κh : Fin n → ℝ)
    (hΔbar : 0 < Δbar) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hm : ∀ i, ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, ContDiffAt ℝ 2 (fm i Δ) x)
    (hfa : ∀ i, FunAccNear (f i) (fm i) x0 Δbar (Nf i) (κf i))
    (hg : ∀ i, GradAccNear (f i) (fm i) x0 Δbar (Ng i) (κg i))
    (hh : ∀ i, HessAccNear (f i) (fm i) x0 Δbar (Nh i) (κh i))
    (hNF : IsLeast (Set.range Nf ∪ Set.range Ng ∪ Set.range Nh) NF) :
    ∃ κ, HessAccNear (fun x => ∏ i, f i x) (fun Δ x => ∏ i, fm i Δ x) x0 Δbar NF κ := by
      classical
      have hNF0 : 0 ≤ NF := by
        rcases hNF.1 with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
        · exact (hfa i).1
        · exact (hg i).1
        · exact (hh i).1
      -- generic smul bound
      have smulB : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a a' : ℝ) (X X' : F)
          (C e : ℝ), |a - a'| ≤ e → ‖X‖ ≤ C → |a'| ≤ C → ‖X - X'‖ ≤ e → 0 ≤ C → 0 ≤ e →
          ‖a • X - a' • X'‖ ≤ 2 * (C * e) := by
        intro F _ _ a a' X X' C e h1 h2 h3 h4 hC he
        have hr : a • X - a' • X' = (a - a') • X + a' • (X - X') := by
          rw [sub_smul, smul_sub]; abel
        rw [hr]
        calc _ ≤ ‖(a - a') • X‖ + ‖a' • (X - X')‖ := norm_add_le _ _
          _ = |a - a'| * ‖X‖ + |a'| * ‖X - X'‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ e * C + C * e := add_le_add (mul_le_mul h1 h2 (norm_nonneg _) he)
              (mul_le_mul h3 h4 (norm_nonneg _) hC)
          _ = 2 * (C * e) := by ring
      have srB : ∀ (A A' B B' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (C e : ℝ), ‖A - A'‖ ≤ e →
          ‖B‖ ≤ C → ‖A'‖ ≤ C → ‖B - B'‖ ≤ e → 0 ≤ C → 0 ≤ e →
          ‖A.smulRight B - A'.smulRight B'‖ ≤ 2 * (C * e) := by
        intro A A' B B' C e h1 h2 h3 h4 hC he
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.smulRight_apply]
        have hr : A v • B - A' v • B' = (A v - A' v) • B + A' v • (B - B') := by
          ext w
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
          ring
        rw [hr]
        have k1 : |A v - A' v| ≤ e * ‖v‖ := by
          have := (A - A').le_opNorm v
          rw [ContinuousLinearMap.sub_apply, Real.norm_eq_abs] at this
          exact this.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
        have k2 : |A' v| ≤ C * ‖v‖ := by
          have := A'.le_opNorm v
          rw [Real.norm_eq_abs] at this
          exact this.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
        calc _ ≤ ‖(A v - A' v) • B‖ + ‖A' v • (B - B')‖ := norm_add_le _ _
          _ = |A v - A' v| * ‖B‖ + |A' v| * ‖B - B'‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ (e * ‖v‖) * C + (C * ‖v‖) * e := add_le_add
              (mul_le_mul k1 h2 (norm_nonneg _) (by positivity))
              (mul_le_mul k2 h4 (norm_nonneg _) (by positivity))
          _ = 2 * (C * e) * ‖v‖ := by ring
      -- Hessian product formula
      have hessF : ∀ (a b : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
          ContDiffAt ℝ 2 a x → ContDiffAt ℝ 2 b x →
          fderiv ℝ (fderiv ℝ (fun y => a y * b y)) x =
            a x • fderiv ℝ (fderiv ℝ b) x + (fderiv ℝ a x).smulRight (fderiv ℝ b x) +
            (b x • fderiv ℝ (fderiv ℝ a) x + (fderiv ℝ b x).smulRight (fderiv ℝ a x)) := by
        intro a b x ha hb
        have h1 : fderiv ℝ (fun y => a y * b y) =ᶠ[nhds x]
            fun y => a y • fderiv ℝ b y + b y • fderiv ℝ a y := by
          filter_upwards [ha.eventually (by simp), hb.eventually (by simp)] with y hay hby
          exact fderiv_fun_mul (hay.differentiableAt (by norm_num)) (hby.differentiableAt (by norm_num))
        rw [h1.fderiv_eq]
        have hda : DifferentiableAt ℝ a x := ha.differentiableAt (by norm_num)
        have hdb : DifferentiableAt ℝ b x := hb.differentiableAt (by norm_num)
        have hdDa : DifferentiableAt ℝ (fderiv ℝ a) x :=
          (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have hdDb : DifferentiableAt ℝ (fderiv ℝ b) x :=
          (hb.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have d1 : DifferentiableAt ℝ (fun y => a y • fderiv ℝ b y) x := hda.smul hdDb
        have d2 : DifferentiableAt ℝ (fun y => b y • fderiv ℝ a y) x := hdb.smul hdDa
        rw [fderiv_fun_add d1 d2, fderiv_fun_smul hda hdDb,
          fderiv_fun_smul hdb hdDa]
      -- bounds of C² functions on the big ball
      have bnd : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 g → ∃ B, 0 ≤ B ∧
          ∀ y ∈ Metric.closedBall x0 Δbar, |g y| ≤ B ∧ ‖fderiv ℝ g y‖ ≤ B ∧
            ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ B := by
        intro g hg
        have hK : IsCompact (Metric.closedBall x0 Δbar) := isCompact_closedBall x0 Δbar
        obtain ⟨C1, h1⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
        obtain ⟨C2, h2⟩ := hK.exists_bound_of_continuousOn
          (hg.continuous_fderiv (by norm_num)).continuousOn
        obtain ⟨C3, h3⟩ := hK.exists_bound_of_continuousOn
          ((hg.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).continuousOn
        refine ⟨|C1| + |C2| + |C3|, by positivity, fun y hy => ⟨?_, ?_, ?_⟩⟩
        · have := h1 y hy
          rw [Real.norm_eq_abs] at this
          linarith [le_abs_self C1, abs_nonneg C2, abs_nonneg C3]
        · have := h2 y hy
          linarith [le_abs_self C2, abs_nonneg C1, abs_nonneg C3]
        · have := h3 y hy
          linarith [le_abs_self C3, abs_nonneg C1, abs_nonneg C2]
      -- product of two
      have prod2 : ∀ (g h : EuclideanSpace ℝ (Fin d) → ℝ) (gm hmm : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
          ContDiff ℝ 2 g → ContDiff ℝ 2 h →
          (∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, ContDiffAt ℝ 2 (gm Δ) x) →
          (∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, ContDiffAt ℝ 2 (hmm Δ) x) →
          (∃ κ, 0 ≤ κ ∧ ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
            |g x - gm Δ x| ≤ κ * Δ ^ NF ∧ ‖fderiv ℝ g x - fderiv ℝ (gm Δ) x‖ ≤ κ * Δ ^ NF ∧
            ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ (gm Δ)) x‖ ≤ κ * Δ ^ NF) →
          (∃ κ, 0 ≤ κ ∧ ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
            |h x - hmm Δ x| ≤ κ * Δ ^ NF ∧ ‖fderiv ℝ h x - fderiv ℝ (hmm Δ) x‖ ≤ κ * Δ ^ NF ∧
            ‖fderiv ℝ (fderiv ℝ h) x - fderiv ℝ (fderiv ℝ (hmm Δ)) x‖ ≤ κ * Δ ^ NF) →
          (∃ κ, 0 ≤ κ ∧ ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
            |g x * h x - gm Δ x * hmm Δ x| ≤ κ * Δ ^ NF ∧
            ‖fderiv ℝ (fun y => g y * h y) x - fderiv ℝ (fun y => gm Δ y * hmm Δ y) x‖ ≤ κ * Δ ^ NF ∧
            ‖fderiv ℝ (fderiv ℝ (fun y => g y * h y)) x -
              fderiv ℝ (fderiv ℝ (fun y => gm Δ y * hmm Δ y)) x‖ ≤ κ * Δ ^ NF) := by
        intro g h gm hmm hgc hhc hgm hhm ⟨κ1, hκ1, H1⟩ ⟨κ2, hκ2, H2⟩
        obtain ⟨B1, hB1, HB1⟩ := bnd g hgc
        obtain ⟨B2, hB2, HB2⟩ := bnd h hhc
        obtain ⟨κ, hκdef⟩ : ∃ κ, κ = max κ1 κ2 := ⟨_, rfl⟩
        have hκ : 0 ≤ κ := by rw [hκdef]; exact le_max_of_le_left hκ1
        have hK0 : 0 ≤ κ * Δbar ^ NF := mul_nonneg hκ (Real.rpow_nonneg hΔbar.le _)
        obtain ⟨C, hCdef⟩ : ∃ C, C = max B1 B2 + κ * Δbar ^ NF := ⟨_, rfl⟩
        have hBC1 : B1 + κ * Δbar ^ NF ≤ C := by rw [hCdef]; linarith [le_max_left B1 B2]
        have hBC2 : B2 + κ * Δbar ^ NF ≤ C := by rw [hCdef]; linarith [le_max_right B1 B2]
        have hC : 0 ≤ C := by linarith
        refine ⟨8 * C * κ, by positivity, ?_⟩
        intro Δ hΔ x hx
        have hxb : x ∈ Metric.closedBall x0 Δbar := Metric.closedBall_subset_closedBall hΔ.2 hx
        have hpow : Δ ^ NF ≤ Δbar ^ NF := Real.rpow_le_rpow hΔ.1.le hΔ.2 hNF0
        have hpow0 : 0 ≤ Δ ^ NF := Real.rpow_nonneg hΔ.1.le _
        obtain ⟨e, hedef⟩ : ∃ e, e = κ * Δ ^ NF := ⟨_, rfl⟩
        have he : 0 ≤ e := by rw [hedef]; positivity
        have heK : e ≤ κ * Δbar ^ NF := by rw [hedef]; exact mul_le_mul_of_nonneg_left hpow hκ
        have e1 : κ1 * Δ ^ NF ≤ e := by
          rw [hedef]; exact mul_le_mul_of_nonneg_right (hκdef ▸ le_max_left _ _) hpow0
        have e2 : κ2 * Δ ^ NF ≤ e := by
          rw [hedef]; exact mul_le_mul_of_nonneg_right (hκdef ▸ le_max_right _ _) hpow0
        have hgoal : 8 * C * κ * Δ ^ NF = 8 * (C * e) := by rw [hedef]; ring
        rw [hgoal]
        have hCe : 0 ≤ C * e := mul_nonneg hC he
        obtain ⟨a1, a2, a3⟩ := H1 Δ hΔ x hx
        obtain ⟨b1, b2, b3⟩ := H2 Δ hΔ x hx
        obtain ⟨g0, g1, g2⟩ := HB1 x hxb
        obtain ⟨h0, h1, h2⟩ := HB2 x hxb
        have a1' := a1.trans e1
        have a2' := a2.trans e1
        have a3' := a3.trans e1
        have b1' := b1.trans e2
        have b2' := b2.trans e2
        have b3' := b3.trans e2
        have g0C : |g x| ≤ C := by linarith
        have g1C : ‖fderiv ℝ g x‖ ≤ C := by linarith
        have g2C : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C := by linarith
        have h0C : |h x| ≤ C := by linarith
        have h1C : ‖fderiv ℝ h x‖ ≤ C := by linarith
        have h2C : ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C := by linarith
        have gm0C : |gm Δ x| ≤ C := by
          have := abs_sub_abs_le_abs_sub (gm Δ x) (g x)
          rw [abs_sub_comm] at this; linarith
        have gm1C : ‖fderiv ℝ (gm Δ) x‖ ≤ C := by
          have := norm_sub_norm_le (fderiv ℝ (gm Δ) x) (fderiv ℝ g x)
          rw [norm_sub_rev] at this; linarith
        have hm0C : |hmm Δ x| ≤ C := by
          have := abs_sub_abs_le_abs_sub (hmm Δ x) (h x)
          rw [abs_sub_comm] at this; linarith
        have hm1C : ‖fderiv ℝ (hmm Δ) x‖ ≤ C := by
          have := norm_sub_norm_le (fderiv ℝ (hmm Δ) x) (fderiv ℝ h x)
          rw [norm_sub_rev] at this; linarith
        have cg : ContDiffAt ℝ 2 (gm Δ) x := hgm Δ hΔ x hx
        have ch : ContDiffAt ℝ 2 (hmm Δ) x := hhm Δ hΔ x hx
        refine ⟨?_, ?_, ?_⟩
        · have := smulB (g x) (gm Δ x) (h x) (hmm Δ x) C e a1' (by rw [Real.norm_eq_abs]; exact h0C)
            gm0C (by rw [Real.norm_eq_abs]; exact b1') hC he
          simp only [smul_eq_mul, Real.norm_eq_abs] at this
          linarith
        · rw [fderiv_fun_mul (hgc.contDiffAt.differentiableAt (by norm_num))
              (hhc.contDiffAt.differentiableAt (by norm_num)),
            fderiv_fun_mul (cg.differentiableAt (by norm_num)) (ch.differentiableAt (by norm_num))]
          have reg : ∀ A B A' B' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
              A + B - (A' + B') = (A - A') + (B - B') := by intros; abel
          rw [reg]
          have t1 := smulB (g x) (gm Δ x) (fderiv ℝ h x) (fderiv ℝ (hmm Δ) x) C e a1' h1C gm0C b2' hC he
          have t2 := smulB (h x) (hmm Δ x) (fderiv ℝ g x) (fderiv ℝ (gm Δ) x) C e b1' g1C hm0C a2' hC he
          linarith [norm_add_le (g x • fderiv ℝ h x - gm Δ x • fderiv ℝ (hmm Δ) x)
            (h x • fderiv ℝ g x - hmm Δ x • fderiv ℝ (gm Δ) x)]
        · rw [hessF g h x hgc.contDiffAt hhc.contDiffAt, hessF (gm Δ) (hmm Δ) x cg ch]
          have reg : ∀ A B C' D A' B' C'' D' :
              EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
              A + B + (C' + D) - (A' + B' + (C'' + D')) =
                (A - A') + (B - B') + ((C' - C'') + (D - D')) := by
            intros; abel
          rw [reg]
          have t1 := smulB (g x) (gm Δ x) (fderiv ℝ (fderiv ℝ h) x) (fderiv ℝ (fderiv ℝ (hmm Δ)) x)
            C e a1' h2C gm0C b3' hC he
          have t2 := srB (fderiv ℝ g x) (fderiv ℝ (gm Δ) x) (fderiv ℝ h x) (fderiv ℝ (hmm Δ) x)
            C e a2' h1C gm1C b2' hC he
          have t3 := smulB (h x) (hmm Δ x) (fderiv ℝ (fderiv ℝ g) x) (fderiv ℝ (fderiv ℝ (gm Δ)) x)
            C e b1' g2C hm0C a3' hC he
          have t4 := srB (fderiv ℝ h x) (fderiv ℝ (hmm Δ) x) (fderiv ℝ g x) (fderiv ℝ (gm Δ) x)
            C e b2' g1C hm1C a2' hC he
          refine (norm_add_le (E := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
            _ _).trans ?_
          refine (add_le_add
            (norm_add_le (E := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) _ _)
            (norm_add_le (E := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) _ _)).trans ?_
          linarith
      -- single factor
      have single : ∀ i, ∃ κ, 0 ≤ κ ∧ ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
            |f i x - fm i Δ x| ≤ κ * Δ ^ NF ∧ ‖fderiv ℝ (f i) x - fderiv ℝ (fm i Δ) x‖ ≤ κ * Δ ^ NF ∧
            ‖fderiv ℝ (fderiv ℝ (f i)) x - fderiv ℝ (fderiv ℝ (fm i Δ)) x‖ ≤ κ * Δ ^ NF := by
        intro i
        obtain ⟨_, hκf, Hf⟩ := hfa i
        obtain ⟨_, hκg, Hg⟩ := hg i
        obtain ⟨_, hκh, Hh⟩ := hh i
        have l1 : NF ≤ Nf i := hNF.2 (Or.inl (Or.inl ⟨i, rfl⟩))
        have l2 : NF ≤ Ng i := hNF.2 (Or.inl (Or.inr ⟨i, rfl⟩))
        have l3 : NF ≤ Nh i := hNF.2 (Or.inr ⟨i, rfl⟩)
        have p1 : 0 ≤ κf i * Δbar ^ (Nf i - NF) := mul_nonneg hκf (Real.rpow_nonneg hΔbar.le _)
        have p2 : 0 ≤ κg i * Δbar ^ (Ng i - NF) := mul_nonneg hκg (Real.rpow_nonneg hΔbar.le _)
        have p3 : 0 ≤ κh i * Δbar ^ (Nh i - NF) := mul_nonneg hκh (Real.rpow_nonneg hΔbar.le _)
        refine ⟨κf i * Δbar ^ (Nf i - NF) + κg i * Δbar ^ (Ng i - NF) + κh i * Δbar ^ (Nh i - NF),
          by linarith, ?_⟩
        intro Δ hΔ x hx
        have hpow0 : 0 ≤ Δ ^ NF := Real.rpow_nonneg hΔ.1.le _
        have key : ∀ N k : ℝ, NF ≤ N → 0 ≤ k → k * Δ ^ N ≤ k * Δbar ^ (N - NF) * Δ ^ NF := by
          intro N k hN hk
          have : Δ ^ N = Δ ^ (N - NF) * Δ ^ NF := by
            rw [← Real.rpow_add hΔ.1]; ring_nf
          rw [this]
          calc k * (Δ ^ (N - NF) * Δ ^ NF) ≤ k * (Δbar ^ (N - NF) * Δ ^ NF) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hΔ.1.le hΔ.2 (by linarith)) hpow0) hk
            _ = _ := by ring
        have q1 := mul_nonneg p1 hpow0
        have q2 := mul_nonneg p2 hpow0
        have q3 := mul_nonneg p3 hpow0
        have k1 := key _ _ l1 hκf
        have k2 := key _ _ l2 hκg
        have k3 := key _ _ l3 hκh
        have f1 := Hf Δ hΔ x hx
        have f2 := Hg Δ hΔ x hx
        have f3 := Hh Δ hΔ x hx
        rw [add_mul, add_mul]
        refine ⟨by linarith, by linarith, by linarith⟩
      -- induction
      have ind : ∀ s : Finset (Fin n), ContDiff ℝ 2 (fun x => ∏ i ∈ s, f i x) ∧
          (∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
            ContDiffAt ℝ 2 (fun y => ∏ i ∈ s, fm i Δ y) x) ∧
          ∃ κ, 0 ≤ κ ∧ ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ,
            |(∏ i ∈ s, f i x) - ∏ i ∈ s, fm i Δ x| ≤ κ * Δ ^ NF ∧
            ‖fderiv ℝ (fun y => ∏ i ∈ s, f i y) x - fderiv ℝ (fun y => ∏ i ∈ s, fm i Δ y) x‖
              ≤ κ * Δ ^ NF ∧
            ‖fderiv ℝ (fderiv ℝ (fun y => ∏ i ∈ s, f i y)) x -
              fderiv ℝ (fderiv ℝ (fun y => ∏ i ∈ s, fm i Δ y)) x‖ ≤ κ * Δ ^ NF := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty]
          refine ⟨contDiff_const, fun _ _ _ _ => contDiffAt_const, 0, le_refl _, ?_⟩
          intro Δ hΔ x hx
          simp only [sub_self, abs_zero, norm_zero, mul_zero, fderiv_const, Pi.zero_apply,
            fderiv_zero, le_refl, and_self, zero_mul, mul_zero]
          refine ⟨trivial, trivial, ?_⟩
          exact le_of_eq (norm_zero (E := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
        | insert a s ha ih =>
          obtain ⟨h1, h2, h3⟩ := ih
          simp only [Finset.prod_insert ha]
          refine ⟨(hf a).mul h1, fun Δ hΔ x hx => (hm a Δ hΔ x hx).mul (h2 Δ hΔ x hx), ?_⟩
          exact prod2 (f a) (fun x => ∏ i ∈ s, f i x) (fm a) (fun Δ x => ∏ i ∈ s, fm i Δ x)
            (hf a) h1 (hm a) h2 (single a) h3
      obtain ⟨_, _, κ, hκ, H⟩ := ind Finset.univ
      exact ⟨κ, hNF0, hκ, fun Δ hΔ x hx => (H Δ hΔ x hx).2.2⟩

end SurrogateOps.Supplement

theorem solution : type_of% @SurrogateOps.Supplement.theorem_20_p2o_stage3 := @SurrogateOps.Supplement.theorem_20_p2o_stage3
