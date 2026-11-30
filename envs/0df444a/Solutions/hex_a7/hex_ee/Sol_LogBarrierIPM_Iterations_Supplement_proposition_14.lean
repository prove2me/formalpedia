-- Prove2me | solution 1 for LogBarrierIPM.Iterations.Supplement.proposition_14
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:33:15.017322+00:00
-- url     : https://prove2.me/submissions/6bbf19cf-acd2-48d2-9992-aa74674d05d7

import Mathlib
import Definitions.hex_bf.hex_b3.Def_LogBarrierIPM_Iterations_Supplement_TropicalLP

open Filter Matrix

open LogBarrierIPM
open LogBarrierIPM.Iterations
open LogBarrierIPM.Iterations.Supplement

open LogBarrierIPM.Curvature
set_option maxHeartbeats 0

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) Puiseux)
    (b : Fin m → Puiseux) (c : Fin n → Puiseux)
    (hstrict : StrictlyFeasibleK A b c)
    (zstar : PuiseuxSlackPoint n m) (hopt : OptimalPairK A b c zstar)
    (μ : Puiseux) (hμ : KPositive μ) :
    (tropicalSublevel A b c μ.val =
      {q | ∃ u ∈ primalSublevel A b zstar μ.val,
        ∃ v ∈ dualSublevel A c zstar μ.val, q = Fin.append u v}) ∧
    (IsTropicalPolyhedron (tropicalSublevel A b c μ.val) ∧
      TropicalBounded (tropicalSublevel A b c μ.val)) ∧
    ∀ z : PuiseuxSlackPoint n m, IsCentralK A b c μ z →
      valPoint z ∈ tropicalSublevel A b c μ.val := by
          exact (by
            have hcentral_feas : ∀ z : PuiseuxSlackPoint n m, IsCentralK A b c μ z → z ∈ kFeasible A b c := by
              intro z hz
              refine ⟨hz.mono ?_, hz.mono ?_⟩
              · intro t ht
                obtain ⟨h1, -, -, -, h5, h6, -, -⟩ := ht
                exact ⟨h1, fun j => (h5 j).le, fun i => (h6 i).le⟩
              · intro t ht
                obtain ⟨-, h2, -, -, -, -, h7, h8⟩ := ht
                refine ⟨?_, fun j => (h8 j).le, fun i => (h7 i).le⟩
                have h2' := congrArg Neg.neg h2
                simp only [neg_sub, neg_neg] at h2'
                exact h2'
            have hzero : ∀ f : Puiseux, f.val = ⊥ → ∀ t, f.eval t = 0 := by
              intro f hf t
              classical
              unfold Puiseux.val at hf
              split_ifs at hf with h
              · exact absurd hf WithBot.coe_ne_bot
              · have hc : ∀ α, f.coeff α = 0 := by
                  intro α
                  by_contra hα
                  exact h ⟨α, hα⟩
                simp [Puiseux.eval, hc]
            have hlead : ∀ f : Puiseux, ∀ a : ℝ, f.val = (a : WithBot ℝ) →
                f.coeff a ≠ 0 ∧ Tendsto (fun t => f.eval t / t ^ a) atTop (nhds (f.coeff a)) := by
              intro f a hfa
              classical
              unfold Puiseux.val at hfa
              split_ifs at hfa with hne
              swap
              · exact absurd hfa.symm WithBot.coe_ne_bot
              have ha : sSup (Function.support f.coeff) = a := WithBot.coe_injective hfa
              have hbdd : BddAbove (Function.support f.coeff) := by
                obtain ⟨α0, hα0⟩ := hne
                obtain ⟨M, hM⟩ := (f.support_finite_above α0).bddAbove
                refine ⟨max α0 M, fun α hα => ?_⟩
                by_cases h : α0 ≤ α
                · exact le_max_of_le_right (hM ⟨h, hα⟩)
                · exact le_max_of_le_left (le_of_not_ge h)
              have hle : ∀ α, f.coeff α ≠ 0 → α ≤ a := by
                intro α hα
                rw [← ha]
                exact le_csSup hbdd hα
              have hmem : f.coeff a ≠ 0 := by
                set F := {α : ℝ | a - 1 ≤ α ∧ f.coeff α ≠ 0} with hF
                have hFfin : F.Finite := f.support_finite_above (a - 1)
                obtain ⟨α1, hα1, hα1lt⟩ := exists_lt_of_lt_csSup hne (show a - 1 < sSup (Function.support f.coeff) by rw [ha]; linarith)
                have hFne : F.Nonempty := ⟨α1, hα1lt.le, hα1⟩
                have hFmem : sSup F ∈ F := hFne.csSup_mem hFfin
                have h1 : sSup (Function.support f.coeff) ≤ sSup F := by
                  apply csSup_le hne
                  intro α hα
                  by_cases h : a - 1 ≤ α
                  · exact le_csSup hFfin.bddAbove ⟨h, hα⟩
                  · push Not at h
                    exact le_trans h.le hFmem.1
                have h2 : sSup F ≤ sSup (Function.support f.coeff) :=
                  csSup_le_csSup hbdd hFne (fun α hα => hα.2)
                have : sSup F = a := by rw [← ha]; exact le_antisymm h2 h1
                rw [← this]
                exact hFmem.2
              refine ⟨hmem, ?_⟩
              obtain ⟨ρ, hρ, hsum⟩ := f.abs_summable
              set t1 := ρ + 1 with ht1
              have ht1pos : 0 < t1 := by linarith
              have hs1 := hsum t1 (by linarith)
              have hbound_sum : Summable (fun α => |f.coeff α| * t1 ^ α / t1 ^ a) := hs1.div_const _
              have key := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
                (f := fun t α => f.coeff α * t ^ α / t ^ a)
                (g := fun α => if α = a then f.coeff a else 0) hbound_sum ?_ ?_
              · rw [tsum_ite_eq] at key
                refine key.congr' ?_
                filter_upwards [eventually_gt_atTop ρ] with t ht
                simp only [Puiseux.eval]
                rw [tsum_div_const]
              · intro α
                by_cases hαa : α = a
                · subst hαa
                  simp only [if_true]
                  apply tendsto_const_nhds.congr'
                  filter_upwards [eventually_gt_atTop 0] with t ht
                  rw [mul_div_assoc, div_self (Real.rpow_pos_of_pos ht _).ne', mul_one]
                · simp only [hαa, if_false]
                  by_cases hc : f.coeff α = 0
                  · simp [hc]
                  · have hlt : α < a := lt_of_le_of_ne (hle α hc) hαa
                    have h0 := tendsto_rpow_neg_atTop (show 0 < a - α by linarith)
                    rw [neg_sub] at h0
                    have := h0.const_mul (f.coeff α)
                    rw [mul_zero] at this
                    refine this.congr' ?_
                    filter_upwards [eventually_gt_atTop 0] with t ht
                    rw [Real.rpow_sub ht, mul_div_assoc]
              · filter_upwards [eventually_ge_atTop t1] with t ht α
                have htpos : 0 < t := lt_of_lt_of_le ht1pos ht
                by_cases hc : f.coeff α = 0
                · simp [hc]
                · have hαle := hle α hc
                  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htpos _),
                    abs_of_pos (Real.rpow_pos_of_pos htpos _), mul_div_assoc, mul_div_assoc]
                  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                  rw [← Real.rpow_sub htpos, ← Real.rpow_sub ht1pos]
                  exact Real.rpow_le_rpow_of_nonpos ht1pos ht (by linarith)
            have hμval : μ.val ≠ ⊥ := by
              intro h
              obtain ⟨t, ht⟩ := hμ.exists
              rw [hzero μ h t] at ht
              exact lt_irrefl _ ht
            have hprod : ∀ f g : Puiseux, (∀ᶠ t in atTop, f.eval t * g.eval t = μ.eval t) →
                f.val + g.val ≤ μ.val := by
              intro f g hfg
              by_cases hfb : f.val = ⊥
              · rw [hfb, WithBot.bot_add]; exact bot_le
              by_cases hgb : g.val = ⊥
              · rw [hgb, WithBot.add_bot]; exact bot_le
              obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hfb
              obtain ⟨b', hb⟩ := WithBot.ne_bot_iff_exists.mp hgb
              obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp hμval
              rw [← ha, ← hb, ← hv, ← WithBot.coe_add, WithBot.coe_le_coe]
              by_contra hlt
              push Not at hlt
              obtain ⟨hfa0, hfa⟩ := hlead f a ha.symm
              obtain ⟨hgb0, hgb'⟩ := hlead g b' hb.symm
              obtain ⟨-, hμv⟩ := hlead μ v hv.symm
              have h1 := hfa.mul hgb'
              have h0 := tendsto_rpow_neg_atTop (show 0 < a + b' - v by linarith)
              rw [neg_sub] at h0
              have h2 := hμv.mul h0
              rw [mul_zero] at h2
              have h3 : Tendsto (fun t => f.eval t / t ^ a * (g.eval t / t ^ b')) atTop (nhds 0) := by
                refine h2.congr' ?_
                filter_upwards [hfg, eventually_gt_atTop 0] with t ht htpos
                rw [← ht, Real.rpow_sub htpos, Real.rpow_add htpos]
                field_simp
              exact mul_ne_zero hfa0 hgb0 (tendsto_nhds_unique h1 h3)
            have hup : ∀ f : Puiseux, ∀ a : ℝ, f.val ≤ a → ∃ C, ∀ᶠ t in atTop, |f.eval t| ≤ C * t ^ a := by
              intro f a hfa
              by_cases hb : f.val = ⊥
              · exact ⟨0, Eventually.of_forall fun t => by simp [hzero f hb t]⟩
              obtain ⟨a0, ha0⟩ := WithBot.ne_bot_iff_exists.mp hb
              have ha0a : a0 ≤ a := by rw [← ha0] at hfa; exact WithBot.coe_le_coe.mp hfa
              obtain ⟨-, hT⟩ := hlead f a0 ha0.symm
              refine ⟨|f.coeff a0| + 1, ?_⟩
              have hev := hT.abs.eventually (gt_mem_nhds (show |f.coeff a0| < |f.coeff a0| + 1 by linarith))
              filter_upwards [hev, eventually_ge_atTop 1] with t h1 ht1
              have htpos : (0:ℝ) < t := by linarith
              have hpow : 0 < t ^ a0 := Real.rpow_pos_of_pos htpos _
              rw [abs_div, abs_of_pos hpow, div_lt_iff₀ hpow] at h1
              calc |f.eval t| ≤ (|f.coeff a0| + 1) * t ^ a0 := h1.le
                _ ≤ (|f.coeff a0| + 1) * t ^ a :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 ha0a) (by positivity)
            have hlow : ∀ f : Puiseux, ∀ a0 : ℝ, f.val = a0 →
                ∃ c > 0, ∀ᶠ t in atTop, c * t ^ a0 ≤ |f.eval t| := by
              intro f a0 h
              obtain ⟨h0, hT⟩ := hlead f a0 h
              have hpos := abs_pos.mpr h0
              refine ⟨|f.coeff a0| / 2, by positivity, ?_⟩
              have hev := hT.abs.eventually (lt_mem_nhds (show |f.coeff a0| / 2 < |f.coeff a0| by linarith))
              filter_upwards [hev, eventually_gt_atTop 0] with t h1 ht
              have hpow : 0 < t ^ a0 := Real.rpow_pos_of_pos ht _
              rw [abs_div, abs_of_pos hpow, lt_div_iff₀ hpow] at h1
              exact h1.le
            have hprodbd : ∀ f g : Puiseux, ∀ L : ℝ, f.val + g.val ≤ L →
                ∃ C, ∀ᶠ t in atTop, |f.eval t * g.eval t| ≤ C * t ^ L := by
              intro f g L hL
              by_cases hfb : f.val = ⊥
              · exact ⟨0, Eventually.of_forall fun t => by simp [hzero f hfb t]⟩
              by_cases hgb : g.val = ⊥
              · exact ⟨0, Eventually.of_forall fun t => by simp [hzero g hgb t]⟩
              obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hfb
              obtain ⟨b', hb⟩ := WithBot.ne_bot_iff_exists.mp hgb
              have hab : a + b' ≤ L := by
                rw [← ha, ← hb, ← WithBot.coe_add] at hL; exact WithBot.coe_le_coe.mp hL
              obtain ⟨C1, hC1⟩ := hup f a ha.ge
              obtain ⟨C2, hC2⟩ := hup g b' hb.ge
              refine ⟨C1 * C2, ?_⟩
              filter_upwards [hC1, hC2, eventually_ge_atTop 1] with t h1 h2 ht1
              have htpos : (0:ℝ) < t := by linarith
              rw [abs_mul]
              calc |f.eval t| * |g.eval t| ≤ (C1 * t ^ a) * (C2 * t ^ b') :=
                    mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
                _ = C1 * C2 * t ^ (a + b') := by rw [Real.rpow_add htpos]; ring
                _ ≤ C1 * C2 * t ^ L := by
                  apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hab)
                  have h0 : 0 ≤ C1 * t ^ a := le_trans (abs_nonneg _) h1
                  have h0' : 0 ≤ C2 * t ^ b' := le_trans (abs_nonneg _) h2
                  have hp1 : 0 < t ^ a := Real.rpow_pos_of_pos htpos _
                  have hp2 : 0 < t ^ b' := Real.rpow_pos_of_pos htpos _
                  have : 0 ≤ C1 := by
                    by_contra hn; push Not at hn; nlinarith
                  have : 0 ≤ C2 := by
                    by_contra hn; push Not at hn; nlinarith
                  positivity
            have hcore : ∀ f g : Puiseux, ∀ L C : ℝ,
                (∀ᶠ t in atTop, |f.eval t * g.eval t| ≤ C * t ^ L) → f.val + g.val ≤ L := by
              intro f g L C hfg
              by_cases hfb : f.val = ⊥
              · rw [hfb, WithBot.bot_add]; exact bot_le
              by_cases hgb : g.val = ⊥
              · rw [hgb, WithBot.add_bot]; exact bot_le
              obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hfb
              obtain ⟨b', hb⟩ := WithBot.ne_bot_iff_exists.mp hgb
              rw [← ha, ← hb, ← WithBot.coe_add, WithBot.coe_le_coe]
              by_contra hlt
              push Not at hlt
              obtain ⟨c1, hc1, h1⟩ := hlow f a ha.symm
              obtain ⟨c2, hc2, h2⟩ := hlow g b' hb.symm
              have hinf := (tendsto_rpow_atTop (show 0 < a + b' - L by linarith)).const_mul_atTop
                (show 0 < c1 * c2 by positivity)
              obtain ⟨t, ht⟩ := ((hinf.eventually (eventually_gt_atTop C)).and
                (h1.and (h2.and (hfg.and (eventually_gt_atTop 0))))).exists
              obtain ⟨hA, hB, hC, hD, hE⟩ := ht
              have hpL : 0 < t ^ L := Real.rpow_pos_of_pos hE _
              have e1 : t ^ (a + b' - L) * t ^ L = t ^ a * t ^ b' := by
                rw [← Real.rpow_add hE, ← Real.rpow_add hE]; ring_nf
              have : c1 * t ^ a * (c2 * t ^ b') ≤ |f.eval t| * |g.eval t| :=
                mul_le_mul hB hC (by positivity) (abs_nonneg _)
              rw [abs_mul] at hD
              have : c1 * c2 * t ^ (a + b' - L) * t ^ L ≤ C * t ^ L := by
                calc c1 * c2 * t ^ (a + b' - L) * t ^ L = c1 * t ^ a * (c2 * t ^ b') := by
                      rw [mul_assoc, e1]; ring
                  _ ≤ C * t ^ L := le_trans this hD
              have := le_of_mul_le_mul_right this hpL
              linarith
            have hlin : ∀ (x s : Fin n → ℝ) (w y : Fin m → ℝ) (At : Matrix (Fin m) (Fin n) ℝ)
                (bt : Fin m → ℝ) (ct : Fin n → ℝ), At *ᵥ x + w = bt → s - Atᵀ *ᵥ y = ct →
                x ⬝ᵥ s + w ⬝ᵥ y = ct ⬝ᵥ x + bt ⬝ᵥ y := by
              intro x s w y At bt ct h1 h2
              rw [← h1, ← h2]
              have hk : (Atᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (At *ᵥ x) := by
                rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
              simp only [sub_dotProduct, add_dotProduct]
              linarith [hk, dotProduct_comm s x, dotProduct_comm (At *ᵥ x) y]
            have hGapHalf : ∀ z : PuiseuxSlackPoint n m,
                tropicalGap (valPoint z) = tropicalDot (halfVal (z.1, z.2.1))
                  (halfVal (z.2.2.1, z.2.2.2)) := by
              intro z
              unfold tropicalGap tropicalDot
              simp only [valPoint, Fin.append_left, Fin.append_right, halfVal]
            let G (z : PuiseuxSlackPoint n m) (t : ℝ) : ℝ :=
              (∑ j, (z.1 j).eval t * (z.2.2.1 j).eval t) +
              ∑ i, (z.2.1 i).eval t * (z.2.2.2 i).eval t
            have hGlin : ∀ z ∈ kFeasible A b c, ∀ᶠ t in atTop,
                G z t = evalFun c t ⬝ᵥ evalFun z.1 t + evalFun b t ⬝ᵥ evalFun z.2.2.2 t := by
              intro z hz
              filter_upwards [hz.1, hz.2] with t hp hd
              exact hlin _ _ _ _ _ _ _ hp.1 hd.1
            have hGpos : ∀ z ∈ kFeasible A b c, ∀ᶠ t in atTop,
                (∀ j, 0 ≤ (z.1 j).eval t * (z.2.2.1 j).eval t) ∧
                (∀ i, 0 ≤ (z.2.1 i).eval t * (z.2.2.2 i).eval t) := by
              intro z hz
              filter_upwards [hz.1, hz.2] with t hp hd
              exact ⟨fun j => mul_nonneg (hp.2.1 j) (hd.2.1 j),
                fun i => mul_nonneg (hp.2.2 i) (hd.2.2 i)⟩
            have hGest : ∀ (z : PuiseuxSlackPoint n m) (L : ℝ),
                tropicalGap (valPoint z) ≤ (L : WithBot ℝ) →
                ∃ C : ℝ, ∀ᶠ t in atTop, G z t ≤ C * t ^ L := by
              intro z L hz
              have hx : ∀ j, (z.1 j).val + (z.2.2.1 j).val ≤ (L : WithBot ℝ) := by
                intro j
                have := (Finset.le_sup (f := fun i => valPoint z (Fin.castAdd (n+m) i) +
                  valPoint z (Fin.natAdd (n+m) i)) (Finset.mem_univ (Fin.castAdd m j))).trans hz
                simpa only [valPoint, Fin.append_left, Fin.append_right] using this
              have hw : ∀ i, (z.2.1 i).val + (z.2.2.2 i).val ≤ (L : WithBot ℝ) := by
                intro i
                have := (Finset.le_sup (f := fun i => valPoint z (Fin.castAdd (n+m) i) +
                  valPoint z (Fin.natAdd (n+m) i)) (Finset.mem_univ (Fin.natAdd n i))).trans hz
                simpa only [valPoint, Fin.append_left, Fin.append_right] using this
              choose C1 hC1 using fun j => hprodbd _ _ L (hx j)
              choose C2 hC2 using fun i => hprodbd _ _ L (hw i)
              refine ⟨(∑ j, C1 j) + ∑ i, C2 i, ?_⟩
              filter_upwards [eventually_all.mpr hC1, eventually_all.mpr hC2] with t h1 h2
              have s1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (le_abs_self _).trans (h1 j))
              have s2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (le_abs_self _).trans (h2 i))
              dsimp only [G]
              rw [add_mul, Finset.sum_mul, Finset.sum_mul]
              exact add_le_add s1 s2
            have hGval : ∀ z ∈ kFeasible A b c, ∀ L C : ℝ,
                (∀ᶠ t in atTop, G z t ≤ C * t ^ L) →
                tropicalGap (valPoint z) ≤ (L : WithBot ℝ) := by
              intro z hz L C hC
              unfold tropicalGap tropicalDot
              refine Finset.sup_le fun k _ => ?_
              refine Fin.addCases (fun j => ?_) (fun i => ?_) k
              · simp only [valPoint, Fin.append_left, Fin.append_right]
                apply hcore _ _ L C
                filter_upwards [hGpos z hz, hC] with t ht hc
                rw [abs_of_nonneg (ht.1 j)]
                have h1 : (z.1 j).eval t * (z.2.2.1 j).eval t ≤
                    ∑ j, (z.1 j).eval t * (z.2.2.1 j).eval t :=
                  Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ j)
                have h2 : 0 ≤ ∑ i, (z.2.1 i).eval t * (z.2.2.2 i).eval t :=
                  Finset.sum_nonneg (fun i _ => ht.2 i)
                dsimp only [G] at hc
                linarith
              · simp only [valPoint, Fin.append_left, Fin.append_right]
                apply hcore _ _ L C
                filter_upwards [hGpos z hz, hC] with t ht hc
                rw [abs_of_nonneg (ht.2 i)]
                have h1 : (z.2.1 i).eval t * (z.2.2.2 i).eval t ≤
                    ∑ i, (z.2.1 i).eval t * (z.2.2.2 i).eval t :=
                  Finset.single_le_sum (fun i _ => ht.2 i) (Finset.mem_univ i)
                have h2 : 0 ≤ ∑ j, (z.1 j).eval t * (z.2.2.1 j).eval t :=
                  Finset.sum_nonneg (fun j _ => ht.1 j)
                dsimp only [G] at hc
                linarith
            refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
            · ext q
              constructor
              · rintro ⟨⟨z, hz, rfl⟩, hgap⟩
                obtain ⟨L, hL⟩ := WithBot.ne_bot_iff_exists.mp hμval
                rw [← hL] at hgap
                obtain ⟨C, hC⟩ := hGest z L hgap
                refine ⟨halfVal (z.1, z.2.1), ⟨⟨(z.1, z.2.1), hz.1, rfl⟩, ?_⟩,
                  halfVal (z.2.2.1, z.2.2.2), ⟨⟨(z.2.2.1, z.2.2.2), hz.2, rfl⟩, ?_⟩, rfl⟩
                · let z' : PuiseuxSlackPoint n m := (z.1, z.2.1, zstar.2.2.1, zstar.2.2.2)
                  have hz' : z' ∈ kFeasible A b c := ⟨hz.1, hopt.1.2⟩
                  rw [← hGapHalf z', ← hL]
                  apply hGval z' hz' L C
                  filter_upwards [hC, hGlin z hz, hGlin z' hz',
                    hopt.2.2 (z.2.2.1, z.2.2.2) hz.2] with t hc he he' ho
                  rw [he']
                  dsimp only [z']
                  rw [he] at hc
                  linarith
                · let z' : PuiseuxSlackPoint n m := (zstar.1, zstar.2.1, z.2.2.1, z.2.2.2)
                  have hz' : z' ∈ kFeasible A b c := ⟨hopt.1.1, hz.2⟩
                  rw [← hGapHalf z', ← hL]
                  apply hGval z' hz' L C
                  filter_upwards [hC, hGlin z hz, hGlin z' hz',
                    hopt.2.1 (z.1, z.2.1) hz.1] with t hc he he' ho
                  rw [he']
                  dsimp only [z']
                  rw [he] at hc
                  linarith
              · rintro ⟨u, ⟨⟨p, hp, rfl⟩, hu⟩, v, ⟨⟨d, hd, rfl⟩, hv⟩, rfl⟩
                let z : PuiseuxSlackPoint n m := (p.1, p.2, d.1, d.2)
                let z1 : PuiseuxSlackPoint n m := (p.1, p.2, zstar.2.2.1, zstar.2.2.2)
                let z2 : PuiseuxSlackPoint n m := (zstar.1, zstar.2.1, d.1, d.2)
                have hz : z ∈ kFeasible A b c := ⟨hp, hd⟩
                have hz1 : z1 ∈ kFeasible A b c := ⟨hp, hopt.1.2⟩
                have hz2 : z2 ∈ kFeasible A b c := ⟨hopt.1.1, hd⟩
                refine ⟨⟨z, hz, rfl⟩, ?_⟩
                have hu : tropicalGap (valPoint z1) ≤ μ.val := by
                  simpa only [hGapHalf, z1] using hu
                have hv : tropicalGap (valPoint z2) ≤ μ.val := by
                  simpa only [hGapHalf, z2] using hv
                obtain ⟨L, hL⟩ := WithBot.ne_bot_iff_exists.mp hμval
                rw [← hL] at hu hv ⊢
                obtain ⟨C1, hC1⟩ := hGest z1 L hu
                obtain ⟨C2, hC2⟩ := hGest z2 L hv
                apply hGval z hz L (C1 + C2)
                filter_upwards [hC1, hC2, hGlin z hz, hGlin z1 hz1, hGlin z2 hz2,
                  hGlin zstar hopt.1, hGpos zstar hopt.1] with t hc1 hc2 he he1 he2 he0 hp0
                have hn : 0 ≤ G zstar t := add_nonneg
                  (Finset.sum_nonneg fun j _ => hp0.1 j) (Finset.sum_nonneg fun i _ => hp0.2 i)
                have heq : G z t + G zstar t = G z1 t + G z2 t := by
                  rw [he, he0, he1, he2]; dsimp only [z, z1, z2]; ring
                rw [add_mul]
                linarith
            · set_option maxHeartbeats 12000000 in
              exact (by
                classical
                have hcB : ∀ f : Puiseux, ∃ M : ℝ, ∀ a, f.coeff a ≠ 0 → a ≤ M := by
                  intro f
                  by_cases h : (Function.support f.coeff).Nonempty
                  · obtain ⟨a0, ha0⟩ := h
                    obtain ⟨M, hM⟩ := (f.support_finite_above a0).bddAbove
                    refine ⟨max a0 M, fun a ha => ?_⟩
                    by_cases h0 : a0 ≤ a
                    · exact (hM ⟨h0, ha⟩).trans (le_max_right _ _)
                    · exact (le_of_not_ge h0).trans (le_max_left _ _)
                  · refine ⟨0, fun a ha => ?_⟩
                    exact (h ⟨a, ha⟩).elim
                set_option maxHeartbeats 4000000 in
                have hmul : ∀ f g : Puiseux, ∃ h : Puiseux,
                    ∀ᶠ t in atTop, h.eval t = f.eval t * g.eval t := by
                  intro f g
                  obtain ⟨M, hM⟩ := hcB f
                  obtain ⟨N, hN⟩ := hcB g
                  let H (a : ℝ) := ∑' p : {p : ℝ × ℝ // p.1 + p.2 = a}, f.coeff p.1.1 * g.coeff p.1.2
                  have hfin (a : ℝ) : {p : {p : ℝ × ℝ // p.1 + p.2 = a} | f.coeff p.1.1 * g.coeff p.1.2 ≠ 0}.Finite := by
                    have hs := (f.support_finite_above (a - N)).prod (g.support_finite_above (a - M))
                    apply (hs.preimage (f := fun p : {p : ℝ × ℝ // p.1 + p.2 = a} => p.1) Subtype.val_injective.injOn).subset
                    intro p hp
                    have h1 := (mul_ne_zero_iff.mp hp).1
                    have h2 := (mul_ne_zero_iff.mp hp).2
                    exact ⟨⟨by linarith [p.2, hN _ h2], h1⟩, ⟨by linarith [p.2, hM _ h1], h2⟩⟩
                  have hHfin (c : ℝ) : {a | c ≤ a ∧ H a ≠ 0}.Finite := by
                    apply ((f.support_finite_above (c - N)).prod
                      (g.support_finite_above (c - M))).image (fun p => p.1 + p.2) |>.subset
                    intro a ha
                    have hex : ∃ p : {p : ℝ × ℝ // p.1 + p.2 = a}, f.coeff p.1.1 * g.coeff p.1.2 ≠ 0 := by
                      by_contra hh
                      push Not at hh
                      exact ha.2 (by dsimp [H]; simp [hh])
                    obtain ⟨p, hp⟩ := hex
                    have h1 := (mul_ne_zero_iff.mp hp).1
                    have h2 := (mul_ne_zero_iff.mp hp).2
                    refine ⟨p.1, ⟨⟨?_, h1⟩, ⟨?_, h2⟩⟩, p.2⟩ <;>
                      linarith [p.2, hN _ h2, hM _ h1, ha.1]
                  obtain ⟨ρ1, hρ1, hf⟩ := f.abs_summable
                  obtain ⟨ρ2, hρ2, hg⟩ := g.abs_summable
                  have hsum (t : ℝ) (ht : max ρ1 ρ2 < t) :
                      Summable (fun a => |H a| * t ^ a) ∧ (∑' a, H a * t ^ a) = f.eval t * g.eval t := by
                    have ht0 : 0 < t := lt_trans hρ1 ((le_max_left _ _).trans_lt ht)
                    have hf' := hf t ((le_max_left _ _).trans_lt ht)
                    have hg' := hg t ((le_max_right _ _).trans_lt ht)
                    have hp := hf'.mul_of_nonneg hg'
                      (fun a => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_of_lt ht0) _))
                      (fun a => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_of_lt ht0) _))
                    have hp' : Summable (fun p : ℝ × ℝ => |f.coeff p.1 * g.coeff p.2| * t ^ (p.1 + p.2)) := by
                      convert hp using 1
                      ext p
                      rw [abs_mul, Real.rpow_add ht0]
                      ring
                    have hfib := hp'.hasSum.tsum_fiberwise (fun p : ℝ × ℝ => p.1 + p.2)
                    have hdom (a : ℝ) : |H a| * t ^ a ≤
                        ∑' p : {p : ℝ × ℝ // p.1 + p.2 = a}, |f.coeff p.1.1 * g.coeff p.1.2| * t ^ (p.1.1 + p.1.2) := by
                      have hh : Summable (fun p : {p : ℝ × ℝ // p.1 + p.2 = a} =>
                          f.coeff p.1.1 * g.coeff p.1.2) := summable_of_ne_finset_zero (s := (hfin a).toFinset) (by
                        intro p hp
                        simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] using hp)
                      have hn := norm_tsum_le_tsum_norm hh.norm
                      simp only [Real.norm_eq_abs] at hn
                      calc |H a| * t ^ a ≤ (∑' p : {p : ℝ × ℝ // p.1 + p.2 = a},
                              |f.coeff p.1.1 * g.coeff p.1.2|) * t ^ a :=
                            mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg ht0.le _)
                        _ = _ := by rw [← tsum_mul_right]; apply tsum_congr; intro p; rw [p.2]
                    have hHs : Summable (fun a => |H a| * t ^ a) :=
                      Summable.of_nonneg_of_le (fun a => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht0.le _)) hdom hfib.summable
                    refine ⟨hHs, ?_⟩
                    have hs : Summable (fun p : ℝ × ℝ =>
                        (f.coeff p.1 * t ^ p.1) * (g.coeff p.2 * t ^ p.2)) := by
                      apply Summable.of_norm
                      convert hp using 1
                      ext p
                      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
                    have hf0 : Summable (fun a => f.coeff a * t ^ a) := by
                      apply Summable.of_norm
                      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)] using hf'
                    have hg0 : Summable (fun a => g.coeff a * t ^ a) := by
                      apply Summable.of_norm
                      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)] using hg'
                    have he := hs.hasSum.tsum_fiberwise (fun p : ℝ × ℝ => p.1 + p.2)
                    change (∑' a, H a * t ^ a) = (∑' a, f.coeff a * t ^ a) * (∑' a, g.coeff a * t ^ a)
                    rw [hf0.tsum_mul_tsum hg0 hs, ← he.tsum_eq]
                    apply tsum_congr
                    intro a
                    dsimp only [H]
                    rw [← tsum_mul_right]
                    apply tsum_congr
                    intro p
                    have hpow : t ^ a = t ^ p.1.1 * t ^ p.1.2 :=
                      (congrArg (fun x : ℝ => t ^ x) p.2).symm.trans (Real.rpow_add ht0 _ _)
                    rw [hpow]
                    ring
                  refine ⟨⟨H, hHfin, max ρ1 ρ2, lt_max_of_lt_left hρ1, fun t ht => (hsum t ht).1⟩, ?_⟩
                  filter_upwards [eventually_gt_atTop (max ρ1 ρ2)] with t ht
                  exact (hsum t ht).2
                have hmono : ∀ a c : ℝ, ∃ f : Puiseux,
                    (∀ t, f.eval t = c * t ^ a) ∧ (c ≠ 0 → f.val = (a : WithBot ℝ)) := by
                  intro a c
                  let f : Puiseux := ⟨fun x => if x = a then c else 0,
                    fun b => (Set.finite_singleton a).subset (by intro x hx; by_contra h; simp_all),
                    1, by norm_num, fun t ht => by
                      apply summable_of_ne_finset_zero (s := {a})
                      intro x hx
                      simp only [Finset.mem_singleton] at hx
                      simp [hx]⟩
                  refine ⟨f, ?_, ?_⟩
                  · intro t
                    simp [Puiseux.eval, f, ite_mul]
                  · intro hc
                    simp only [Puiseux.val, f]
                    have hs : Function.support (fun x : ℝ => if x = a then c else 0) = {a} := by
                      ext x; by_cases h : x = a <;> simp [h, hc]
                    rw [hs]
                    simp
                have hadd : ∀ f g : Puiseux, ∃ h : Puiseux, ∀ᶠ t in atTop, h.eval t = f.eval t + g.eval t := by
                  intro f g
                  obtain ⟨ρ1, hρ1, hf⟩ := f.abs_summable
                  obtain ⟨ρ2, hρ2, hg⟩ := g.abs_summable
                  let h : Puiseux := ⟨fun a => f.coeff a + g.coeff a,
                    fun c => ((f.support_finite_above c).union (g.support_finite_above c)).subset (by
                      intro a ha
                      by_cases hh : f.coeff a = 0
                      · right; exact ⟨ha.1, by simpa [hh] using ha.2⟩
                      · left; exact ⟨ha.1, hh⟩),
                    max ρ1 ρ2, lt_max_of_lt_left hρ1, fun t ht => by
                      have ht0 : 0 ≤ t := (hρ1.trans ((le_max_left _ _).trans_lt ht)).le
                      apply Summable.of_nonneg_of_le (fun a => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht0 _))
                        (fun a => ?_) ((hf t ((le_max_left _ _).trans_lt ht)).add (hg t ((le_max_right _ _).trans_lt ht)))
                      rw [← add_mul]
                      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.rpow_nonneg ht0 _)⟩
                  refine ⟨h, ?_⟩
                  filter_upwards [eventually_gt_atTop (max ρ1 ρ2)] with t ht
                  have ht0 : 0 < t := hρ1.trans ((le_max_left _ _).trans_lt ht)
                  have hf0 : Summable (fun a => f.coeff a * t ^ a) := by
                    apply Summable.of_norm
                    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)] using hf t ((le_max_left _ _).trans_lt ht)
                  have hg0 : Summable (fun a => g.coeff a * t ^ a) := by
                    apply Summable.of_norm
                    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)] using hg t ((le_max_right _ _).trans_lt ht)
                  simp only [Puiseux.eval, h, add_mul]
                  exact hf0.tsum_add hg0
                let Rep (f : ℝ → ℝ) : Prop := ∃ p : Puiseux, ∀ᶠ t in atTop, p.eval t = f t
                have rconst : ∀ c : ℝ, Rep (fun _ => c) := by
                  intro c
                  obtain ⟨p, hp, -⟩ := hmono 0 c
                  exact ⟨p, Eventually.of_forall fun t => by simpa using hp t⟩
                have radd : ∀ f g, Rep f → Rep g → Rep (fun t => f t + g t) := by
                  rintro f g ⟨p, hp⟩ ⟨q, hq⟩
                  obtain ⟨r, hr⟩ := hadd p q
                  exact ⟨r, by filter_upwards [hp, hq, hr] with t ht1 ht2 ht3; rw [ht3, ht1, ht2]⟩
                have rmul : ∀ f g, Rep f → Rep g → Rep (fun t => f t * g t) := by
                  rintro f g ⟨p, hp⟩ ⟨q, hq⟩
                  obtain ⟨r, hr⟩ := hmul p q
                  exact ⟨r, by filter_upwards [hp, hq, hr] with t ht1 ht2 ht3; rw [ht3, ht1, ht2]⟩
                have rneg : ∀ f, Rep f → Rep (fun t => -f t) := by
                  intro f hf
                  simpa only [neg_one_mul] using rmul _ _ (rconst (-1)) hf
                have rsum : ∀ (ι : Type) [Fintype ι] (F : ι → ℝ → ℝ),
                    (∀ i, Rep (F i)) → Rep (fun t => ∑ i, F i t) := by
                  intro ι hι F hF
                  have hsum : ∀ s : Finset ι, Rep (fun t => ∑ i ∈ s, F i t) := by
                    intro s
                    induction s using Finset.induction_on with
                    | empty => simpa using rconst 0
                    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using radd _ _ (hF i) ih
                  exact hsum Finset.univ
                have rsign : ∀ f, Rep f →
                    (∀ᶠ t in atTop, 0 < f t) ∨ (∀ᶠ t in atTop, f t < 0) ∨ (∀ᶠ t in atTop, f t = 0) := by
                  rintro f ⟨p, hp⟩
                  by_cases hb : p.val = ⊥
                  · exact Or.inr (Or.inr (hp.mono fun t ht => ht ▸ hzero p hb t))
                  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hb
                  obtain ⟨hc, hT⟩ := hlead p a ha.symm
                  rcases lt_or_gt_of_ne hc with hneg | hpos
                  · right; left
                    have he := hT.eventually (gt_mem_nhds hneg)
                    filter_upwards [he, hp, eventually_gt_atTop 0] with t ht heq ht0
                    rw [heq] at ht
                    have hh := (div_lt_iff₀ (Real.rpow_pos_of_pos ht0 _)).mp ht
                    simpa only [zero_mul] using hh
                  · left
                    have he := hT.eventually (lt_mem_nhds hpos)
                    filter_upwards [he, hp, eventually_gt_atTop 0] with t ht heq ht0
                    rw [heq] at ht
                    exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos ht0 _)).mp ht
                have hvanish : ∀ f : Puiseux, (∀ᶠ t in atTop, f.eval t = 0) → f.val = ⊥ := by
                  intro f hf
                  by_contra hb
                  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hb
                  obtain ⟨c0, hc0, hlow0⟩ := hlow f a ha.symm
                  obtain ⟨t, ht, he, hpos⟩ := (hlow0.and (hf.and (eventually_gt_atTop 0))).exists
                  rw [he, abs_zero] at ht
                  have : 0 < c0 * t ^ a := mul_pos hc0 (Real.rpow_pos_of_pos hpos _)
                  linarith
                have horder : ∀ (f : Puiseux) (L : ℝ), f.val ≤ (L : WithBot ℝ) ↔
                    ∃ C : ℝ, ∀ᶠ t in atTop, |f.eval t| ≤ C * t ^ L := by
                  intro f L
                  refine ⟨hup f L, ?_⟩
                  rintro ⟨C, hC⟩
                  obtain ⟨one, hone, hvone⟩ := hmono 0 1
                  have hh := hcore f one L C (by
                    filter_upwards [hC] with t ht
                    simpa only [hone, Real.rpow_zero, mul_one] using ht)
                  simpa only [hvone (by norm_num), WithBot.coe_zero, add_zero] using hh
                have hvalmono : ∀ f g : Puiseux,
                    (∀ᶠ t in atTop, 0 ≤ f.eval t ∧ f.eval t ≤ g.eval t) → f.val ≤ g.val := by
                  intro f g hfg
                  by_cases hg : g.val = ⊥
                  · have hf : f.val = ⊥ := hvanish f (by
                      filter_upwards [hfg] with t ht
                      rw [hzero g hg t] at ht
                      exact le_antisymm ht.2 ht.1)
                    rw [hf]; exact bot_le
                  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hg
                  rw [← ha]
                  apply (horder f a).mpr
                  obtain ⟨C, hC⟩ := hup g a ha.ge
                  refine ⟨C, ?_⟩
                  filter_upwards [hC, hfg] with t ht hfg
                  rw [abs_of_nonneg hfg.1]
                  exact hfg.2.trans ((le_abs_self _).trans ht)
                have hdecay : ∀ f : Puiseux, Tendsto f.eval atTop (nhds 0) → f.val < (0 : WithBot ℝ) := by
                  intro f hf
                  have hb : f.val ≤ (0 : WithBot ℝ) := (horder f 0).mpr ⟨1, by
                    have he := hf.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by norm_num))
                    filter_upwards [he] with t ht
                    simpa only [Real.rpow_zero, mul_one] using ht.le⟩
                  apply lt_of_le_of_ne hb
                  intro he
                  obtain ⟨hc, hT⟩ := hlead f 0 (by simpa using he)
                  simp only [Real.rpow_zero, div_one] at hT
                  exact hc (tendsto_nhds_unique hT hf)
                have habs : ∀ f : Puiseux, ∃ g : Puiseux,
                    (∀ a, g.coeff a = |f.coeff a|) ∧ g.val = f.val := by
                  intro f
                  let g : Puiseux := ⟨fun a => |f.coeff a|,
                    fun c => (f.support_finite_above c).subset (by intro a ha; simpa only [ne_eq, abs_eq_zero] using ha),
                    by simpa only [abs_abs] using f.abs_summable⟩
                  refine ⟨g, fun a => rfl, ?_⟩
                  unfold Puiseux.val
                  have hs : Function.support g.coeff = Function.support f.coeff := by
                    ext a; simp [g]
                  rw [hs]
                have hdecaynorm : ∀ f : Puiseux, f.val < (0 : WithBot ℝ) →
                    Tendsto (fun t => ∑' a, |f.coeff a| * t ^ a) atTop (nhds 0) := by
                  intro f hf
                  obtain ⟨g, hg, hgv⟩ := habs f
                  have heg (t : ℝ) : g.eval t = ∑' a, |f.coeff a| * t ^ a := by
                    simp only [Puiseux.eval, hg]
                  by_cases hb : f.val = ⊥
                  · have hh : (fun t => ∑' a, |f.coeff a| * t ^ a) = fun _ => 0 := by
                      funext t
                      rw [← heg t]
                      exact hzero g (hgv.trans hb) t
                    rw [hh]; exact tendsto_const_nhds
                  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hb
                  have ha0 : a < 0 := WithBot.coe_lt_coe.mp (show (a : WithBot ℝ) < ((0 : ℝ) : WithBot ℝ) from ha ▸ hf)
                  have ht := (hlead g a (hgv.trans ha.symm)).2.mul (tendsto_rpow_neg_atTop (show 0 < -a by linarith))
                  simp only [neg_neg, mul_zero] at ht
                  refine ht.congr' ?_
                  filter_upwards [eventually_gt_atTop 0] with t ht0
                  rw [← heg t]
                  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht0 _).ne'
                have htuple : ∀ (f : ℝ → ℝ), Summable (fun x => ‖f x‖) → ∀ n : ℕ,
                    Summable (fun u : Fin n → ℝ => ‖∏ i, f (u i)‖) ∧
                    (∑' u : Fin n → ℝ, ∏ i, f (u i)) = (∑' x, f x) ^ n := by
                  intro f hf n
                  induction n with
                  | zero =>
                    constructor
                    · simpa only [Fin.prod_univ_zero, norm_one] using (hasSum_unique (fun u : Fin 0 → ℝ => (1 : ℝ))).summable
                    · simp
                  | succ n ih =>
                    let e := Fin.consEquiv (fun _ : Fin (n+1) => ℝ)
                    have hnorm := hf.mul_norm ih.1
                    have hs := summable_mul_of_summable_norm hf ih.1
                    have he : ∀ v : ℝ × (Fin n → ℝ), (∏ i, f (e v i)) = f v.1 * ∏ i, f (v.2 i) := by
                      intro v
                      simp [e, Fin.prod_univ_succ]
                    constructor
                    · apply e.summable_iff.mp
                      change Summable (fun v : ℝ × (Fin n → ℝ) => ‖∏ i, f (e v i)‖)
                      simpa only [Function.comp_apply, he] using hnorm
                    · rw [← e.tsum_eq (fun u : Fin (n+1) → ℝ => ∏ i, f (u i))]
                      simp only [he]
                      rw [← hf.of_norm.tsum_mul_tsum ih.1.of_norm hs, ih.2, pow_succ]
                      ring
                have hgeom : ∀ r : Puiseux, r.val < (0 : WithBot ℝ) →
                    ∃ g : Puiseux, ∀ᶠ t in atTop, g.eval t = (1 - r.eval t)⁻¹ := by
                  intro r hr
                  have hb : ∃ M : ℝ, M < 0 ∧ ∀ a, r.coeff a ≠ 0 → a ≤ M := by
                    by_cases hb : r.val = ⊥
                    · refine ⟨-1, by norm_num, ?_⟩
                      intro a ha
                      have hne : (Function.support r.coeff).Nonempty := ⟨a, ha⟩
                      simp only [Puiseux.val, if_pos hne] at hb
                      exact (WithBot.coe_ne_bot hb).elim
                    · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hb
                      refine ⟨a, WithBot.coe_lt_coe.mp (show (a : WithBot ℝ) < ((0 : ℝ) : WithBot ℝ) from ha ▸ hr), ?_⟩
                      obtain ⟨M, hM⟩ := hcB r
                      intro b hb
                      have hne : (Function.support r.coeff).Nonempty := ⟨b, hb⟩
                      have hv : sSup (Function.support r.coeff) = a := by
                        have := ha.symm
                        simp only [Puiseux.val, if_pos hne] at this
                        exact WithBot.coe_injective this
                      rw [← hv]
                      exact le_csSup ⟨M, hM⟩ hb
                  obtain ⟨M, hM, hrM⟩ := hb
                  let W := (n : ℕ) × (Fin n → ℝ)
                  let E : W → ℝ := fun w => ∑ i, w.2 i
                  let C : W → ℝ := fun w => ∏ i, r.coeff (w.2 i)
                  have hCW (w : W) (hw : C w ≠ 0) : ∀ i, r.coeff (w.2 i) ≠ 0 := by
                    intro i
                    exact (Finset.prod_ne_zero_iff.mp hw) i (Finset.mem_univ i)
                  have hWfin (c : ℝ) : {w : W | c ≤ E w ∧ C w ≠ 0}.Finite := by
                    obtain ⟨K : ℕ, hK⟩ := exists_nat_ge ((-c) / (-M))
                    let F := {a : ℝ | c ≤ a ∧ r.coeff a ≠ 0}
                    have hF : F.Finite := r.support_finite_above c
                    have hlen (w : W) (hw : c ≤ E w ∧ C w ≠ 0) : w.1 ≤ K := by
                      have hE : E w ≤ (w.1 : ℝ) * M := by
                        calc E w ≤ ∑ _ : Fin w.1, M := Finset.sum_le_sum fun i _ => hrM _ (hCW w hw.2 i)
                          _ = _ := by simp
                      have hh : (w.1 : ℝ) ≤ (-c) / (-M) := (le_div_iff₀ (neg_pos.mpr hM)).mpr (by linarith [hw.1])
                      exact_mod_cast hh.trans hK
                    have hentry (w : W) (hw : c ≤ E w ∧ C w ≠ 0) (i : Fin w.1) : w.2 i ∈ F := by
                      have hn : ∀ j, w.2 j ≤ 0 := fun j => (hrM _ (hCW w hw.2 j)).trans hM.le
                      have hh : -w.2 i ≤ ∑ j, -w.2 j :=
                        Finset.single_le_sum (fun j _ => neg_nonneg.mpr (hn j)) (Finset.mem_univ i)
                      simp only [Finset.sum_neg_distrib] at hh
                      exact ⟨by linarith [hw.1], hCW w hw.2 i⟩
                    have hfn (n : ℕ) : {u : Fin n → ℝ | ∀ i, u i ∈ F}.Finite := by
                      have heq : {u : Fin n → ℝ | ∀ i, u i ∈ F} = Set.univ.pi (fun _ : Fin n => F) := by
                        ext u; exact Set.mem_univ_pi.symm
                      rw [heq]
                      exact Set.Finite.pi (fun _ : Fin n => hF)
                    have hall : (⋃ n ∈ Set.Iic K, Sigma.mk n '' {u : Fin n → ℝ | ∀ i, u i ∈ F}).Finite :=
                      (Set.finite_Iic K).biUnion (fun n hn => (hfn n).image (Sigma.mk n))
                    apply hall.subset
                    intro w hw
                    refine Set.mem_iUnion.mpr ⟨w.1, Set.mem_iUnion.mpr ⟨hlen w hw, ?_⟩⟩
                    exact ⟨w.2, hentry w hw, rfl⟩
                  let H : ℝ → ℝ := fun a => ∑' w : {w : W // E w = a}, C w.1
                  have hHfin (c : ℝ) : {a | c ≤ a ∧ H a ≠ 0}.Finite := by
                    apply ((hWfin c).image E).subset
                    intro a ha
                    have hex : ∃ w : {w : W // E w = a}, C w.1 ≠ 0 := by
                      by_contra hh
                      push Not at hh
                      exact ha.2 (by dsimp [H]; simp [hh])
                    obtain ⟨w, hw⟩ := hex
                    exact ⟨w.1, ⟨by simpa only [w.2] using ha.1, hw⟩, w.2⟩
                  obtain ⟨ρ0, hρ0, hr0⟩ := r.abs_summable
                  have hnorm := (hdecaynorm r hr).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
                  obtain ⟨ρ1, hρ1⟩ := eventually_atTop.mp hnorm
                  set ρ := max ρ0 ρ1
                  have hsums (t : ℝ) (ht : ρ < t) : Summable (fun a => |H a| * t ^ a) ∧
                      (∑' a, H a * t ^ a) = (1 - r.eval t)⁻¹ := by
                    have ht0 : 0 < t := hρ0.trans ((le_max_left _ _).trans_lt ht)
                    have hrs := hr0 t ((le_max_left _ _).trans_lt ht)
                    have hrlt := hρ1 t ((le_max_right _ _).trans ht.le)
                    let R := ∑' a, |r.coeff a| * t ^ a
                    have hR0 : 0 ≤ R := tsum_nonneg fun a => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht0.le _)
                    have hwgt (w : W) : |C w| * t ^ E w = ∏ i, (|r.coeff (w.2 i)| * t ^ (w.2 i)) := by
                      simp only [C, E, Finset.abs_prod, Finset.prod_mul_distrib]
                      rw [Real.rpow_sum_of_pos ht0]
                    have hsW : Summable (fun w : W => |C w| * t ^ E w) := by
                      apply (summable_sigma_of_nonneg (fun w => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht0.le _))).mpr
                      have hh := htuple (fun a => |r.coeff a| * t ^ a) (by simpa only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _)] using hrs)
                      refine ⟨fun n => ?_, ?_⟩
                      · simpa only [hwgt] using (hh n).1.of_norm
                      · have he : (fun n => ∑' u : Fin n → ℝ, |C ⟨n,u⟩| * t ^ E ⟨n,u⟩) = fun n => R ^ n := by
                          funext n; simp only [hwgt]; exact (hh n).2
                        rw [he]
                        apply summable_geometric_of_norm_lt_one
                        simpa only [Real.norm_eq_abs, abs_of_nonneg hR0] using hrlt
                    have hfib := hsW.hasSum.tsum_fiberwise E
                    have hdom (a : ℝ) : |H a| * t ^ a ≤ ∑' w : {w : W // E w = a}, |C w.1| * t ^ E w.1 := by
                      have hh : Summable (fun w : {w : W // E w = a} => C w.1) := by
                        have hs0 : Summable (fun w : {w : W // E w = a} => |C w.1| * t ^ E w.1) := hsW.subtype _
                        have hs1 := hs0.div_const (t ^ a)
                        apply Summable.of_norm
                        apply hs1.congr
                        intro w
                        rw [w.2, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht0 _).ne']
                        rfl
                      have hn := norm_tsum_le_tsum_norm hh.norm
                      simp only [Real.norm_eq_abs] at hn
                      calc |H a| * t ^ a ≤ (∑' w : {w : W // E w = a}, |C w.1|) * t ^ a :=
                            mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg ht0.le _)
                        _ = _ := by rw [← tsum_mul_right]; apply tsum_congr; intro w; rw [w.2]
                    refine ⟨Summable.of_nonneg_of_le (fun a => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht0.le _)) hdom hfib.summable, ?_⟩
                    have hsS : Summable (fun w : W => C w * t ^ E w) := by
                      apply Summable.of_norm
                      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)] using hsW
                    have he := hsS.hasSum.tsum_fiberwise E
                    have he1 : (∑' a, H a * t ^ a) = ∑' w : W, C w * t ^ E w := by
                      rw [← he.tsum_eq]
                      apply tsum_congr
                      intro a
                      dsimp only [H]
                      rw [← tsum_mul_right]
                      apply tsum_congr
                      intro w
                      rw [w.2]
                    rw [he1, hsS.tsum_sigma]
                    have hprod (w : W) : C w * t ^ E w = ∏ i, (r.coeff (w.2 i) * t ^ (w.2 i)) := by
                      simp only [C, E, Finset.prod_mul_distrib]
                      rw [Real.rpow_sum_of_pos ht0]
                    have hrs' : Summable (fun a => ‖r.coeff a * t ^ a‖) := by
                      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)] using hrs
                    simp only [hprod, (htuple _ hrs' _).2]
                    apply tsum_geometric_of_norm_lt_one
                    have hh := norm_tsum_le_tsum_norm hrs'
                    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)] at hh
                    exact hh.trans_lt hrlt
                  refine ⟨⟨H, hHfin, ρ, hρ0.trans_le (le_max_left _ _), fun t ht => (hsums t ht).1⟩, ?_⟩
                  filter_upwards [eventually_gt_atTop ρ] with t ht
                  exact (hsums t ht).2
                have reval : ∀ p : Puiseux, Rep p.eval := fun p => ⟨p, Eventually.of_forall fun _ => rfl⟩
                have rcongr : ∀ f g : ℝ → ℝ, (∀ᶠ t in atTop, f t = g t) → Rep f → Rep g := by
                  rintro f g hfg ⟨p,hp⟩
                  exact ⟨p, by filter_upwards [hp,hfg] with t ht1 ht2; exact ht1.trans ht2⟩
                have rinv : ∀ f : ℝ → ℝ, Rep f → Rep (fun t => (f t)⁻¹) := by
                  rintro f ⟨p,hp⟩
                  suffices hh : Rep (fun t => (p.eval t)⁻¹) from
                    rcongr _ _ (hp.mono fun t ht => congrArg Inv.inv ht) hh
                  by_cases hb : p.val = ⊥
                  · exact rcongr _ _ (Eventually.of_forall fun t => by rw [hzero p hb t, _root_.inv_zero]) (rconst 0)
                  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hb
                  obtain ⟨hc, hT⟩ := hlead p a ha.symm
                  obtain ⟨s, hs, -⟩ := hmono (-a) (p.coeff a)⁻¹
                  obtain ⟨r, hr⟩ := radd _ _ (rconst 1) (rneg _ (rmul _ _ (reval s) (reval p)))
                  have hT1 : Tendsto (fun t => s.eval t * p.eval t) atTop (nhds 1) := by
                    have ht := hT.div_const (p.coeff a)
                    rw [div_self hc] at ht
                    refine ht.congr' ?_
                    filter_upwards [eventually_gt_atTop 0] with t ht0
                    rw [hs, Real.rpow_neg ht0.le]
                    ring
                  have hTr : Tendsto r.eval atTop (nhds 0) := by
                    have ht : Tendsto (fun t : ℝ => 1 - s.eval t * p.eval t) atTop (nhds ((1 : ℝ) - 1)) := tendsto_const_nhds.sub hT1
                    rw [sub_self] at ht
                    apply ht.congr'
                    filter_upwards [hr] with t ht
                    simpa only [sub_eq_add_neg] using ht.symm
                  obtain ⟨g, hg⟩ := hgeom r (hdecay r hTr)
                  apply rcongr _ _ ?_ (rmul _ _ (reval g) (reval s))
                  filter_upwards [hg, hr, eventually_gt_atTop 0] with t hgt hrt ht0
                  have hs0 : s.eval t ≠ 0 := by rw [hs]; exact mul_ne_zero (inv_ne_zero hc) (Real.rpow_pos_of_pos ht0 _).ne'
                  rw [hgt, hrt]
                  have hden : 1 - (1 + -(s.eval t * p.eval t)) = s.eval t * p.eval t := by ring
                  rw [hden, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
                have hlimval : ∀ (f : Puiseux) (a l : ℝ), l ≠ 0 →
                    Tendsto (fun t => f.eval t / t ^ a) atTop (nhds l) → f.val = (a : WithBot ℝ) := by
                  intro f a l hl hT
                  have hv : f.val ≤ (a : WithBot ℝ) := (horder f a).mpr ⟨|l| + 1, by
                    have he := hT.abs.eventually (gt_mem_nhds (show |l| < |l| + 1 by linarith))
                    filter_upwards [he, eventually_gt_atTop 0] with t ht ht0
                    have hp := Real.rpow_pos_of_pos ht0 a
                    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp] at ht
                    exact ht.le⟩
                  by_cases hb : f.val = ⊥
                  · have h0 : Tendsto (fun t => f.eval t / t ^ a) atTop (nhds 0) := by
                      simpa only [hzero f hb, zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (nhds 0))
                    exact (hl (tendsto_nhds_unique hT h0)).elim
                  obtain ⟨a0, ha0⟩ := WithBot.ne_bot_iff_exists.mp hb
                  have hle : a0 ≤ a := WithBot.coe_le_coe.mp (ha0 ▸ hv)
                  by_cases he : a0 = a
                  · exact ha0.symm.trans (congrArg (fun a : ℝ => (a : WithBot ℝ)) he)
                  have hlt : a0 < a := lt_of_le_of_ne hle he
                  have h0 := (hlead f a0 ha0.symm).2.mul
                    (tendsto_rpow_neg_atTop (show 0 < a - a0 by linarith))
                  rw [mul_zero] at h0
                  have h0' : Tendsto (fun t => f.eval t / t ^ a) atTop (nhds 0) := by
                    refine h0.congr' ?_
                    filter_upwards [eventually_gt_atTop 0] with t ht0
                    rw [Real.rpow_neg ht0.le, Real.rpow_sub ht0]
                    field_simp
                  exact (hl (tendsto_nhds_unique hT h0')).elim
                have hvalmul : ∀ f g h : Puiseux,
                    (∀ᶠ t in atTop, h.eval t = f.eval t * g.eval t) → h.val = f.val + g.val := by
                  intro f g h hh
                  by_cases hf : f.val = ⊥
                  · rw [hf, WithBot.bot_add]
                    apply hvanish h
                    filter_upwards [hh] with t ht
                    rw [ht, hzero f hf t, zero_mul]
                  by_cases hg : g.val = ⊥
                  · rw [hg, WithBot.add_bot]
                    apply hvanish h
                    filter_upwards [hh] with t ht
                    rw [ht, hzero g hg t, mul_zero]
                  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hf
                  obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp hg
                  obtain ⟨hf0,hTf⟩ := hlead f a ha.symm
                  obtain ⟨hg0,hTg⟩ := hlead g b hb.symm
                  rw [←ha, ←hb, ← WithBot.coe_add]
                  apply hlimval h (a+b) (f.coeff a * g.coeff b) (mul_ne_zero hf0 hg0)
                  apply (hTf.mul hTg).congr'
                  filter_upwards [hh, eventually_gt_atTop 0] with t ht ht0
                  rw [ht, Real.rpow_add ht0]
                  field_simp
                have hvalinv : ∀ f g : Puiseux,
                    (∀ᶠ t in atTop, g.eval t = (f.eval t)⁻¹) → f.val ≠ ⊥ →
                    ∀ a : ℝ, f.val = (a : WithBot ℝ) → g.val = ((-a : ℝ) : WithBot ℝ) := by
                  intro f g hg hf a ha
                  obtain ⟨hc,hT⟩ := hlead f a ha
                  apply hlimval g (-a) (f.coeff a)⁻¹ (inv_ne_zero hc)
                  apply (hT.inv₀ hc).congr'
                  filter_upwards [hg, eventually_gt_atTop 0] with t ht ht0
                  rw [ht, Real.rpow_neg ht0.le, inv_div]
                  simp only [div_eq_mul_inv, inv_inv]
                  ring
                have hvalsum : ∀ (ι : Type) [Fintype ι] (f : ι → Puiseux) (g : Puiseux),
                    (∀ᶠ t in atTop, ∀ i, 0 ≤ (f i).eval t) →
                    (∀ᶠ t in atTop, g.eval t = ∑ i, (f i).eval t) →
                    g.val = Finset.univ.sup (fun i => (f i).val) := by
                  intro ι hι f g hf hg
                  apply le_antisymm
                  · by_cases hb : (Finset.univ.sup (fun i => (f i).val)) = ⊥
                    · have hv i : (f i).val = ⊥ := by
                        apply le_bot_iff.mp
                        rw [←hb]
                        exact Finset.le_sup (f := fun i => (f i).val) (Finset.mem_univ i)
                      rw [hb]
                      apply le_of_eq
                      apply hvanish g
                      filter_upwards [hg] with t ht
                      simp only [ht, hzero _ (hv _), Finset.sum_const_zero]
                    obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hb
                    rw [←ha]
                    apply (horder g a).mpr
                    have hle i : (f i).val ≤ (a : WithBot ℝ) := by
                      rw [ha]; exact Finset.le_sup (f := fun i => (f i).val) (Finset.mem_univ i)
                    choose C hC using fun i => hup (f i) a (hle i)
                    refine ⟨∑ i, C i, ?_⟩
                    filter_upwards [hg, eventually_all.mpr hC] with t ht hc
                    rw [ht, Finset.sum_mul]
                    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hc i)
                  · apply Finset.sup_le
                    intro i hi
                    apply hvalmono (f i) g
                    filter_upwards [hf, hg] with t ht he
                    refine ⟨ht i, ?_⟩
                    rw [he]
                    exact Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ i)
                have hpositive : ∀ f : Puiseux, (∀ᶠ t in atTop, 0 ≤ f.eval t) → f.val ≠ ⊥ →
                    ∀ᶠ t in atTop, 0 < f.eval t := by
                  intro f hf hv
                  rcases rsign f.eval (reval f) with hp | hn | hz
                  · exact hp
                  · obtain ⟨t, ht, ht'⟩ := (hf.and hn).exists
                    exact (not_lt_of_ge ht ht').elim
                  · exact (hv (hvanish f hz)).elim
                have hratio : ∀ f g h : Puiseux, g.val ≠ ⊥ → ∃ r : Puiseux,
                    (∀ᶠ t in atTop, r.eval t = f.eval t / g.eval t * h.eval t) ∧
                    r.val = f.val + (((-WithBot.unbotD 0 g.val : ℝ) : WithBot ℝ)) + h.val := by
                  intro f g h hg
                  obtain ⟨gi,hgi⟩ := rinv g.eval (reval g)
                  obtain ⟨fg,hfg⟩ := hmul f gi
                  obtain ⟨r,hr⟩ := hmul fg h
                  refine ⟨r, ?_, ?_⟩
                  · filter_upwards [hgi,hfg,hr] with t ht1 ht2 ht3
                    rw [ht3,ht2,ht1,div_eq_mul_inv]
                  · obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hg
                    rw [hvalmul _ _ _ hr, hvalmul _ _ _ hfg, hvalinv g gi hgi hg a ha.symm, ←ha]
                    simp only [WithBot.unbotD_coe]
                have hconeNec : ∀ (ι : Type) [Fintype ι] (d : ℕ) (U : ι → Fin d → Puiseux)
                    (z : Fin d → Puiseux),
                    (∀ᶠ t in atTop, ∀ i k, 0 ≤ (U i k).eval t) →
                    (∀ᶠ t in atTop, ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
                      ∀ k, (z k).eval t = ∑ i, w i * (U i k).eval t) →
                    ∀ (k : Fin d) (σ : (i : ι) → {j : Fin d // (U i j).val ≠ ⊥}),
                      (z k).val ≤ Finset.univ.sup (fun i =>
                        (U i k).val + (((-WithBot.unbotD 0 (U i (σ i).1).val : ℝ) : WithBot ℝ)) + (z (σ i).1).val) := by
                  intro ι hι d U z hU hz k σ
                  have hzpos : ∀ᶠ t in atTop, ∀ k, 0 ≤ (z k).eval t := by
                    filter_upwards [hU,hz] with t ht ⟨w,hw,he⟩ k
                    rw [he]
                    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ht i k)
                  have hp : ∀ᶠ t in atTop, ∀ i, 0 < (U i (σ i).1).eval t :=
                    eventually_all.mpr (fun i => hpositive _ (hU.mono fun t ht => ht i _) (σ i).2)
                  choose r hr hrv using fun i => hratio (U i k) (U i (σ i).1) (z (σ i).1) (σ i).2
                  obtain ⟨s,hs⟩ := rsum ι (fun i => (r i).eval) (fun i => reval _)
                  have hrpos : ∀ᶠ t in atTop, ∀ i, 0 ≤ (r i).eval t := by
                    filter_upwards [hU,hzpos,hp,eventually_all.mpr hr] with t hu hz hp hr i
                    rw [hr i]
                    exact mul_nonneg (div_nonneg (hu i k) (hp i).le) (hz _)
                  suffices hc : (z k).val ≤ s.val by
                    simpa only [hvalsum ι r s hrpos hs, hrv] using hc
                  apply hvalmono (z k) s
                  filter_upwards [hU,hz,hzpos,hp,eventually_all.mpr hr,hs] with t hu ⟨w,hw,he⟩ hz hp hr hs
                  refine ⟨hz k, ?_⟩
                  rw [hs, he]
                  apply Finset.sum_le_sum
                  intro i hi
                  rw [hr i]
                  have hx : w i * (U i (σ i).1).eval t ≤ (z (σ i).1).eval t := by
                    rw [he]
                    exact Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hu j _)) (Finset.mem_univ i)
                  have hx' := mul_le_mul_of_nonneg_left hx (div_nonneg (hu i k) (hp i).le)
                  have heq : (U i k).eval t / (U i (σ i).1).eval t *
                      (w i * (U i (σ i).1).eval t) = w i * (U i k).eval t := by
                    field_simp [(hp i).ne'] <;> ring
                  rwa [heq] at hx'
                have hshift : ∀ (r a : ℝ) (u v : WithBot ℝ),
                    (r : WithBot ℝ) + u ≤ v + (a : WithBot ℝ) → ((r-a : ℝ) : WithBot ℝ) + u ≤ v := by
                  intro r a u v h
                  by_cases hu : u = ⊥
                  · simp [hu]
                  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp hu
                  rw [←hu] at h ⊢
                  by_cases hv : v = ⊥
                  · simp only [hv, WithBot.bot_add, ← WithBot.coe_add] at h
                    exact (not_le_of_gt (WithBot.bot_lt_coe _) h).elim
                  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp hv
                  rw [←hv] at h ⊢
                  simp only [← WithBot.coe_add, WithBot.coe_le_coe] at h ⊢
                  linarith
                have hfit : ∀ (ι : Type) [Fintype ι] (d : ℕ) (U : ι → Fin d → Puiseux),
                    (∀ i, ∃ j, (U i j).val ≠ ⊥) → ∀ q : Fin d → WithBot ℝ,
                    (∀ (k : Fin d) (σ : (i : ι) → {j : Fin d // (U i j).val ≠ ⊥}),
                      q k ≤ Finset.univ.sup (fun i => (U i k).val +
                        (((-WithBot.unbotD 0 (U i (σ i).1).val : ℝ) : WithBot ℝ)) + q (σ i).1)) →
                    ∀ k, q k ≠ ⊥ → ∃ i, (U i k).val ≠ ⊥ ∧
                      ∀ j, q k + (U i j).val ≤ q j + (U i k).val := by
                  intro ι hι d U hU q hq k hk
                  by_contra hn
                  have hex (i : ι) : ∃ j : Fin d, (U i j).val ≠ ⊥ ∧
                      (U i k).val + (((-WithBot.unbotD 0 (U i j).val : ℝ) : WithBot ℝ)) + q j < q k := by
                    by_cases hi : (U i k).val = ⊥
                    · obtain ⟨j,hj⟩ := hU i
                      refine ⟨j,hj,?_⟩
                      simpa only [hi, WithBot.bot_add] using (bot_lt_iff_ne_bot.mpr hk)
                    have hj : ∃ j, ¬(q k + (U i j).val ≤ q j + (U i k).val) := by
                      by_contra hh
                      push Not at hh
                      exact hn ⟨i,hi,hh⟩
                    obtain ⟨j,hj⟩ := hj
                    have hj0 : (U i j).val ≠ ⊥ := by
                      intro hb
                      simp only [hb, WithBot.add_bot, bot_le] at hj
                      exact hj trivial
                    refine ⟨j,hj0,?_⟩
                    obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hk
                    obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hj0
                    obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp hi
                    rw [←ha,←hb,←hr,WithBot.unbotD_coe]
                    by_cases hqj : q j = ⊥
                    · rw [hqj,WithBot.add_bot]; exact WithBot.bot_lt_coe _
                    obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp hqj
                    rw [←hs, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_lt_coe]
                    rw [←ha,←hb,←hr,←hs,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at hj
                    linarith
                  choose j hj hlt using hex
                  let σ : (i : ι) → {j : Fin d // (U i j).val ≠ ⊥} := fun i => ⟨j i,hj i⟩
                  have hlt' : Finset.univ.sup (fun i => (U i k).val +
                      (((-WithBot.unbotD 0 (U i (σ i).1).val : ℝ) : WithBot ℝ)) + q (σ i).1) < q k :=
                    (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr hk)).mpr (fun i _ => hlt i)
                  exact not_lt_of_ge (hq k σ) hlt'
                have hconeSuf : ∀ (ι : Type) [Fintype ι] (d : ℕ) (U : ι → Fin d → Puiseux),
                    (∀ᶠ t in atTop, ∀ i k, 0 ≤ (U i k).eval t) →
                    (∀ i, ∃ j, (U i j).val ≠ ⊥) → ∀ q : Fin d → WithBot ℝ,
                    (∀ (k : Fin d) (σ : (i : ι) → {j : Fin d // (U i j).val ≠ ⊥}),
                      q k ≤ Finset.univ.sup (fun i => (U i k).val +
                        (((-WithBot.unbotD 0 (U i (σ i).1).val : ℝ) : WithBot ℝ)) + q (σ i).1)) →
                    ∃ z : Fin d → Puiseux, (∀ k, (z k).val = q k) ∧
                      ∀ᶠ t in atTop, ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
                        ∀ k, (z k).eval t = ∑ i, w i * (U i k).eval t := by
                  intro ι hι d U hU hsupp q hq
                  obtain ⟨zero,hzero',-⟩ := hmono 0 0
                  have hz0 : ∀ t, zero.eval t = 0 := by simpa using hzero'
                  have hzv : zero.val = ⊥ := hvanish zero (Eventually.of_forall hz0)
                  have hrow : ∀ k : Fin d, ∃ V : Fin d → Puiseux,
                      (∀ j, (V j).val ≤ q j) ∧ (V k).val = q k ∧
                      (∀ᶠ t in atTop, ∀ j, 0 ≤ (V j).eval t) ∧
                      ∀ᶠ t in atTop, ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
                        ∀ j, (V j).eval t = ∑ i, w i * (U i j).eval t := by
                    intro k
                    by_cases hk : q k = ⊥
                    · refine ⟨fun _ => zero, fun j => by rw [hzv]; exact bot_le, hzv.trans hk.symm,
                        Eventually.of_forall fun t j => by rw [hz0], ?_⟩
                      exact Eventually.of_forall fun t => ⟨0, fun _ => le_rfl, fun j => by simp [hz0]⟩
                    obtain ⟨i,hi,hfit'⟩ := hfit ι d U hsupp q hq k hk
                    obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hk
                    obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hi
                    obtain ⟨s,hs,hsv⟩ := hmono (r-a) 1
                    choose V hV using fun j => hmul s (U i j)
                    have hval (j) : (V j).val = (((r-a : ℝ) : WithBot ℝ)) + (U i j).val := by
                      rw [hvalmul _ _ _ (hV j), hsv (by norm_num)]
                    have hsnonneg (t : ℝ) (ht0 : 0 < t) : 0 ≤ s.eval t := by rw [hs,one_mul]; exact Real.rpow_nonneg ht0.le _
                    refine ⟨V, ?_, ?_, ?_, ?_⟩
                    · intro j
                      rw [hval]
                      apply hshift r a _ _
                      rw [hr,ha]
                      exact hfit' j
                    · rw [hval,←ha,← WithBot.coe_add]
                      convert hr using 1 <;> congr 1 <;> ring
                    · filter_upwards [hU,eventually_all.mpr hV,eventually_gt_atTop 0] with t hu hv ht0 j
                      rw [hv j]
                      exact mul_nonneg (hsnonneg t ht0) (hu i j)
                    · filter_upwards [eventually_all.mpr hV,eventually_gt_atTop 0] with t hv ht0
                      refine ⟨fun j => if j = i then s.eval t else 0, fun j => ?_, fun j => ?_⟩
                      · dsimp only; split_ifs; exact hsnonneg t ht0; exact le_rfl
                      · rw [hv j]; simp [ite_mul]
                  choose V hVle hVeq hVpos hVcone using hrow
                  choose z hz using fun j => rsum (Fin d) (fun k => (V k j).eval) (fun k => reval _)
                  refine ⟨z, ?_, ?_⟩
                  · intro j
                    rw [hvalsum (Fin d) (fun k => V k j) (z j)
                      (eventually_all.mpr fun k => (hVpos k).mono fun t ht => ht j) (hz j)]
                    apply le_antisymm
                    · exact Finset.sup_le fun k _ => hVle k j
                    · rw [← hVeq j]
                      exact Finset.le_sup (f := fun k => (V k j).val) (Finset.mem_univ j)
                  · filter_upwards [eventually_all.mpr hVcone,eventually_all.mpr hz] with t ht hz
                    choose w hw he using ht
                    refine ⟨fun i => ∑ k, w k i, fun i => Finset.sum_nonneg fun k _ => hw k i, ?_⟩
                    intro j
                    rw [hz j]
                    simp_rw [he, Finset.sum_mul]
                    rw [Finset.sum_comm]
                have hsupadd : ∀ (ι : Type) (s : Finset ι) (f : ι → WithBot ℝ) (a : WithBot ℝ),
                    s.sup f + a = s.sup (fun i => f i + a) := by
                  intro ι s f a
                  induction s using Finset.induction_on with
                  | empty => simp
                  | @insert i s hi ih =>
                    rw [Finset.sup_insert,Finset.sup_insert]
                    change max (f i) (s.sup f) + a = max (f i + a) (s.sup fun i => f i + a)
                    rw [← max_add_add_right,ih]
                have hpolyK : ∀ (ι : Type) [Fintype ι] (d e : ℕ) (U : ι → Fin d → Puiseux)
                    (f : Fin d → Option (Fin e)) (v : Fin d → WithBot ℝ),
                    IsTropicalPolyhedron {q : Fin e → WithBot ℝ |
                      ∀ (k : Fin d) (σ : (i : ι) → {j : Fin d // (U i j).val ≠ ⊥}),
                      (match f k with | some j => q j | none => v k) ≤
                        Finset.univ.sup (fun i => (U i k).val +
                          (((-WithBot.unbotD 0 (U i (σ i).1).val : ℝ) : WithBot ℝ)) +
                          (match f (σ i).1 with | some j => q j | none => v (σ i).1))} := by
                  intro ι hι d e U f v
                  let S := (i : ι) → {j : Fin d // (U i j).val ≠ ⊥}
                  let R := Fin d × S
                  letI : Fintype S := inferInstance
                  letI : Fintype R := inferInstance
                  let E := Fintype.equivFin R
                  let D (r : R) (i : ι) := (U i r.1).val +
                    (((-WithBot.unbotD 0 (U i (r.2 i).1).val : ℝ) : WithBot ℝ))
                  let L (r : R) (j : Fin e) : WithBot ℝ := if f r.1 = some j then 0 else ⊥
                  let l (r : R) : WithBot ℝ := if f r.1 = none then v r.1 else ⊥
                  let H (r : R) (j : Fin e) : WithBot ℝ := Finset.univ.sup (fun i =>
                    if f (r.2 i).1 = some j then D r i else ⊥)
                  let h (r : R) : WithBot ℝ := Finset.univ.sup (fun i =>
                    if f (r.2 i).1 = none then D r i + v (r.2 i).1 else ⊥)
                  let Y (q : Fin e → WithBot ℝ) (k : Fin d) := match f k with | some j => q j | none => v k
                  have heL (r : R) (q : Fin e → WithBot ℝ) :
                      max (Finset.univ.sup (fun j => L r j + q j)) (l r) = Y q r.1 := by
                    cases hfr : f r.1 with
                    | none => simp [L,l,Y,hfr]
                    | some j =>
                      simp only [L,l,hfr,Option.some.injEq,reduceCtorEq,if_false,Y]
                      rw [max_eq_left bot_le]
                      apply le_antisymm
                      · apply Finset.sup_le
                        intro k hk
                        by_cases hkj : j = k
                        · subst k; simp
                        · simp [hkj]
                      · have hh := Finset.le_sup (s := Finset.univ) (f := fun k : Fin e => (if j = k then 0 else ⊥) + q k) (Finset.mem_univ j)
                        simpa using hh
                  have heH (r : R) (q : Fin e → WithBot ℝ) :
                      max (Finset.univ.sup (fun j => H r j + q j)) (h r) =
                        Finset.univ.sup (fun i => D r i + Y q (r.2 i).1) := by
                    apply le_antisymm
                    · apply max_le
                      · apply Finset.sup_le
                        intro j hj
                        dsimp only [H]
                        rw [hsupadd]
                        apply Finset.sup_le
                        intro i hi
                        by_cases hfj : f (r.2 i).1 = some j
                        · simp only [if_pos hfj]
                          have hh := Finset.le_sup (s := Finset.univ)
                            (f := fun i => D r i + Y q (r.2 i).1) (Finset.mem_univ i)
                          simpa only [Y,hfj] using hh
                        · simp [hfj]
                      · apply Finset.sup_le
                        intro i hi
                        by_cases hfn : f (r.2 i).1 = none
                        · simp only [if_pos hfn]
                          have hh := Finset.le_sup (s := Finset.univ)
                            (f := fun i => D r i + Y q (r.2 i).1) (Finset.mem_univ i)
                          simpa only [Y,hfn] using hh
                        · simp [hfn]
                    · apply Finset.sup_le
                      intro i hi
                      cases hfi : f (r.2 i).1 with
                      | none =>
                        apply le_trans ?_ (le_max_right _ _)
                        have hh := Finset.le_sup (s := Finset.univ)
                          (f := fun i => if f (r.2 i).1 = none then D r i + v (r.2 i).1 else ⊥)
                          (Finset.mem_univ i)
                        simpa only [Y,hfi,if_true] using hh
                      | some j =>
                        apply le_trans ?_ (le_max_left _ _)
                        apply le_trans ?_ (Finset.le_sup (s := Finset.univ)
                          (f := fun j => H r j + q j) (Finset.mem_univ j))
                        have hh := Finset.le_sup (s := Finset.univ)
                          (f := fun i => if f (r.2 i).1 = some j then D r i else ⊥)
                          (Finset.mem_univ i)
                        have hh' : D r i ≤ H r j := by simpa only [hfi,if_true] using hh
                        simpa only [Y,hfi] using add_le_add hh' (le_refl (q j))
                  refine ⟨Fintype.card R, (fun i => L (E.symm i)), (fun i => H (E.symm i)),
                    (fun i => l (E.symm i)), (fun i => h (E.symm i)), ?_⟩
                  ext q
                  constructor
                  · intro hq i
                    rw [heL,heH]
                    exact hq (E.symm i).1 (E.symm i).2
                  · intro hq k σ
                    have hh := hq (E (k,σ))
                    simpa only [E.symm_apply_apply,heL,heH,D,Y] using hh
                have hclip : ∀ (ι : Type) [Fintype ι] (d : ℕ) (u : ι → Fin d → ℝ) (a w : ι → ℝ),
                    (∀ i, 0 ≤ w i) → (∑ i, w i * a i) = 0 →
                    ∃ w0 : ι → ℝ, ∃ w1 : ι → ι → ℝ,
                      (∀ i, 0 ≤ w0 i) ∧ (∀ i j, 0 ≤ w1 i j) ∧
                      (∀ i, a i ≠ 0 → w0 i = 0) ∧
                      (∀ i j, ¬ (0 < a i ∧ a j < 0) → w1 i j = 0) ∧
                      ∀ k, (∑ i, w i * u i k) = (∑ i, w0 i * u i k) +
                        ∑ i, ∑ j, w1 i j * ((-a j) * u i k + a i * u j k) := by
                  intro ι hι d u a w hw ha
                  let P := Finset.univ.filter (fun i => 0 < a i)
                  let N := Finset.univ.filter (fun i => a i < 0)
                  let Z := Finset.univ.filter (fun i => a i = 0)
                  let D := ∑ i ∈ P, w i * a i
                  have hP i : i ∈ P ↔ 0 < a i := by simp [P]
                  have hN i : i ∈ N ↔ a i < 0 := by simp [N]
                  have hZ i : i ∈ Z ↔ a i = 0 := by simp [Z]
                  have hpart (f : ι → ℝ) :
                      ∑ i, f i = (∑ i ∈ Z, f i) + (∑ i ∈ P, f i) + ∑ i ∈ N, f i := by
                    simp only [Z, P, N, Finset.sum_filter]
                    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    apply Finset.sum_congr rfl
                    intro i hi
                    rcases lt_trichotomy (a i) 0 with h | h | h
                    · simp [h, h.ne, not_lt_of_ge h.le]
                    · simp [h]
                    · simp [h, h.ne', not_lt_of_ge h.le]
                  have hneg : (∑ i ∈ N, w i * (-a i)) = D := by
                    have hp := hpart (fun i => w i * a i)
                    have hz : (∑ i ∈ Z, w i * a i) = 0 := by
                      apply Finset.sum_eq_zero; intro i hi; rw [(hZ i).mp hi, mul_zero]
                    rw [hz, zero_add, ha] at hp
                    dsimp only [D]
                    simp only [mul_neg, Finset.sum_neg_distrib]
                    linarith
                  have hD : 0 ≤ D := Finset.sum_nonneg fun i hi => mul_nonneg (hw i) ((hP i).mp hi).le
                  by_cases hD0 : D = 0
                  · have hw0 (i) (hi : a i ≠ 0) : w i = 0 := by
                      rcases lt_or_gt_of_ne hi with hn | hp
                      · have ht : w i * (-a i) ≤ D := by
                          rw [← hneg]
                          exact Finset.single_le_sum (fun j hj => mul_nonneg (hw j) (neg_nonneg.mpr ((hN j).mp hj).le)) ((hN i).mpr hn)
                        rw [hD0] at ht
                        nlinarith [hw i]
                      · have ht : w i * a i ≤ D :=
                          Finset.single_le_sum (fun j hj => mul_nonneg (hw j) ((hP j).mp hj).le) ((hP i).mpr hp)
                        rw [hD0] at ht
                        nlinarith [hw i]
                    refine ⟨w, 0, hw, by simp, hw0, by simp, ?_⟩
                    intro k; simp
                  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
                    let w0 := fun i => if a i = 0 then w i else 0
                    let w1 := fun i j => if 0 < a i ∧ a j < 0 then w i * w j / D else 0
                    refine ⟨w0, w1, ?_, ?_, ?_, ?_, ?_⟩
                    · intro i; dsimp [w0]; split_ifs; exact hw i; exact le_rfl
                    · intro i j; dsimp [w1]; split_ifs; exact div_nonneg (mul_nonneg (hw i) (hw j)) hD; exact le_rfl
                    · intro i hi; simp [w0, hi]
                    · intro i j hij; simp [w1, hij]
                    · intro k
                      have hz : (∑ i, w0 i * u i k) = ∑ i ∈ Z, w i * u i k := by
                        simp [w0, Z, Finset.sum_filter, ite_mul]
                      have hpairs : (∑ i, ∑ j, w1 i j * ((-a j) * u i k + a i * u j k)) =
                          ∑ i ∈ P, ∑ j ∈ N, (w i * w j / D) * ((-a j) * u i k + a i * u j k) := by
                        simp only [P, N, Finset.sum_filter, w1, ite_mul]
                        apply Finset.sum_congr rfl
                        intro i hi
                        by_cases hi0 : 0 < a i <;> simp [hi0]
                      have hfirst : (∑ i ∈ P, ∑ j ∈ N, (w i * w j / D) * ((-a j) * u i k)) =
                          ∑ i ∈ P, w i * u i k := by
                        apply Finset.sum_congr rfl
                        intro i hi
                        calc (∑ j ∈ N, w i * w j / D * ((-a j) * u i k)) =
                              ∑ j ∈ N, (w i * u i k / D) * (w j * (-a j)) := by
                                apply Finset.sum_congr rfl; intro j hj; ring
                          _ = (w i * u i k / D) * D := by rw [← Finset.mul_sum, hneg]
                          _ = w i * u i k := div_mul_cancel₀ _ hD0
                      have hsecond : (∑ i ∈ P, ∑ j ∈ N, (w i * w j / D) * (a i * u j k)) =
                          ∑ j ∈ N, w j * u j k := by
                        rw [Finset.sum_comm]
                        apply Finset.sum_congr rfl
                        intro j hj
                        calc (∑ i ∈ P, w i * w j / D * (a i * u j k)) =
                              ∑ i ∈ P, (w j * u j k / D) * (w i * a i) := by
                                apply Finset.sum_congr rfl; intro i hi; ring
                          _ = (w j * u j k / D) * D := by rw [← Finset.mul_sum]
                          _ = w j * u j k := div_mul_cancel₀ _ hD0
                      rw [hz, hpairs]
                      simp_rw [mul_add, Finset.sum_add_distrib]
                      rw [hfirst, hsecond]
                      simpa only [add_assoc] using hpart (fun i => w i * u i k)
                set_option maxHeartbeats 2000000 in
                have hgen : ∀ (p d : ℕ) (B : Fin p → Fin d → ℝ → ℝ),
                    (∀ i j, Rep (B i j)) →
                    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Fin d → ℝ → ℝ),
                      (∀ i j, Rep (U i j)) ∧ ∀ᶠ t in atTop,
                        (∀ i j, 0 ≤ U i j t) ∧
                        ∀ x : Fin d → ℝ,
                          ((∀ j, 0 ≤ x j) ∧ ∀ i, (∑ j, B i j t * x j) = 0) ↔
                          ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ k, x k = ∑ i, w i * U i k t := by
                  intro p
                  induction p with
                  | zero =>
                    intro d B hB
                    let U : Fin d → Fin d → ℝ → ℝ := fun i j _ => if j = i then 1 else 0
                    refine ⟨Fin d, inferInstance, U, fun i j => rconst _, Eventually.of_forall ?_⟩
                    intro t
                    refine ⟨fun i j => by dsimp [U]; split_ifs <;> norm_num, fun x => ?_⟩
                    constructor
                    · intro hx
                      refine ⟨x, hx.1, fun k => ?_⟩
                      simp [U]
                    · rintro ⟨w, hw, he⟩
                      refine ⟨fun j => ?_, fun i => Fin.elim0 i⟩
                      rw [he]
                      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (by dsimp [U]; split_ifs <;> norm_num))
                  | succ p ih =>
                    intro d B hB
                    obtain ⟨ι, hι, U, hU, hUt⟩ := ih d (fun i => B i.succ) (fun i j => hB i.succ j)
                    letI := hι
                    let a : ι → ℝ → ℝ := fun i t => ∑ j, B 0 j t * U i j t
                    have ha : ∀ i, Rep (a i) := fun i => rsum _ _ (fun j => rmul _ _ (hB 0 j) (hU i j))
                    let P : ι → Prop := fun i => ∀ᶠ t in atTop, 0 < a i t
                    let N : ι → Prop := fun i => ∀ᶠ t in atTop, a i t < 0
                    let Z : ι → Prop := fun i => ¬P i ∧ ¬N i
                    have hsign : ∀ᶠ t in atTop, ∀ i,
                        (P i ↔ 0 < a i t) ∧ (N i ↔ a i t < 0) ∧ (Z i ↔ a i t = 0) := by
                      apply eventually_all.mpr
                      intro i
                      rcases rsign (a i) (ha i) with hp | hn | hz
                      · have hpi : P i := hp
                        have hni : ¬ N i := by
                          intro hn
                          obtain ⟨t, ht1, ht2⟩ := (hp.and hn).exists
                          linarith
                        filter_upwards [hp] with t ht
                        simp [hpi, hni, Z, ht, ht.ne', not_lt_of_ge ht.le]
                      · have hpi : ¬ P i := by
                          intro hp
                          obtain ⟨t, ht1, ht2⟩ := (hp.and hn).exists
                          linarith
                        have hni : N i := hn
                        filter_upwards [hn] with t ht
                        simp [hpi, hni, Z, ht, ht.ne, not_lt_of_ge ht.le]
                      · have hpi : ¬ P i := by
                          intro hp
                          obtain ⟨t, ht1, ht2⟩ := (hp.and hz).exists
                          linarith
                        have hni : ¬ N i := by
                          intro hn
                          obtain ⟨t, ht1, ht2⟩ := (hn.and hz).exists
                          linarith
                        filter_upwards [hz] with t ht
                        simp [hpi, hni, Z, ht]
                    let V : (ι ⊕ (ι × ι)) → Fin d → ℝ → ℝ := Sum.elim
                      (fun i k t => if Z i then U i k t else 0)
                      (fun ij k t => if P ij.1 ∧ N ij.2 then
                        (-a ij.2 t) * U ij.1 k t + a ij.1 t * U ij.2 k t else 0)
                    have hV : ∀ i k, Rep (V i k) := by
                      intro i k
                      rcases i with i | ⟨i,j⟩
                      · dsimp only [V, Sum.elim_inl]
                        by_cases hi : Z i
                        · simpa only [if_pos hi] using hU i k
                        · simpa only [if_neg hi] using rconst 0
                      · dsimp only [V, Sum.elim_inr]
                        by_cases hij : P i ∧ N j
                        · simpa only [if_pos hij] using radd _ _
                            (rmul _ _ (rneg _ (ha j)) (hU i k)) (rmul _ _ (ha i) (hU j k))
                        · simpa only [if_neg hij] using rconst 0
                    refine ⟨ι ⊕ (ι × ι), inferInstance, V, hV, ?_⟩
                    filter_upwards [hUt, hsign] with t ht hs
                    have ha0 (i) : a i t = ∑ k, B 0 k t * U i k t := rfl
                    have hz0 (i) (hi : Z i) : a i t = 0 := (hs i).2.2.mp hi
                    have hp0 (i) (hi : P i) : 0 < a i t := (hs i).1.mp hi
                    have hn0 (i) (hi : N i) : a i t < 0 := (hs i).2.1.mp hi
                    have hvnonneg : ∀ i k, 0 ≤ V i k t := by
                      intro i k
                      rcases i with i | ⟨i,j⟩
                      · dsimp [V]; split_ifs <;> first | exact ht.1 _ _ | norm_num
                      · dsimp [V]; split_ifs with hij
                        · exact add_nonneg (mul_nonneg (neg_nonneg.mpr (hn0 _ hij.2).le) (ht.1 _ _))
                            (mul_nonneg (hp0 _ hij.1).le (ht.1 _ _))
                        · exact le_rfl
                    have hvker : ∀ i r, (∑ k, B r k t * V i k t) = 0 := by
                      intro i r
                      have hUk (i : ι) (r : Fin p) : (∑ k, B r.succ k t * U i k t) = 0 := by
                        apply ((ht.2 (fun k => U i k t)).mpr ?_).2 r
                        refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
                        · intro j; dsimp only; split_ifs <;> norm_num
                        · intro k; simp
                      rcases i with i | ⟨i,j⟩
                      · dsimp only [V, Sum.elim_inl]
                        by_cases hi : Z i
                        · simp only [if_pos hi]
                          refine Fin.cases ?_ (fun r => hUk i r) r
                          exact hz0 i hi
                        · simp [hi]
                      · dsimp only [V, Sum.elim_inr]
                        by_cases hij : P i ∧ N j
                        · simp only [if_pos hij]
                          have heq : (∑ k, B r k t * ((-a j t) * U i k t + a i t * U j k t)) =
                              (-a j t) * (∑ k, B r k t * U i k t) + a i t * (∑ k, B r k t * U j k t) := by
                            simp_rw [mul_add, Finset.sum_add_distrib]
                            congr 1 <;> (rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk; ring)
                          rw [heq]
                          refine Fin.cases ?_ (fun r => by rw [hUk i r, hUk j r]; ring) r
                          change (-a j t) * a i t + a i t * a j t = 0
                          ring
                        · simp [hij]
                    refine ⟨hvnonneg, fun x => ⟨?_, ?_⟩⟩
                    · rintro ⟨hx, he⟩
                      obtain ⟨w, hw, hwx⟩ := (ht.2 x).mp ⟨hx, fun r => he r.succ⟩
                      have hwa : (∑ i, w i * a i t) = 0 := by
                        dsimp only [a]
                        simp_rw [Finset.mul_sum]
                        rw [Finset.sum_comm]
                        calc (∑ k, ∑ i, w i * (B 0 k t * U i k t)) =
                            ∑ k, B 0 k t * (∑ i, w i * U i k t) := by
                              apply Finset.sum_congr rfl; intro k hk
                              rw [Finset.mul_sum]
                              apply Finset.sum_congr rfl; intro i hi; ring
                          _ = 0 := by simp_rw [← hwx]; exact he 0
                      obtain ⟨w0,w1,hw0,hw1,hw0z,hw1z,hrep⟩ := hclip ι d (fun i k => U i k t) (fun i => a i t) w hw hwa
                      refine ⟨Sum.elim w0 (fun ij => w1 ij.1 ij.2), ?_, ?_⟩
                      · intro i; rcases i with i | ⟨i,j⟩; exact hw0 i; exact hw1 i j
                      · intro k
                        rw [Fintype.sum_sum_type, Fintype.sum_prod_type, hwx, hrep]
                        congr 1
                        · apply Finset.sum_congr rfl
                          intro i hi
                          dsimp only [Sum.elim_inl, V]
                          by_cases hz : Z i
                          · simp [hz]
                          · have hh : a i t ≠ 0 := fun h => hz ((hs i).2.2.mpr h)
                            simp [hz, hw0z i hh]
                        · apply Finset.sum_congr rfl
                          intro i hi
                          apply Finset.sum_congr rfl
                          intro j hj
                          dsimp only [Sum.elim_inr, V]
                          by_cases hij : P i ∧ N j
                          · simp [hij]
                          · have hh : ¬(0 < a i t ∧ a j t < 0) := by
                              simpa only [← (hs i).1, ← (hs j).2.1] using hij
                            simp [hij, hw1z i j hh]
                    · rintro ⟨w, hw, he⟩
                      refine ⟨fun k => ?_, fun r => ?_⟩
                      · rw [he]
                        exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hvnonneg i k))
                      · simp_rw [he, Finset.mul_sum]
                        rw [Finset.sum_comm]
                        have hh i : (∑ k, B r k t * (w i * V i k t)) = w i * (∑ k, B r k t * V i k t) := by
                          rw [Finset.mul_sum]
                          apply Finset.sum_congr rfl; intro k hk; ring
                        simp_rw [hh, hvker, mul_zero]
                        simp
                let D := (n+m)+(n+m)
                let ix (j : Fin n) : Fin D := Fin.castAdd (n+m) (Fin.castAdd m j)
                let iw (i : Fin m) : Fin D := Fin.castAdd (n+m) (Fin.natAdd n i)
                let is (j : Fin n) : Fin D := Fin.natAdd (n+m) (Fin.castAdd m j)
                let iy (i : Fin m) : Fin D := Fin.natAdd (n+m) (Fin.natAdd n i)
                let io (k : Fin D) : Fin (D+3) := Fin.castAdd 3 k
                let ih : Fin (D+3) := Fin.natAdd D (0 : Fin 3)
                let ir : Fin (D+3) := Fin.natAdd D (1 : Fin 3)
                let it : Fin (D+3) := Fin.natAdd D (2 : Fin 3)
                let jh : Fin (D+2) := Fin.natAdd D (0 : Fin 2)
                let jr : Fin (D+2) := Fin.natAdd D (1 : Fin 2)
                let Z : Fin D → Puiseux := Fin.append (Fin.append zstar.2.2.1 zstar.2.2.2)
                  (Fin.append zstar.1 zstar.2.1)
                let O (k : Fin D) : (Fin (D+3) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (io k)
                let H : (Fin (D+3) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj ih
                let R : (Fin (D+3) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj ir
                let T : (Fin (D+3) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj it
                let L : Fin (m+(n+1)) → ℝ → (Fin (D+3) → ℝ) →ₗ[ℝ] ℝ := Fin.append
                  (fun i t => (∑ j, (A i j).eval t • O (ix j)) + O (iw i) - (b i).eval t • H)
                  (Fin.append (fun j t => O (is j) - (∑ i, (A i j).eval t • O (iy i)) - (c j).eval t • H)
                    (fun _ t => (∑ k, (Z k).eval t • O k) + T - μ.eval t • R))
                let B : Fin (m+(n+1)) → Fin (D+3) → ℝ → ℝ := fun i k t => L i t (Pi.single k 1)
                have hB : ∀ i k, Rep (B i k) := by
                  intro i k
                  let x : Fin (D+3) → ℝ := Pi.single k 1
                  refine Fin.addCases (fun i => ?_) (fun r => Fin.addCases (fun j => ?_) (fun j => ?_) r) i
                  · have hh := radd _ _ (radd _ _
                      (rsum (Fin n) (fun j t => (A i j).eval t * O (ix j) x)
                        (fun j => rmul _ _ (reval _) (rconst _))) (rconst (O (iw i) x)))
                      (rneg _ (rmul _ _ (reval (b i)) (rconst (H x))))
                    simpa only [B,L,Fin.append_left,LinearMap.sub_apply,LinearMap.add_apply,
                      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,sub_eq_add_neg,LinearMap.neg_apply,x] using hh
                  · have hh := radd _ _ (radd _ _ (rconst (O (is j) x))
                      (rneg _ (rsum (Fin m) (fun i t => (A i j).eval t * O (iy i) x)
                        (fun i => rmul _ _ (reval _) (rconst _)))))
                      (rneg _ (rmul _ _ (reval (c j)) (rconst (H x))))
                    simpa only [B,L,Fin.append_right,Fin.append_left,LinearMap.sub_apply,LinearMap.add_apply,
                      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,sub_eq_add_neg,LinearMap.neg_apply,x] using hh
                  · have hh := radd _ _ (radd _ _
                      (rsum (Fin D) (fun k t => (Z k).eval t * O k x)
                        (fun k => rmul _ _ (reval _) (rconst _))) (rconst (T x)))
                      (rneg _ (rmul _ _ (reval μ) (rconst (R x))))
                    simpa only [B,L,Fin.append_right,LinearMap.sub_apply,LinearMap.add_apply,
                      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,sub_eq_add_neg,LinearMap.neg_apply,x] using hh
                have hBL (i) (t : ℝ) (x : Fin (D+3) → ℝ) : (∑ k, B i k t * x k) = L i t x := by
                  calc (∑ k, B i k t * x k) = L i t (∑ k, x k • Pi.single k (1 : ℝ)) := by
                        rw [map_sum]
                        apply Finset.sum_congr rfl
                        intro k hk
                        rw [map_smul]
                        simp only [B,smul_eq_mul]
                        ring
                    _ = L i t x := by
                      congr 1
                      ext k
                      simp [Finset.sum_apply,Pi.single_apply]
                obtain ⟨ι,hι,U,hU,hUt⟩ := hgen (m+(n+1)) (D+3) B hB
                letI := hι
                choose V hV using hU
                have hVt : ∀ᶠ t in atTop, ∀ i k, (V i k).eval t = U i k t :=
                  eventually_all.mpr (fun i => eventually_all.mpr (hV i))
                have hgenV : ∀ᶠ t in atTop,
                    (∀ i k, 0 ≤ (V i k).eval t) ∧
                    ∀ x : Fin (D+3) → ℝ, ((∀ k, 0 ≤ x k) ∧ ∀ r, L r t x = 0) ↔
                      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ k, x k = ∑ i, w i * (V i k).eval t := by
                  filter_upwards [hUt,hVt] with t ht hv
                  simpa only [←hv,hBL] using ht
                let W : ι → Fin (D+2) → Puiseux := fun i k => V i (Fin.castAdd 1 k)
                let active : ι → Prop := fun i => ∃ k, (W i k).val ≠ ⊥
                let I := {i : ι // active i}
                letI : Fintype I := inferInstance
                let W' : I → Fin (D+2) → Puiseux := fun i => W i.1
                have hWpos : ∀ᶠ t in atTop, ∀ i k, 0 ≤ (W' i k).eval t :=
                  hgenV.mono (fun t ht i k => ht.1 _ _)
                have hWsupp : ∀ i : I, ∃ k, (W' i k).val ≠ ⊥ := fun i => i.2
                have hinactive : ∀ (i : ι), ¬active i → ∀ k t, (W i k).eval t = 0 := by
                  intro i hi k t
                  apply hzero
                  by_contra hh
                  exact hi ⟨k,hh⟩
                have hrestrict (w : ι → ℝ) (k : Fin (D+2)) (t : ℝ) :
                    (∑ i : I, w i.1 * (W' i k).eval t) = ∑ i, w i * (W i k).eval t := by
                  change (∑ i : {i : ι // active i}, w i.1 * (W i.1 k).eval t) = _
                  rw [← Finset.sum_subtype (Finset.univ.filter active) (by intro i; simp) (fun i => w i * (W i k).eval t)]
                  rw [Finset.sum_filter]
                  apply Finset.sum_congr rfl
                  intro i hi
                  change (if active i then w i * (W i k).eval t else 0) = w i * (W i k).eval t
                  by_cases ha : active i
                  · rw [if_pos ha]
                  · rw [if_neg ha,hinactive i ha k t,mul_zero]
                have hproject : ∀ᶠ t in atTop, ∀ x : Fin (D+2) → ℝ,
                    (∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ k, x k = ∑ i, w i * (W' i k).eval t) →
                    ∃ y : Fin (D+3) → ℝ, (∀ k, 0 ≤ y k) ∧ (∀ r, L r t y = 0) ∧
                      ∀ k, y (Fin.castAdd 1 k) = x k := by
                  filter_upwards [hgenV] with t ht x ⟨w,hw,hx⟩
                  let w' : ι → ℝ := fun i => if hi : active i then w ⟨i,hi⟩ else 0
                  let y : Fin (D+3) → ℝ := fun k => ∑ i, w' i * (V i k).eval t
                  have hwp : ∀ i, 0 ≤ w' i := by intro i; dsimp [w']; split_ifs <;> first | exact hw _ | exact le_rfl
                  have hy := (ht.2 y).mpr ⟨w',hwp,fun k => rfl⟩
                  refine ⟨y,hy.1,hy.2,?_⟩
                  intro k
                  rw [hx k]
                  change (∑ i, w' i * (W i k).eval t) = _
                  rw [←hrestrict w' k t]
                  apply Finset.sum_congr rfl
                  intro i hi
                  simp only [w',dif_pos i.2]
                  rfl
                have hLp (i : Fin m) (t : ℝ) (y : Fin (D+3) → ℝ) :
                    L (Fin.castAdd (n+1) i) t y =
                      (∑ j, (A i j).eval t * y (io (ix j))) + y (io (iw i)) - (b i).eval t * y ih := by
                  simp only [L,Fin.append_left,LinearMap.sub_apply,LinearMap.add_apply,
                    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,O,H,LinearMap.proj_apply]
                have hLd (j : Fin n) (t : ℝ) (y : Fin (D+3) → ℝ) :
                    L (Fin.natAdd m (Fin.castAdd 1 j)) t y =
                      y (io (is j)) - (∑ i, (A i j).eval t * y (io (iy i))) - (c j).eval t * y ih := by
                  simp only [L,Fin.append_left,Fin.append_right,LinearMap.sub_apply,LinearMap.add_apply,
                    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,O,H,LinearMap.proj_apply]
                have hLg (t : ℝ) (y : Fin (D+3) → ℝ) :
                    L (Fin.natAdd m (Fin.natAdd n (0 : Fin 1))) t y =
                      (∑ k, (Z k).eval t * y (io k)) + y it - μ.eval t * y ir := by
                  simp only [L,Fin.append_right,LinearMap.sub_apply,LinearMap.add_apply,
                    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,O,R,T,LinearMap.proj_apply]
                let flat (z : PuiseuxSlackPoint n m) : Fin D → Puiseux :=
                  Fin.append (Fin.append z.1 z.2.1) (Fin.append z.2.2.1 z.2.2.2)
                have hflatval (u : PuiseuxSlackPoint n m) (k : Fin D) : (flat u k).val = valPoint u k := by
                  refine Fin.addCases (fun k => Fin.addCases (fun j => ?_) (fun i => ?_) k)
                    (fun k => Fin.addCases (fun j => ?_) (fun i => ?_) k) k <;>
                    simp only [flat,valPoint,Fin.append_left,Fin.append_right]
                let F (z : PuiseuxSlackPoint n m) (t : ℝ) := ∑ k, (Z k).eval t * (flat z k).eval t
                let mix1 (z : PuiseuxSlackPoint n m) : PuiseuxSlackPoint n m :=
                  (z.1,z.2.1,zstar.2.2.1,zstar.2.2.2)
                let mix2 (z : PuiseuxSlackPoint n m) : PuiseuxSlackPoint n m :=
                  (zstar.1,zstar.2.1,z.2.2.1,z.2.2.2)
                have hF (z) (t : ℝ) : F z t = G (mix1 z) t + G (mix2 z) t := by
                  unfold F
                  simp only [D,Fin.sum_univ_add,Z,flat,Fin.append_left,Fin.append_right]
                  dsimp only [G,mix1,mix2]
                  congr 1
                  congr 1 <;> (apply Finset.sum_congr rfl; intro i hi; ring)
                have hFup : ∀ z ∈ kFeasible A b c, ∀ᶠ t in atTop, F z t ≤ 2 * G z t := by
                  intro z hz
                  have h1 : mix1 z ∈ kFeasible A b c := ⟨hz.1,hopt.1.2⟩
                  have h2 : mix2 z ∈ kFeasible A b c := ⟨hopt.1.1,hz.2⟩
                  filter_upwards [hGlin z hz,hGlin (mix1 z) h1,hGlin (mix2 z) h2,
                    hopt.2.1 (z.1,z.2.1) hz.1,hopt.2.2 (z.2.2.1,z.2.2.2) hz.2] with t he he1 he2 ho1 ho2
                  rw [hF,he1,he2,he]
                  dsimp only [mix1,mix2]
                  linarith
                have hFlow : ∀ z ∈ kFeasible A b c, ∀ᶠ t in atTop, G z t ≤ F z t := by
                  intro z hz
                  have h1 : mix1 z ∈ kFeasible A b c := ⟨hz.1,hopt.1.2⟩
                  have h2 : mix2 z ∈ kFeasible A b c := ⟨hopt.1.1,hz.2⟩
                  filter_upwards [hGlin z hz,hGlin (mix1 z) h1,hGlin (mix2 z) h2,
                    hGlin zstar hopt.1,hGpos zstar hopt.1] with t he he1 he2 he0 hp0
                  have hn : 0 ≤ G zstar t := add_nonneg
                    (Finset.sum_nonneg fun j _ => hp0.1 j) (Finset.sum_nonneg fun i _ => hp0.2 i)
                  have heq : G z t + G zstar t = F z t := by
                    rw [hF,he,he0,he1,he2]
                    dsimp only [mix1,mix2]
                    ring
                  linarith
                let qembed (q : Fin D → WithBot ℝ) : Fin (D+2) → WithBot ℝ :=
                  Fin.append q (fun _ => (0 : WithBot ℝ))
                let K : Set (Fin D → WithBot ℝ) := {q | ∀ (k : Fin (D+2))
                  (σ : (i : I) → {j : Fin (D+2) // (W' i j).val ≠ ⊥}),
                  qembed q k ≤ Finset.univ.sup (fun i => (W' i k).val +
                    (((-WithBot.unbotD 0 (W' i (σ i).1).val : ℝ) : WithBot ℝ)) + qembed q (σ i).1)}
                have hKpoly : IsTropicalPolyhedron K := by
                  let f : Fin (D+2) → Option (Fin D) := Fin.append (fun j => some j) (fun _ => none)
                  have he (q : Fin D → WithBot ℝ) (k : Fin (D+2)) :
                      (match f k with | some j => q j | none => (0 : WithBot ℝ)) = qembed q k := by
                    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
                      simp only [f,qembed,Fin.append_left,Fin.append_right]
                  simpa only [K,he] using hpolyK I (D+2) D W' f (fun _ => 0)
                have hforward : tropicalSublevel A b c μ.val ⊆ K := by
                  rintro q ⟨⟨z,hz,rfl⟩,hgap⟩
                  obtain ⟨lam,hlam⟩ := WithBot.ne_bot_iff_exists.mp hμval
                  rw [←hlam] at hgap
                  obtain ⟨C,hC⟩ := hGest z lam hgap
                  obtain ⟨c0,hc0,hclow⟩ := hlow μ lam hlam.symm
                  let C' := max C 0
                  let r0 := max 1 (2*C'/c0)
                  have hr0 : 0 < r0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
                  obtain ⟨one,hone,hvone⟩ := hmono 0 1
                  obtain ⟨r,hr,hvr⟩ := hmono 0 r0
                  obtain ⟨f,hf⟩ := rsum (Fin D) (fun k t => (Z k).eval t * (flat z k).eval t)
                    (fun k => rmul _ _ (reval _) (reval _))
                  obtain ⟨s,hs⟩ := radd _ _ (rmul _ _ (reval μ) (reval r)) (rneg _ (reval f))
                  have hslack : ∀ᶠ t in atTop, 0 ≤ s.eval t := by
                    filter_upwards [hC,hFup z hz,hclow,hμ,hf,hs,eventually_gt_atTop 0] with t hc hfu hcl hmu hfe hse ht0
                    rw [abs_of_pos hmu] at hcl
                    have htpos := (Real.rpow_pos_of_pos ht0 lam).le
                    have hcg : G z t ≤ C' * t ^ lam := hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) htpos)
                    have hrc : 2*C' ≤ r0*c0 := by
                      apply (div_le_iff₀ hc0).mp
                      exact le_max_right _ _
                    have hmuR := mul_le_mul_of_nonneg_left hcl hr0.le
                    have hconst := mul_le_mul_of_nonneg_right hrc htpos
                    have hF : F z t ≤ μ.eval t * r0 := by nlinarith
                    change f.eval t = F z t at hfe
                    rw [hse,hr,Real.rpow_zero,mul_one,hfe]
                    linarith
                  let zz : Fin (D+3) → Puiseux := Fin.append (flat z) ![one,r,s]
                  have hzz : ∀ᶠ t in atTop, (∀ k, 0 ≤ (zz k).eval t) ∧
                      ∀ row, L row t (fun k => (zz k).eval t) = 0 := by
                    filter_upwards [hz.1,hz.2,hslack,hf,hs] with t hp hd hsl hfe hse
                    have hOne : one.eval t = 1 := by simpa using hone t
                    have hR : r.eval t = r0 := by simpa using hr t
                    have hevalO k : (zz (io k)).eval t = (flat z k).eval t := by simp [zz,io]
                    have hevalH : (zz ih).eval t = 1 := by simp [zz,ih,hOne]
                    have hevalR : (zz ir).eval t = r0 := by simp [zz,ir,hR]
                    have hevalT : (zz it).eval t = s.eval t := by simp [zz,it]
                    refine ⟨?_, ?_⟩
                    · refine Fin.addCases (fun k => ?_) (fun k => ?_)
                      · simp only [zz,Fin.append_left]
                        refine Fin.addCases (fun k => Fin.addCases (fun j => ?_) (fun i => ?_) k)
                          (fun k => Fin.addCases (fun j => ?_) (fun i => ?_) k) k
                        · simpa only [flat,Fin.append_left] using hp.2.1 _
                        · simpa only [flat,Fin.append_left,Fin.append_right] using hp.2.2 _
                        · simpa only [flat,Fin.append_left,Fin.append_right] using hd.2.1 _
                        · simpa only [flat,Fin.append_right] using hd.2.2 _
                      · fin_cases k <;> simp [zz,hOne,hR,hr0.le,hsl]
                    · intro row
                      refine Fin.addCases (fun i => ?_) (fun row => Fin.addCases (fun j => ?_) (fun j => ?_) row) row
                      · rw [hLp,hevalH]
                        simp only [hevalO,flat,ix,iw,Fin.append_left,Fin.append_right,mul_one]
                        have he := congrFun hp.1 i
                        simpa only [Pi.add_apply,mulVec,evalMatrix,evalFun, dotProduct,sub_eq_zero] using he
                      · rw [hLd,hevalH]
                        simp only [hevalO,flat,is,iy,Fin.append_left,Fin.append_right,mul_one]
                        have he := congrFun hd.1 j
                        simpa only [Pi.sub_apply,mulVec,evalMatrix,evalFun, dotProduct,transpose_apply,sub_eq_zero] using he
                      · have hj : j = 0 := Subsingleton.elim _ _
                        subst j
                        rw [hLg,hevalT,hevalR]
                        simp only [hevalO]
                        change f.eval t = F z t at hfe
                        rw [hse,hR,hfe]
                        dsimp only [F]
                        ring
                  have hobs : ∀ᶠ t in atTop, ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
                      ∀ k : Fin (D+2), (zz (Fin.castAdd 1 k)).eval t = ∑ i, w i * (W' i k).eval t := by
                    filter_upwards [hzz,hgenV] with t ht hgen
                    obtain ⟨w,hw,he⟩ := (hgen.2 _).mp ht
                    refine ⟨fun i => w i.1,fun i => hw _,fun k => ?_⟩
                    rw [hrestrict]
                    exact he _
                  have hvals (k : Fin (D+2)) : (zz (Fin.castAdd 1 k)).val = qembed (valPoint z) k := by
                    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
                    · simp only [qembed,Fin.append_left]
                      change (zz (Fin.castAdd 3 k)).val = valPoint z k
                      simp only [zz,Fin.append_left]
                      exact hflatval z k
                    · simp only [qembed,Fin.append_right]
                      change (zz (Fin.natAdd D (Fin.castAdd 1 k))).val = 0
                      simp only [zz,Fin.append_right]
                      fin_cases k <;> simp [hvone (by norm_num),hvr hr0.ne']
                  intro k σ
                  have hh := hconeNec I (D+2) W' (fun k => zz (Fin.castAdd 1 k)) hWpos hobs k σ
                  simpa only [hvals] using hh
                have hreverse : K ⊆ tropicalSublevel A b c μ.val := by
                  intro q hq
                  obtain ⟨z,hzval,hzcone⟩ := hconeSuf I (D+2) W' hWpos hWsupp (qembed q) hq
                  have hzreal : ∀ᶠ t in atTop, ∃ y : Fin (D+3) → ℝ,
                      (∀ k, 0 ≤ y k) ∧ (∀ row, L row t y = 0) ∧
                      ∀ k, y (Fin.castAdd 1 k) = (z k).eval t := by
                    filter_upwards [hproject,hzcone] with t ht hz
                    exact ht _ hz
                  have hzpos : ∀ᶠ t in atTop, ∀ k, 0 ≤ (z k).eval t := by
                    filter_upwards [hzreal] with t ⟨y,hy,he,hp⟩ k
                    rw [←hp]
                    exact hy _
                  have hhval : (z jh).val = (0 : WithBot ℝ) := by simpa [qembed,jh] using hzval jh
                  have hrval : (z jr).val = (0 : WithBot ℝ) := by simpa [qembed,jr] using hzval jr
                  have hhpos : ∀ᶠ t in atTop, 0 < (z jh).eval t :=
                    hpositive _ (hzpos.mono fun t ht => ht jh) (hhval ▸ WithBot.coe_ne_bot)
                  obtain ⟨hi,hhi⟩ := rinv (z jh).eval (reval _)
                  have hhiv : hi.val = (0 : WithBot ℝ) := by
                    simpa using hvalinv (z jh) hi hhi (hhval ▸ WithBot.coe_ne_bot) 0 (by simpa using hhval)
                  choose zz hzz using fun k : Fin D => hmul (z (Fin.castAdd 2 k)) hi
                  let zn : PuiseuxSlackPoint n m :=
                    ((fun j => zz (ix j)),(fun i => zz (iw i)),(fun j => zz (is j)),(fun i => zz (iy i)))
                  have hflatN : flat zn = zz := by
                    funext k
                    refine Fin.addCases (fun k => Fin.addCases (fun j => ?_) (fun i => ?_) k)
                      (fun k => Fin.addCases (fun j => ?_) (fun i => ?_) k) k <;>
                      simp only [flat,zn,ix,iw,is,iy,Fin.append_left,Fin.append_right]
                  have hnE : ∀ᶠ t in atTop, ∀ k, (zz k).eval t =
                      (z (Fin.castAdd 2 k)).eval t / (z jh).eval t := by
                    filter_upwards [eventually_all.mpr hzz,hhi] with t ht he k
                    rw [ht k,he,div_eq_mul_inv]
                  have hnval (k : Fin D) : (zz k).val = q k := by
                    rw [hvalmul _ _ _ (hzz k),hzval,hhiv]
                    simp only [qembed,Fin.append_left,add_zero]
                  have hznval : valPoint zn = q := by
                    funext k
                    rw [←hflatval zn k,hflatN]
                    exact hnval k
                  have hznfeas : zn ∈ kFeasible A b c := by
                    have hevent : ∀ᶠ t in atTop,
                        evalMatrix A t *ᵥ evalFun zn.1 t + evalFun zn.2.1 t = evalFun b t ∧
                        evalFun zn.2.2.1 t - (evalMatrix A t)ᵀ *ᵥ evalFun zn.2.2.2 t = evalFun c t ∧
                        (∀ j, 0 ≤ (zn.1 j).eval t) ∧ (∀ i, 0 ≤ (zn.2.1 i).eval t) ∧
                        (∀ j, 0 ≤ (zn.2.2.1 j).eval t) ∧ (∀ i, 0 ≤ (zn.2.2.2 i).eval t) := by
                      filter_upwards [hzreal,hzpos,hnE,hhpos] with t ⟨y,hynonneg,hyker,hyproj⟩ hzp hne hhp
                      have hyO (k : Fin D) : y (io k) = (z (Fin.castAdd 2 k)).eval t := hyproj (Fin.castAdd 2 k)
                      have hyH : y ih = (z jh).eval t := hyproj jh
                      have heP (i : Fin m) :
                          (∑ j, (A i j).eval t * (z (Fin.castAdd 2 (ix j))).eval t) +
                            (z (Fin.castAdd 2 (iw i))).eval t = (b i).eval t * (z jh).eval t := by
                        have he := hyker (Fin.castAdd (n+1) i)
                        rw [hLp,hyH] at he
                        simp only [hyO] at he
                        exact sub_eq_zero.mp he
                      have heD (j : Fin n) : (z (Fin.castAdd 2 (is j))).eval t -
                          (∑ i, (A i j).eval t * (z (Fin.castAdd 2 (iy i))).eval t) = (c j).eval t * (z jh).eval t := by
                        have he := hyker (Fin.natAdd m (Fin.castAdd 1 j))
                        rw [hLd,hyH] at he
                        simp only [hyO] at he
                        exact sub_eq_zero.mp he
                      refine ⟨?_,?_,?_,?_,?_,?_⟩
                      · ext i
                        change (∑ j, (A i j).eval t * (zz (ix j)).eval t) + (zz (iw i)).eval t = (b i).eval t
                        simp only [hne,←mul_div_assoc]
                        rw [←Finset.sum_div,←add_div,heP,mul_div_cancel_right₀ _ hhp.ne']
                      · ext j
                        change (zz (is j)).eval t - (∑ i, (A i j).eval t * (zz (iy i)).eval t) = (c j).eval t
                        simp only [hne,←mul_div_assoc]
                        rw [←Finset.sum_div,←sub_div,heD,mul_div_cancel_right₀ _ hhp.ne']
                      · intro j; dsimp only [zn]; rw [hne]; exact div_nonneg (hzp _) hhp.le
                      · intro i; dsimp only [zn]; rw [hne]; exact div_nonneg (hzp _) hhp.le
                      · intro j; dsimp only [zn]; rw [hne]; exact div_nonneg (hzp _) hhp.le
                      · intro i; dsimp only [zn]; rw [hne]; exact div_nonneg (hzp _) hhp.le
                    exact ⟨hevent.mono (fun t ht => ⟨ht.1,ht.2.2.1,ht.2.2.2.1⟩),
                      hevent.mono (fun t ht => ⟨ht.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2⟩)⟩
                  obtain ⟨mr,hmr⟩ := hmul μ (z jr)
                  obtain ⟨M,hM⟩ := hmul mr hi
                  have hMv : M.val = μ.val := by
                    rw [hvalmul _ _ _ hM,hvalmul _ _ _ hmr,hrval,hhiv,add_zero,add_zero]
                  obtain ⟨lam,hlam⟩ := WithBot.ne_bot_iff_exists.mp hμval
                  obtain ⟨C,hC⟩ := hup M lam (by rw [hMv,←hlam])
                  have hFbound : ∀ᶠ t in atTop, F zn t ≤ M.eval t := by
                    filter_upwards [hzreal,hnE,hhpos,hM,hmr,hhi] with t ⟨y,hy,he,hp⟩ hne hhp hm hmr hhi
                    have hyO (k : Fin D) : y (io k) = (z (Fin.castAdd 2 k)).eval t := hp (Fin.castAdd 2 k)
                    have hyR : y ir = (z jr).eval t := hp jr
                    have heG := he (Fin.natAdd m (Fin.natAdd n (0 : Fin 1)))
                    rw [hLg,hyR] at heG
                    simp only [hyO] at heG
                    have hF0 : (∑ k, (Z k).eval t * (z (Fin.castAdd 2 k)).eval t) ≤ μ.eval t * (z jr).eval t := by
                      linarith [hy it]
                    have hFn : F zn t = (∑ k, (Z k).eval t * (z (Fin.castAdd 2 k)).eval t) / (z jh).eval t := by
                      dsimp only [F]
                      rw [hflatN]
                      simp only [hne,←mul_div_assoc]
                      rw [Finset.sum_div]
                    rw [hFn,hm,hmr,hhi,←div_eq_mul_inv]
                    exact div_le_div_of_nonneg_right hF0 hhp.le
                  refine ⟨⟨zn,hznfeas,hznval⟩,?_⟩
                  rw [←hznval,←hlam]
                  apply hGval zn hznfeas lam C
                  filter_upwards [hFlow zn hznfeas,hFbound,hC] with t h1 h2 h3
                  exact h1.trans (h2.trans ((le_abs_self _).trans h3))
                have heq : tropicalSublevel A b c μ.val = K := Set.Subset.antisymm hforward hreverse
                rw [heq]
                exact hKpoly
              )
            · obtain ⟨z0, hz0⟩ := hstrict
              obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp hμval
              have hpos0 : ∀ f : Puiseux, (∀ᶠ t in atTop, 0 < f.eval t) → f.val ≠ ⊥ := by
                intro f hf h
                obtain ⟨t, ht⟩ := hf.exists
                rw [hzero f h t] at ht
                exact lt_irrefl _ ht
              have hsub : ∀ f g : Puiseux, ∀ L : ℝ, g.val ≠ ⊥ → f.val + g.val ≤ L →
                  f.val ≤ ((L - WithBot.unbotD 0 g.val : ℝ) : WithBot ℝ) := by
                intro f g L hg hfg
                obtain ⟨b', hb⟩ := WithBot.ne_bot_iff_exists.mp hg
                rw [← hb] at hfg ⊢
                rw [WithBot.unbotD_coe]
                by_cases hf : f.val = ⊥
                · rw [hf]; exact bot_le
                obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hf
                rw [← ha] at hfg ⊢
                rw [← WithBot.coe_add, WithBot.coe_le_coe] at hfg
                exact WithBot.coe_le_coe.mpr (by linarith)
              have hvb : ∀ f : Puiseux, ∃ a : ℝ, f.val ≤ a := by
                intro f
                by_cases hb : f.val = ⊥
                · exact ⟨0, by rw [hb]; exact bot_le⟩
                · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hb; exact ⟨a, ha.ge⟩
              choose B hB using hvb
              obtain ⟨E1, hE1⟩ := (Set.finite_range fun j : Fin n => max (B (z0.1 j)) (B (z0.2.2.1 j))).bddAbove
              obtain ⟨E2, hE2⟩ := (Set.finite_range fun i : Fin m => max (B (z0.2.1 i)) (B (z0.2.2.2 i))).bddAbove
              set Λ := max v (2 * max E1 E2) with hΛ
              have hΛ1 : v ≤ Λ := le_max_left _ _
              have hΛ2 : 2 * max E1 E2 ≤ Λ := le_max_right _ _
              have hpair : ∀ f g : Puiseux, B f ≤ max E1 E2 → B g ≤ max E1 E2 → f.val + g.val ≤ (Λ : WithBot ℝ) := by
                intro f g hf hg
                calc f.val + g.val ≤ (B f : WithBot ℝ) + B g := add_le_add (hB f) (hB g)
                  _ = ((B f + B g : ℝ) : WithBot ℝ) := (WithBot.coe_add _ _).symm
                  _ ≤ Λ := WithBot.coe_le_coe.mpr (by linarith)
              have hz0x : ∀ j, (z0.1 j).val + (z0.2.2.1 j).val ≤ (Λ : WithBot ℝ) := by
                intro j
                have hm : max (B (z0.1 j)) (B (z0.2.2.1 j)) ≤ E1 := hE1 ⟨j, rfl⟩
                exact hpair _ _ ((le_max_left _ _).trans (hm.trans (le_max_left _ _)))
                  ((le_max_right _ _).trans (hm.trans (le_max_left _ _)))
              have hz0w : ∀ i, (z0.2.1 i).val + (z0.2.2.2 i).val ≤ (Λ : WithBot ℝ) := by
                intro i
                have hm : max (B (z0.2.1 i)) (B (z0.2.2.2 i)) ≤ E2 := hE2 ⟨i, rfl⟩
                exact hpair _ _ ((le_max_left _ _).trans (hm.trans (le_max_right _ _)))
                  ((le_max_right _ _).trans (hm.trans (le_max_right _ _)))
              have hz0pos := hz0.mono fun t ht => ht.2.2
              have hpx : ∀ j, (z0.1 j).val ≠ ⊥ := fun j => hpos0 _ (hz0pos.mono fun t ht => ht.1 j)
              have hpw : ∀ i, (z0.2.1 i).val ≠ ⊥ := fun i => hpos0 _ (hz0pos.mono fun t ht => ht.2.1 i)
              have hps : ∀ j, (z0.2.2.1 j).val ≠ ⊥ := fun j => hpos0 _ (hz0pos.mono fun t ht => ht.2.2.1 j)
              have hpy : ∀ i, (z0.2.2.2 i).val ≠ ⊥ := fun i => hpos0 _ (hz0pos.mono fun t ht => ht.2.2.2 i)
              refine ⟨Fin.append (Fin.append (fun j => Λ - WithBot.unbotD 0 (z0.2.2.1 j).val)
                (fun i => Λ - WithBot.unbotD 0 (z0.2.2.2 i).val))
                (Fin.append (fun j => Λ - WithBot.unbotD 0 (z0.1 j).val) (fun i => Λ - WithBot.unbotD 0 (z0.2.1 i).val)), ?_⟩
              rintro q ⟨⟨z, hz, rfl⟩, hgap⟩ k
              rw [← hv] at hgap
              have hgx : ∀ j, (z.1 j).val + (z.2.2.1 j).val ≤ (Λ : WithBot ℝ) := by
                intro j
                have := (Finset.le_sup (f := fun i => valPoint z (Fin.castAdd (n+m) i) +
                  valPoint z (Fin.natAdd (n+m) i)) (Finset.mem_univ (Fin.castAdd m j))).trans hgap
                simp only [valPoint, Fin.append_left, Fin.append_right] at this
                exact this.trans (WithBot.coe_le_coe.mpr hΛ1)
              have hgw : ∀ i, (z.2.1 i).val + (z.2.2.2 i).val ≤ (Λ : WithBot ℝ) := by
                intro i
                have := (Finset.le_sup (f := fun i => valPoint z (Fin.castAdd (n+m) i) +
                  valPoint z (Fin.natAdd (n+m) i)) (Finset.mem_univ (Fin.natAdd n i))).trans hgap
                simp only [valPoint, Fin.append_left, Fin.append_right] at this
                exact this.trans (WithBot.coe_le_coe.mpr hΛ1)
              choose C1 hC1 using fun j => hprodbd _ _ Λ (hgx j)
              choose C2 hC2 using fun i => hprodbd _ _ Λ (hgw i)
              choose C3 hC3 using fun j => hprodbd _ _ Λ (hz0x j)
              choose C4 hC4 using fun i => hprodbd _ _ Λ (hz0w i)
              set K := (∑ j, C1 j) + (∑ i, C2 i) + (∑ j, C3 j) + (∑ i, C4 i) with hK
              have hbig : ∀ᶠ t in atTop,
                  (∑ j, (z.1 j).eval t * (z0.2.2.1 j).eval t) + (∑ i, (z.2.1 i).eval t * (z0.2.2.2 i).eval t)
                  + (∑ j, (z0.1 j).eval t * (z.2.2.1 j).eval t) + (∑ i, (z0.2.1 i).eval t * (z.2.2.2 i).eval t)
                  ≤ K * t ^ Λ ∧
                  (∀ j, 0 ≤ (z.1 j).eval t * (z0.2.2.1 j).eval t) ∧
                  (∀ i, 0 ≤ (z.2.1 i).eval t * (z0.2.2.2 i).eval t) ∧
                  (∀ j, 0 ≤ (z0.1 j).eval t * (z.2.2.1 j).eval t) ∧
                  (∀ i, 0 ≤ (z0.2.1 i).eval t * (z.2.2.2 i).eval t) := by
                filter_upwards [hz.1, hz.2, hz0, eventually_all.mpr hC1, eventually_all.mpr hC2,
                  eventually_all.mpr hC3, eventually_all.mpr hC4] with t hp hd h0 h1 h2 h3 h4
                obtain ⟨hp1, hp2, hp3⟩ := hp
                obtain ⟨hd1, hd2, hd3⟩ := hd
                obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h0
                have i1 := hlin (evalFun z.1 t) (evalFun z0.2.2.1 t) (evalFun z.2.1 t) (evalFun z0.2.2.2 t) _ _ _ hp1 e2
                have i2 := hlin (evalFun z0.1 t) (evalFun z.2.2.1 t) (evalFun z0.2.1 t) (evalFun z.2.2.2 t) _ _ _ e1 hd1
                have i3 := hlin (evalFun z.1 t) (evalFun z.2.2.1 t) (evalFun z.2.1 t) (evalFun z.2.2.2 t) _ _ _ hp1 hd1
                have i4 := hlin (evalFun z0.1 t) (evalFun z0.2.2.1 t) (evalFun z0.2.1 t) (evalFun z0.2.2.2 t) _ _ _ e1 e2
                simp only [dotProduct, evalFun] at i1 i2 i3 i4
                have s1 : ∑ j, (z.1 j).eval t * (z.2.2.1 j).eval t ≤ ∑ j, C1 j * t ^ Λ :=
                  Finset.sum_le_sum fun j _ => (le_abs_self _).trans (h1 j)
                have s2 : ∑ i, (z.2.1 i).eval t * (z.2.2.2 i).eval t ≤ ∑ i, C2 i * t ^ Λ :=
                  Finset.sum_le_sum fun i _ => (le_abs_self _).trans (h2 i)
                have s3 : ∑ j, (z0.1 j).eval t * (z0.2.2.1 j).eval t ≤ ∑ j, C3 j * t ^ Λ :=
                  Finset.sum_le_sum fun j _ => (le_abs_self _).trans (h3 j)
                have s4 : ∑ i, (z0.2.1 i).eval t * (z0.2.2.2 i).eval t ≤ ∑ i, C4 i * t ^ Λ :=
                  Finset.sum_le_sum fun i _ => (le_abs_self _).trans (h4 i)
                rw [← Finset.sum_mul] at s1 s2 s3 s4
                refine ⟨?_, fun j => mul_nonneg (hp2 j) (e5 j).le, fun i => mul_nonneg (hp3 i) (e6 i).le,
                  fun j => mul_nonneg (e3 j).le (hd2 j), fun i => mul_nonneg (e4 i).le (hd3 i)⟩
                have : K * t ^ Λ = (∑ j, C1 j) * t ^ Λ + (∑ i, C2 i) * t ^ Λ + (∑ j, C3 j) * t ^ Λ
                  + (∑ i, C4 i) * t ^ Λ := by rw [hK]; ring
                rw [this]
                have c1 : ∑ j, (z.1 j).eval t * (z.2.2.1 j).eval t = ∑ j, (z.2.2.1 j).eval t * (z.1 j).eval t :=
                  Finset.sum_congr rfl fun j _ => mul_comm _ _
                linarith
              have hsing : ∀ (ι : Type) [Fintype ι] (F : ι → ℝ) (j : ι), (∀ j, 0 ≤ F j) → F j ≤ ∑ j, F j :=
                fun ι _ F j hF => Finset.single_le_sum (fun j _ => hF j) (Finset.mem_univ j)
              refine Fin.addCases (fun k1 => Fin.addCases (fun j => ?_) (fun i => ?_) k1)
                (fun k2 => Fin.addCases (fun j => ?_) (fun i => ?_) k2) k
              · simp only [valPoint, Fin.append_left, Fin.append_right]
                refine hsub _ _ Λ (hps j) (hcore _ _ Λ K ?_)
                filter_upwards [hbig] with t ⟨hs, n1, n2, n3, n4⟩
                rw [abs_of_nonneg (n1 j)]
                have := hsing _ _ j n1
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n2 i
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n3 i
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n4 i
                linarith
              · simp only [valPoint, Fin.append_left, Fin.append_right]
                refine hsub _ _ Λ (hpy i) (hcore _ _ Λ K ?_)
                filter_upwards [hbig] with t ⟨hs, n1, n2, n3, n4⟩
                rw [abs_of_nonneg (n2 i)]
                have := hsing _ _ i n2
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n1 i
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n3 i
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n4 i
                linarith
              · simp only [valPoint, Fin.append_left, Fin.append_right]
                refine hsub _ _ Λ (hpx j) ?_
                rw [add_comm]
                refine hcore _ _ Λ K ?_
                filter_upwards [hbig] with t ⟨hs, n1, n2, n3, n4⟩
                rw [abs_of_nonneg (n3 j)]
                have := hsing _ _ j n3
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n1 i
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n2 i
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n4 i
                linarith
              · simp only [valPoint, Fin.append_left, Fin.append_right]
                refine hsub _ _ Λ (hpw i) ?_
                rw [add_comm]
                refine hcore _ _ Λ K ?_
                filter_upwards [hbig] with t ⟨hs, n1, n2, n3, n4⟩
                rw [abs_of_nonneg (n4 i)]
                have := hsing _ _ i n4
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n1 i
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n2 i
                have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n3 i
                linarith
            · intro z hz
              refine ⟨⟨z, hcentral_feas z hz, rfl⟩, ?_⟩
              unfold tropicalGap tropicalDot
              refine Finset.sup_le fun i _ => ?_
              refine Fin.addCases (fun j => ?_) (fun k => ?_) i
              · simp only [valPoint, Fin.append_left, Fin.append_right]
                apply hprod
                filter_upwards [hz] with t ht
                exact ht.2.2.1 j
              · simp only [valPoint, Fin.append_left, Fin.append_right]
                apply hprod
                filter_upwards [hz] with t ht
                rw [mul_comm]
                exact ht.2.2.2.1 k
        )
