-- Prove2me | solution 1 for LogBarrierIPM.Iterations.Supplement.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:35:15.039001+00:00
-- url     : https://prove2.me/submissions/46961b64-a465-4790-8a1b-cc4fdb8b9c63

import Mathlib
import Definitions.hex_de.hex_f0.Def_LogBarrierIPM_Iterations_Supplement_PuiseuxGeometry

open Filter Matrix

open LogBarrierIPM
open LogBarrierIPM.Iterations
open LogBarrierIPM.Iterations.Supplement

open LogBarrierIPM.Curvature
set_option maxHeartbeats 0

theorem solution {p d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin p) (Fin d) Puiseux) (b : Fin p → Puiseux)
    (horthant : kOrthant (kPolyhedron A b)) :
    (∀ᶠ t in atTop, ∀ x ∈ realPolyhedron A b t, ∀ i, 0 ≤ x i) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
      hausdorffH (logImage t (realPolyhedron A b t))
        (valVec '' kPolyhedron A b) ≤ (ε : EReal) := by
          classical
          have VAL : ∀ f : Puiseux, ((∀ α, f.coeff α = 0) ∧ f.val = ⊥) ∨
              ∃ m, f.coeff m ≠ 0 ∧ (∀ α, f.coeff α ≠ 0 → α ≤ m) ∧ f.val = (m : WithBot ℝ) := by
            intro f
            by_cases hne : (Function.support f.coeff).Nonempty
            · right
              obtain ⟨α0, h0⟩ := hne
              have hfin := f.support_finite_above α0
              have hS : hfin.toFinset.Nonempty := ⟨α0, by simp [hfin.mem_toFinset]; exact h0⟩
              obtain ⟨m, hm, hmax⟩ := hfin.toFinset.exists_max_image id hS
              rw [hfin.mem_toFinset] at hm
              have hub : ∀ α, f.coeff α ≠ 0 → α ≤ m := by
                intro α hα
                by_cases h : α0 ≤ α
                · exact hmax α ((hfin.mem_toFinset).2 ⟨h, hα⟩)
                · linarith [hm.1]
              refine ⟨m, hm.2, hub, ?_⟩
              unfold Puiseux.val
              rw [if_pos ⟨α0, h0⟩]
              congr 1
              exact IsGreatest.csSup_eq ⟨hm.2, fun α hα => hub α hα⟩
            · left
              have hz : ∀ α, f.coeff α = 0 := by
                intro α; by_contra h; exact hne ⟨α, h⟩
              refine ⟨hz, ?_⟩
              unfold Puiseux.val
              rw [if_neg hne]
          have Z : ∀ f : Puiseux, (∀ α, f.coeff α = 0) → ∀ t, f.eval t = 0 := by
            intro f hf t
            unfold Puiseux.eval
            simp [hf]
          have MON : ∀ c r : ℝ, ∃ p : Puiseux, (∀ α, p.coeff α = if α = r then c else 0) ∧
              ∀ t, p.eval t = c * t ^ r := by
            intro c r
            refine ⟨⟨fun α => if α = r then c else 0, ?_, ?_⟩, fun α => rfl, ?_⟩
            · intro c'
              apply (Set.finite_singleton r).subset
              intro α hα
              simp only [Set.mem_ofPred_eq] at hα
              by_contra h
              exact hα.2 (if_neg h)
            · refine ⟨1, one_pos, fun t _ => ?_⟩
              apply summable_of_ne_finset_zero (s := {r})
              intro α hα
              simp at hα
              simp [hα]
            · intro t
              unfold Puiseux.eval
              simp only
              rw [tsum_eq_single r]
              · simp
              · intro α hα; simp [hα]
          have MONval : ∀ (p : Puiseux) (c r : ℝ), (∀ α, p.coeff α = if α = r then c else 0) → c ≠ 0 →
              p.val = (r : WithBot ℝ) := by
            intro p c r hp hc
            rcases VAL p with ⟨hz, _⟩ | ⟨m, hm, hub, hv⟩
            · have := hz r; rw [hp, if_pos rfl] at this; exact absurd this hc
            · rw [hv]
              have : m = r := by
                by_contra h; exact hm (by rw [hp, if_neg h])
              rw [this]
          -- dominated convergence for tails
          have DC : ∀ (w : ℝ → ℝ) (a ρ : ℝ), 0 < ρ → (∀ t, ρ < t → Summable fun α => |w α| * t ^ α) →
              (∀ α, w α ≠ 0 → α < a) →
              Tendsto (fun t : ℝ => ∑' α, |w α| * t ^ (α - a)) atTop (nhds 0) := by
            intro w a ρ hρ hs hlt
            have ht0 : 0 < ρ + 1 := by linarith
            have hsum : Summable fun α => |w α| * (ρ + 1) ^ (α - a) := by
              have := (hs (ρ + 1) (by linarith)).mul_right (((ρ + 1) ^ a)⁻¹)
              refine this.congr (fun α => ?_)
              rw [Real.rpow_sub ht0]; ring
            have h0 : (0 : ℝ) = ∑' α : ℝ, (0 : ℝ) := by simp
            rw [h0]
            apply tendsto_tsum_of_dominated_convergence hsum
            · intro α
              by_cases hw : w α = 0
              · simp [hw]
              · have hlt' : 0 < a - α := by linarith [hlt α hw]
                have := (tendsto_rpow_neg_atTop hlt').const_mul (|w α|)
                simp only [mul_zero, neg_sub] at this
                exact this
            · filter_upwards [eventually_ge_atTop (ρ + 1)] with t ht α
              rw [Real.norm_eq_abs, abs_mul, abs_abs]
              by_cases hw : w α = 0
              · simp [hw]
              · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
                exact Real.rpow_le_rpow_of_nonpos ht0 ht (by linarith [hlt α hw])
          have SUMM : ∀ (w : ℝ → ℝ) (t : ℝ), 0 < t → Summable (fun α => |w α| * t ^ α) →
              Summable (fun α => w α * t ^ α) := by
            intro w t ht hs
            refine Summable.of_norm (hs.congr fun α => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
          have LEAD : ∀ (f : Puiseux) (m : ℝ), f.coeff m ≠ 0 → (∀ α, f.coeff α ≠ 0 → α ≤ m) →
              ∀ ε > 0, ∀ᶠ t in atTop, |f.eval t - f.coeff m * t ^ m| ≤ ε * t ^ m := by
            intro f m hm hub ε hε
            obtain ⟨ρ, hρ, hs⟩ := f.abs_summable
            set w : ℝ → ℝ := fun α => if α = m then 0 else f.coeff α with hw
            have hws : ∀ t, ρ < t → Summable fun α => |w α| * t ^ α := by
              intro t ht
              refine (hs t ht).of_nonneg_of_le (fun α => mul_nonneg (abs_nonneg _)
                (Real.rpow_nonneg (by linarith) _)) (fun α => ?_)
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
              simp only [hw]; split_ifs <;> simp
            have hlt : ∀ α, w α ≠ 0 → α < m := by
              intro α hα
              simp only [hw] at hα
              split_ifs at hα with h
              · exact absurd rfl hα
              · exact lt_of_le_of_ne (hub α hα) h
            have hT := DC w m ρ hρ hws hlt
            filter_upwards [hT.eventually (gt_mem_nhds hε), eventually_gt_atTop ρ] with t h1 ht
            have htp : 0 < t := by linarith
            have hfs := SUMM f.coeff t htp (hs t ht)
            have e1 : f.eval t = f.coeff m * t ^ m + ∑' α, w α * t ^ α := by
              unfold Puiseux.eval
              rw [hfs.tsum_eq_add_tsum_ite m]
              congr 1
              apply tsum_congr; intro α; simp only [hw]; split_ifs <;> simp
            rw [e1, add_sub_cancel_left]
            have e2 : ∑' α, |w α| * t ^ α = t ^ m * ∑' α, |w α| * t ^ (α - m) := by
              rw [← tsum_mul_left]
              apply tsum_congr; intro α
              rw [Real.rpow_sub htp]
              have : 0 < t ^ m := Real.rpow_pos_of_pos htp _
              field_simp
            calc |∑' α, w α * t ^ α| ≤ ∑' α, ‖w α * t ^ α‖ := by
                  rw [← Real.norm_eq_abs]
                  apply norm_tsum_le_tsum_norm
                  refine (hws t ht).congr fun α => ?_
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htp _)]
              _ = ∑' α, |w α| * t ^ α := by
                  apply tsum_congr; intro α
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htp _)]
              _ = t ^ m * ∑' α, |w α| * t ^ (α - m) := e2
              _ ≤ t ^ m * ε := by
                  apply mul_le_mul_of_nonneg_left (le_of_lt h1) (Real.rpow_nonneg htp.le _)
              _ = ε * t ^ m := by ring
          have POS : ∀ (f : Puiseux) (m : ℝ), KNonneg f → f.coeff m ≠ 0 →
              (∀ α, f.coeff α ≠ 0 → α ≤ m) → 0 < f.coeff m := by
            intro f m hf hm hub
            by_contra hneg
            have hc : f.coeff m < 0 := lt_of_le_of_ne (not_lt.1 hneg) hm
            obtain ⟨t, h1, h2, h3⟩ := ((LEAD f m hm hub (-(f.coeff m) / 2) (by linarith)).and
              (hf.and (eventually_gt_atTop 0))).exists
            have hp : 0 < t ^ m := Real.rpow_pos_of_pos h3 _
            have := (abs_le.1 h1).2
            nlinarith
          have TH : ∀ (f : Puiseux) (m : ℝ), KNonneg f → f.coeff m ≠ 0 →
              (∀ α, f.coeff α ≠ 0 → α ≤ m) →
              ∀ᶠ t in atTop, f.coeff m / 2 * t ^ m ≤ f.eval t ∧ f.eval t ≤ 2 * f.coeff m * t ^ m := by
            intro f m hf hm hub
            have hc := POS f m hf hm hub
            filter_upwards [LEAD f m hm hub (f.coeff m / 2) (by linarith), eventually_gt_atTop 0]
              with t h1 h3
            have hp : 0 < t ^ m := Real.rpow_pos_of_pos h3 _
            have := abs_le.1 h1
            constructor <;> nlinarith
          have P1 : ∀ f g : Puiseux, KNonneg f → KNonneg g → KLe f g → f.val ≤ g.val := by
            intro f g hf hg hfg
            rcases VAL f with ⟨hz, hv⟩ | ⟨m, hm, hub, hv⟩
            · rw [hv]; exact bot_le
            have hc := POS f m hf hm hub
            rcases VAL g with ⟨hz', hv'⟩ | ⟨m', hm', hub', hv'⟩
            · exfalso
              obtain ⟨t, h1, h2, h3⟩ := ((TH f m hf hm hub).and (hfg.and (eventually_gt_atTop 0))).exists
              have hp : 0 < t ^ m := Real.rpow_pos_of_pos h3 _
              rw [Z g hz' t] at h2
              nlinarith [h1.1]
            rw [hv, hv', WithBot.coe_le_coe]
            by_contra hlt
            push Not at hlt
            have hc' := POS g m' hg hm' hub'
            have hT : Tendsto (fun t : ℝ => t ^ (-(m - m'))) atTop (nhds 0) :=
              tendsto_rpow_neg_atTop (by linarith)
            have hev := hT.eventually (gt_mem_nhds (show (0:ℝ) < f.coeff m / (4 * g.coeff m') by positivity))
            obtain ⟨t, h1, h2, h3, h4, h5⟩ := ((TH f m hf hm hub).and ((TH g m' hg hm' hub').and
              (hfg.and (hev.and (eventually_gt_atTop 0))))).exists
            have hp : 0 < t ^ m' := Real.rpow_pos_of_pos h5 _
            have hpm : 0 < t ^ m := Real.rpow_pos_of_pos h5 _
            have e : t ^ m' = t ^ (-(m - m')) * t ^ m := by
              rw [← Real.rpow_add h5]; ring_nf
            have hc4 : 0 < 4 * g.coeff m' := by linarith
            have h4' : t ^ (-(m - m')) * (4 * g.coeff m') < f.coeff m := by
              rwa [lt_div_iff₀ hc4] at h4
            have : 2 * g.coeff m' * t ^ m' < f.coeff m / 2 * t ^ m := by
              rw [e]; nlinarith
            linarith [h1.1, h2.2]
          have VZ : ∀ f : Puiseux, f.val = ⊥ → ∀ t, f.eval t = 0 := by
            intro f hf
            rcases VAL f with ⟨hz, _⟩ | ⟨m, _, _, hv⟩
            · exact Z f hz
            · rw [hv] at hf; exact absurd hf (WithBot.coe_ne_bot)
          have WB : ∀ x : WithBot ℝ, x = ⊥ ∨ ∃ M : ℝ, x = ↑M := by
            intro x; induction x using WithBot.recBotCoe <;> simp
          have MONP : ∀ c r : ℝ, 0 < c → ∃ p : Puiseux, KNonneg p ∧ p.val = (r : WithBot ℝ) ∧
              ∀ t, p.eval t = c * t ^ r := by
            intro c r hc
            obtain ⟨p, hp, he⟩ := MON c r
            refine ⟨p, ?_, MONval p c r hp hc.ne', he⟩
            filter_upwards [eventually_ge_atTop 0] with t ht
            rw [he]; exact mul_nonneg hc.le (Real.rpow_nonneg ht _)
          obtain ⟨z0, hz0c, hz0v⟩ : ∃ z : Puiseux, (∀ a, z.coeff a = 0) ∧ z.val = ⊥ := by
            obtain ⟨p, hp, _⟩ := MON 0 0
            have hz : ∀ a, p.coeff a = 0 := fun a => by rw [hp]; split_ifs <;> rfl
            refine ⟨p, hz, ?_⟩
            rcases VAL p with ⟨_, hv⟩ | ⟨m, hm, _, _⟩
            · exact hv
            · exact absurd (hz m) hm
          have VB : ∀ h : Puiseux, (∀ᶠ t in atTop, h.eval t = 0) → h.val = ⊥ := by
            intro h hh
            have := P1 h z0 (by filter_upwards [hh] with t ht; rw [ht])
              (Filter.Eventually.of_forall fun t => by rw [Z z0 hz0c t])
              (by filter_upwards [hh] with t ht; rw [ht, Z z0 hz0c t])
            rw [hz0v] at this
            exact le_bot_iff.1 this
          have UB : ∀ f : Puiseux, KNonneg f → ∀ M : ℝ, f.val ≤ (M : WithBot ℝ) →
              ∃ C > 0, ∀ᶠ t in atTop, f.eval t ≤ C * t ^ M := by
            intro f hf M hM
            rcases VAL f with ⟨hz, _⟩ | ⟨m, hm, hub, hv⟩
            · refine ⟨1, one_pos, ?_⟩
              filter_upwards [eventually_gt_atTop 0] with t ht
              rw [Z f hz t]; exact mul_nonneg zero_le_one (Real.rpow_nonneg ht.le _)
            · rw [hv, WithBot.coe_le_coe] at hM
              have hc := POS f m hf hm hub
              refine ⟨2 * f.coeff m, by linarith, ?_⟩
              filter_upwards [TH f m hf hm hub, eventually_ge_atTop 1] with t h1 ht
              have := Real.rpow_le_rpow_of_exponent_le ht hM
              nlinarith [h1.2]
          have LB : ∀ f : Puiseux, KNonneg f → ∀ m : ℝ, f.val = (m : WithBot ℝ) →
              ∃ c > 0, ∀ᶠ t in atTop, c / 2 * t ^ m ≤ f.eval t ∧ f.eval t ≤ 2 * c * t ^ m := by
            intro f hf m hM
            rcases VAL f with ⟨_, hv⟩ | ⟨m', hm, hub, hv⟩
            · rw [hv] at hM; exact absurd hM.symm WithBot.coe_ne_bot
            · rw [hv, WithBot.coe_inj] at hM
              subst hM
              exact ⟨f.coeff m', POS f m' hf hm hub, TH f m' hf hm hub⟩
          have ADDU : ∀ f g : Puiseux, KNonneg f → KNonneg g →
              ∀ h : Puiseux, (∀ᶠ t in atTop, h.eval t = f.eval t + g.eval t) →
                KNonneg h ∧ h.val = max f.val g.val := by
            intro f g hf hg h hh
            have hn : KNonneg h := by
              filter_upwards [hh, hf, hg] with t h1 h2 h3; rw [h1]; linarith
            refine ⟨hn, le_antisymm ?_ ?_⟩
            · rcases WB (max f.val g.val) with hb | ⟨M, hM⟩
              · rw [hb]
                have h1 := VZ f (max_eq_bot.1 hb).1
                have h2 := VZ g (max_eq_bot.1 hb).2
                rw [VB h (by filter_upwards [hh] with t ht; rw [ht, h1, h2]; simp)]
              · rw [hM]
                obtain ⟨C1, hC1, hu1⟩ := UB f hf M (hM ▸ le_max_left _ _)
                obtain ⟨C2, hC2, hu2⟩ := UB g hg M (hM ▸ le_max_right _ _)
                obtain ⟨p, hpn, hpv, hpe⟩ := MONP (C1 + C2) M (by linarith)
                rw [← hpv]
                apply P1 h p hn hpn
                filter_upwards [hh, hu1, hu2] with t h1 h2 h3
                rw [h1, hpe]; linarith
            · apply max_le
              · apply P1 f h hf hn
                filter_upwards [hh, hg] with t h1 h2; rw [h1]; linarith
              · apply P1 g h hg hn
                filter_upwards [hh, hf] with t h1 h2; rw [h1]; linarith
          have MULU : ∀ f g : Puiseux, KNonneg f → KNonneg g →
              ∀ h : Puiseux, (∀ᶠ t in atTop, h.eval t = f.eval t * g.eval t) →
                KNonneg h ∧ h.val = f.val + g.val := by
            intro f g hf hg h hh
            have hn : KNonneg h := by
              filter_upwards [hh, hf, hg] with t h1 h2 h3; rw [h1]; exact mul_nonneg h2 h3
            refine ⟨hn, ?_⟩
            rcases WB f.val with hb | ⟨m, hm⟩
            · rw [hb, WithBot.bot_add]
              exact VB h (by filter_upwards [hh] with t ht; rw [ht, VZ f hb]; simp)
            rcases WB g.val with hb | ⟨m', hm'⟩
            · rw [hb, WithBot.add_bot]
              exact VB h (by filter_upwards [hh] with t ht; rw [ht, VZ g hb]; simp)
            obtain ⟨c, hc, h1⟩ := LB f hf m hm
            obtain ⟨c', hc', h2⟩ := LB g hg m' hm'
            rw [hm, hm', ← WithBot.coe_add]
            apply le_antisymm
            · obtain ⟨p, hpn, hpv, hpe⟩ := MONP (2 * c * (2 * c')) (m + m') (by positivity)
              rw [← hpv]
              apply P1 h p hn hpn
              filter_upwards [hh, h1, h2, eventually_gt_atTop 0] with t e h3 h4 ht
              rw [e, hpe, Real.rpow_add ht]
              have := Real.rpow_pos_of_pos ht m
              have := Real.rpow_pos_of_pos ht m'
              calc f.eval t * g.eval t ≤ (2 * c * t ^ m) * (2 * c' * t ^ m') :=
                    mul_le_mul h3.2 h4.2 (by nlinarith [h4.1]) (by positivity)
                _ = _ := by ring
            · obtain ⟨p, hpn, hpv, hpe⟩ := MONP (c / 2 * (c' / 2)) (m + m') (by positivity)
              rw [← hpv]
              apply P1 p h hpn hn
              filter_upwards [hh, h1, h2, eventually_gt_atTop 0] with t e h3 h4 ht
              rw [e, hpe, Real.rpow_add ht]
              have := Real.rpow_pos_of_pos ht m
              have := Real.rpow_pos_of_pos ht m'
              calc c / 2 * (c' / 2) * (t ^ m * t ^ m') = (c / 2 * t ^ m) * (c' / 2 * t ^ m') := by ring
                _ ≤ f.eval t * g.eval t :=
                    mul_le_mul h3.1 h4.1 (by positivity) (by nlinarith [h3.1])
          have ADDE : ∀ f g : Puiseux, ∃ h : Puiseux, ∀ᶠ t in atTop, h.eval t = f.eval t + g.eval t := by
            intro f g
            obtain ⟨ρf, hρf, hsf⟩ := f.abs_summable
            obtain ⟨ρg, hρg, hsg⟩ := g.abs_summable
            have hs : ∀ t, max ρf ρg < t → Summable fun α => |f.coeff α + g.coeff α| * t ^ α := by
              intro t ht
              have ht1 : ρf < t := lt_of_le_of_lt (le_max_left _ _) ht
              have ht2 : ρg < t := lt_of_le_of_lt (le_max_right _ _) ht
              refine ((hsf t ht1).add (hsg t ht2)).of_nonneg_of_le (fun α => mul_nonneg (abs_nonneg _)
                (Real.rpow_nonneg (by linarith) _)) (fun α => ?_)
              rw [← add_mul]
              exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.rpow_nonneg (by linarith) _)
            let h : Puiseux := ⟨fun α => f.coeff α + g.coeff α, fun c => by
                apply ((f.support_finite_above c).union (g.support_finite_above c)).subset
                intro α hα
                simp only [Set.mem_ofPred_eq] at hα
                by_cases h1 : f.coeff α = 0
                · right; refine ⟨hα.1, ?_⟩; intro h2; apply hα.2; rw [h1, h2]; simp
                · left; exact ⟨hα.1, h1⟩,
              ⟨max ρf ρg, lt_max_of_lt_left hρf, hs⟩⟩
            refine ⟨h, ?_⟩
            filter_upwards [eventually_gt_atTop (max ρf ρg)] with t ht
            have ht1 : ρf < t := lt_of_le_of_lt (le_max_left _ _) ht
            have ht2 : ρg < t := lt_of_le_of_lt (le_max_right _ _) ht
            have htp : 0 < t := by linarith
            unfold Puiseux.eval
            rw [← (SUMM f.coeff t htp (hsf t ht1)).tsum_add (SUMM g.coeff t htp (hsg t ht2))]
            apply tsum_congr; intro α; simp only [h]; ring
          have BDD : ∀ f : Puiseux, ∃ A, ∀ α, f.coeff α ≠ 0 → α ≤ A := by
            intro f
            rcases VAL f with ⟨hz, _⟩ | ⟨m, _, hub, _⟩
            · exact ⟨0, fun α hα => absurd (hz α) hα⟩
            · exact ⟨m, hub⟩
          have PUSH : ∀ {ι : Type} (F e : ι → ℝ), (∀ c, {i | c ≤ e i ∧ F i ≠ 0}.Finite) →
              (∃ ρ > 0, ∀ t, ρ < t → Summable fun i => |F i| * t ^ e i) →
              ∃ h : Puiseux, (∀ γ, h.coeff γ ≠ 0 → ∃ i, e i = γ ∧ F i ≠ 0) ∧
                ∀ t, 0 < t → Summable (fun i => |F i| * t ^ e i) →
                  Summable (fun γ => |h.coeff γ| * t ^ γ) ∧
                  ∑' γ, |h.coeff γ| * t ^ γ ≤ ∑' i, |F i| * t ^ e i ∧
                  h.eval t = ∑' i, F i * t ^ e i := by
            intro ι F e hfin hsρ
            obtain ⟨ρ, hρ, hs⟩ := hsρ
            set cf : ℝ → ℝ := fun γ => ∑' i : ↑(e ⁻¹' {γ}), F i with hcf
            have key : ∀ t, 0 < t → Summable (fun i => |F i| * t ^ e i) →
                Summable (fun γ => |cf γ| * t ^ γ) ∧
                ∑' γ, |cf γ| * t ^ γ ≤ ∑' i, |F i| * t ^ e i ∧
                ∑' γ, cf γ * t ^ γ = ∑' i, F i * t ^ e i := by
              intro t ht hsum
              have hK : Summable fun i => F i * t ^ e i := by
                refine Summable.of_norm (hsum.congr fun i => ?_)
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
              have hGf := hsum.hasSum.tsum_fiberwise e
              have hKf := hK.hasSum.tsum_fiberwise e
              have hfib : ∀ γ, ∑' i : ↑(e ⁻¹' {γ}), F i * t ^ e i = cf γ * t ^ γ := by
                intro γ
                simp only [hcf]
                rw [← tsum_mul_right]
                apply tsum_congr; intro i
                have := i.2
                simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
                rw [this]
              have hle : ∀ γ, |cf γ| * t ^ γ ≤ ∑' i : ↑(e ⁻¹' {γ}), |F i| * t ^ e i := by
                intro γ
                have e0 : |cf γ| * t ^ γ = ‖cf γ * t ^ γ‖ := by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
                rw [e0, ← hfib γ]
                refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
                · refine (hsum.subtype _).congr fun i => ?_
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]; rfl
                · apply tsum_congr; intro i
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
              have hsm : Summable (fun γ => |cf γ| * t ^ γ) :=
                hGf.summable.of_nonneg_of_le (fun γ => mul_nonneg (abs_nonneg _)
                  (Real.rpow_nonneg ht.le _)) hle
              refine ⟨hsm, ?_, ?_⟩
              · rw [← hGf.tsum_eq]
                exact hsm.tsum_le_tsum hle hGf.summable
              · rw [← hKf.tsum_eq]
                apply tsum_congr; intro γ; rw [hfib γ]
            let h : Puiseux := ⟨cf, fun c => by
                apply ((hfin c).image e).subset
                intro γ hγ
                simp only [Set.mem_ofPred_eq] at hγ
                by_contra hcon
                apply hγ.2
                simp only [hcf]
                have : ∀ i : ↑(e ⁻¹' {γ}), F i = 0 := by
                  intro i
                  by_contra hF
                  have := i.2
                  simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
                  exact hcon ⟨i, ⟨by rw [this]; exact hγ.1, hF⟩, this⟩
                simp [this],
              ⟨ρ, hρ, fun t ht => (key t (by linarith) (hs t ht)).1⟩⟩
            refine ⟨h, ?_, fun t ht hsum => ?_⟩
            · intro γ hγ
              by_contra hcon
              push Not at hcon
              apply hγ
              show cf γ = 0
              simp only [hcf]
              have : ∀ i : ↑(e ⁻¹' {γ}), F i = 0 := by
                intro i
                have := i.2
                simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
                exact hcon i this
              simp [this]
            · obtain ⟨k1, k2, k3⟩ := key t ht hsum
              exact ⟨k1, k2, k3⟩
          have MUL : ∀ f g : Puiseux, ∃ h : Puiseux,
              (∀ γ, h.coeff γ ≠ 0 → ∃ α β, α + β = γ ∧ f.coeff α ≠ 0 ∧ g.coeff β ≠ 0) ∧
              ∀ t, 0 < t → Summable (fun α => |f.coeff α| * t ^ α) →
                Summable (fun β => |g.coeff β| * t ^ β) →
                Summable (fun γ => |h.coeff γ| * t ^ γ) ∧
                ∑' γ, |h.coeff γ| * t ^ γ ≤
                  (∑' α, |f.coeff α| * t ^ α) * (∑' β, |g.coeff β| * t ^ β) ∧
                h.eval t = f.eval t * g.eval t := by
            intro f g
            obtain ⟨A, hA⟩ := BDD f
            obtain ⟨B, hB⟩ := BDD g
            obtain ⟨ρf, hρf, hsf⟩ := f.abs_summable
            obtain ⟨ρg, hρg, hsg⟩ := g.abs_summable
            have hprod : ∀ t, 0 < t → Summable (fun α => |f.coeff α| * t ^ α) →
                Summable (fun β => |g.coeff β| * t ^ β) →
                Summable (fun p : ℝ × ℝ => |f.coeff p.1 * g.coeff p.2| * t ^ (p.1 + p.2)) := by
              intro t ht s1 s2
              have := Summable.mul_of_nonneg (f := fun α => |f.coeff α| * t ^ α)
                (g := fun β => |g.coeff β| * t ^ β) s1 s2
                (fun α => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.le _))
                (fun α => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.le _))
              refine this.congr (fun p => ?_)
              rw [abs_mul, Real.rpow_add ht]; ring
            obtain ⟨h, hsupp, hkey⟩ := PUSH (ι := ℝ × ℝ) (fun p => f.coeff p.1 * g.coeff p.2)
              (fun p => p.1 + p.2) (fun c => by
                apply (((f.support_finite_above (c - B))).prod (g.support_finite_above (c - A))).subset
                intro p hp
                simp only [Set.mem_ofPred_eq] at hp
                obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hp.2
                have k1 := hA _ h1
                have k2 := hB _ h2
                have k3 := hp.1
                exact ⟨⟨by linarith only [k1, k2, k3], h1⟩, ⟨by linarith only [k1, k2, k3], h2⟩⟩)
              ⟨max ρf ρg, lt_max_of_lt_left hρf, fun t ht =>
                hprod t (lt_of_le_of_lt (le_max_of_le_left hρf.le) ht)
                  (hsf t (lt_of_le_of_lt (le_max_left _ _) ht))
                  (hsg t (lt_of_le_of_lt (le_max_right _ _) ht))⟩
            refine ⟨h, fun γ hγ => ?_, fun t ht s1 s2 => ?_⟩
            · obtain ⟨p, hp1, hp2⟩ := hsupp γ hγ
              exact ⟨p.1, p.2, hp1, (mul_ne_zero_iff.1 hp2).1, (mul_ne_zero_iff.1 hp2).2⟩
            · have hps := Summable.mul_of_nonneg (f := fun α => |f.coeff α| * t ^ α)
                (g := fun β => |g.coeff β| * t ^ β) s1 s2
                (fun α => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.le _))
                (fun α => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.le _))
              obtain ⟨k1, k2, k3⟩ := hkey t ht (hprod t ht s1 s2)
              refine ⟨k1, ?_, ?_⟩
              · rw [s1.tsum_mul_tsum s2 hps]
                refine k2.trans (le_of_eq ?_)
                apply tsum_congr; intro p
                rw [abs_mul, Real.rpow_add ht]; ring
              · rw [k3]
                have n1 : Summable fun α => ‖f.coeff α * t ^ α‖ := s1.congr fun α => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
                have n2 : Summable fun α => ‖g.coeff α * t ^ α‖ := s2.congr fun α => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
                unfold Puiseux.eval
                rw [tsum_mul_tsum_of_summable_norm n1 n2]
                apply tsum_congr; intro p
                rw [Real.rpow_add ht]; ring
          have INV : ∀ f : Puiseux, KPositive f → ∃ h : Puiseux, ∀ᶠ t in atTop, f.eval t * h.eval t = 1 := by
            intro f hf
            have hfn : KNonneg f := hf.mono (fun t ht => ht.le)
            rcases VAL f with ⟨hz, _⟩ | ⟨m, hm, hub, _⟩
            · exfalso
              obtain ⟨t, h1⟩ := hf.exists
              rw [Z f hz t] at h1; exact lt_irrefl _ h1
            have hc : 0 < f.coeff m := POS f m hfn hm hub
            clear P1 TH LEAD VZ WB MONP VB UB LB ADDU MULU ADDE BDD MONval POS
            set c := f.coeff m with hcdef
            obtain ⟨ρf, hρf, hsf⟩ := f.abs_summable
            have hvs : ∀ t, ρf < t → Summable fun β => |if β = m then 0 else -(f.coeff β / c)| *
                t ^ (β - m) := by
              intro t ht
              have htp : 0 < t := by linarith
              refine ((hsf t ht).mul_right (1 / (c * t ^ m))).of_nonneg_of_le
                (fun β => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg htp.le _)) (fun β => ?_)
              have := Real.rpow_pos_of_pos htp m
              split_ifs with hb
              · simp only [abs_zero, zero_mul]
                exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg htp.le _)) (by positivity)
              · rw [abs_neg, abs_div, abs_of_pos hc, Real.rpow_sub htp]
                apply le_of_eq; ring
            obtain ⟨v, hvsupp, hvkey⟩ := PUSH (ι := ℝ) (fun β => if β = m then 0 else -(f.coeff β / c))
              (fun β => β - m) (fun c' => by
                apply (f.support_finite_above (c' + m)).subset
                intro β hβ
                simp only [Set.mem_ofPred_eq] at hβ
                split_ifs at hβ with hb
                · exact absurd rfl hβ.2
                · refine ⟨by linarith only [hβ.1], fun h0 => hβ.2 (by rw [h0]; simp)⟩)
              ⟨ρf, hρf, hvs⟩
            have hvneg : ∀ γ, v.coeff γ ≠ 0 → γ < 0 := by
              intro γ hγ
              obtain ⟨β, hβ, hF⟩ := hvsupp γ hγ
              split_ifs at hF with hb
              · exact absurd rfl hF
              · have : f.coeff β ≠ 0 := fun h0 => hF (by rw [h0]; simp)
                have := lt_of_le_of_ne (hub β this) hb
                linarith only [this, hβ]
            obtain ⟨δ, hδ, hδv⟩ : ∃ δ > 0, ∀ γ, v.coeff γ ≠ 0 → γ ≤ -δ := by
              have S := v.support_finite_above (-1)
              by_cases hne : S.toFinset.Nonempty
              · obtain ⟨x0, hx0, hmax⟩ := S.toFinset.exists_max_image id hne
                rw [S.mem_toFinset] at hx0
                have hx0n := hvneg x0 hx0.2
                refine ⟨min 1 (-x0), lt_min one_pos (by linarith only [hx0n]), fun γ hγ => ?_⟩
                by_cases h1 : -1 ≤ γ
                · have := hmax γ (S.mem_toFinset.2 ⟨h1, hγ⟩)
                  have := min_le_right 1 (-x0)
                  simp only [id] at *
                  linarith
                · have := min_le_left 1 (-x0)
                  linarith
              · refine ⟨1, one_pos, fun γ hγ => ?_⟩
                by_contra h1
                exact hne ⟨γ, S.mem_toFinset.2 ⟨by linarith, hγ⟩⟩
            obtain ⟨ρv, hρv, hsv⟩ := v.abs_summable
            have hV := DC v.coeff 0 ρv hρv hsv (fun γ h => hvneg γ h)
            obtain ⟨T, hT⟩ := eventually_atTop.1 (hV.eventually (gt_mem_nhds (one_half_pos (α := ℝ))))
            have hT' : ∀ t ≥ T, ∑' γ, |v.coeff γ| * t ^ γ < 1 / 2 := by
              intro t ht; have := hT t ht; simpa only [sub_zero] using this
            obtain ⟨one, hone, hone_e⟩ := MON 1 0
            choose mul hmul using MUL
            let pw : ℕ → Puiseux := fun n => (fun p => mul p v)^[n] one
            have pw_succ : ∀ n, pw (n + 1) = mul (pw n) v := fun n =>
              Function.iterate_succ_apply' (fun p => mul p v) n one
            have pw0 : pw 0 = one := rfl
            have hsupp_pw : ∀ n : ℕ, ∀ γ, (pw n).coeff γ ≠ 0 → γ ≤ -(n * δ) := by
              intro n
              induction n with
              | zero =>
                intro γ h
                rw [pw0, hone] at h
                split_ifs at h with hg
                · simp [hg]
                · exact absurd rfl h
              | succ n ih =>
                intro γ h
                rw [pw_succ] at h
                obtain ⟨α, β, hab, h1, h2⟩ := (hmul (pw n) v).1 γ h
                have := ih α h1
                have := hδv β h2
                push_cast
                linarith
            have hpw : ∀ t, 0 < t → Summable (fun γ => |v.coeff γ| * t ^ γ) → ∀ n : ℕ,
                Summable (fun γ => |(pw n).coeff γ| * t ^ γ) ∧
                ∑' γ, |(pw n).coeff γ| * t ^ γ ≤ (∑' γ, |v.coeff γ| * t ^ γ) ^ n ∧
                (pw n).eval t = (v.eval t) ^ n := by
              intro t ht hsvt n
              induction n with
              | zero =>
                rw [pw0]
                have e1 : ∀ γ, |one.coeff γ| * t ^ γ = if γ = 0 then 1 else 0 := by
                  intro γ; rw [hone]; split_ifs with hg
                  · rw [hg]; simp
                  · simp
                refine ⟨?_, ?_, ?_⟩
                · refine (summable_of_ne_finset_zero (s := {0}) (fun γ hγ => ?_) :
                    Summable fun γ : ℝ => if γ = 0 then (1:ℝ) else 0).congr (fun γ => (e1 γ).symm)
                  rw [if_neg (by simpa using hγ)]
                · rw [tsum_congr e1, tsum_ite_eq]; simp
                · rw [hone_e]; simp
              | succ n ih =>
                obtain ⟨a1, a2, a3⟩ := (hmul (pw n) v).2 t ht ih.1 hsvt
                rw [pw_succ]
                refine ⟨a1, a2.trans ?_, by rw [a3, ih.2.2, pow_succ]⟩
                rw [pow_succ]
                exact mul_le_mul_of_nonneg_right ih.2.1
                  (tsum_nonneg fun γ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.le _))
            have hfinh : ∀ c', {p : ℕ × ℝ | c' ≤ p.2 - m ∧ (pw p.1).coeff p.2 / c ≠ 0}.Finite := by
              intro c'
              apply (Set.Finite.biUnion (Finset.range (⌈-(c' + m) / δ⌉₊ + 1)).finite_toSet
                (fun n _ => ((pw n).support_finite_above (c' + m)).image (fun γ => (n, γ)))).subset
              rintro ⟨n, γ⟩ ⟨h1, h2⟩
              have h3 : (pw n).coeff γ ≠ 0 := (div_ne_zero_iff.1 h2).1
              have h4 := hsupp_pw n γ h3
              simp only at h1
              have h5 : (n:ℝ) ≤ -(c' + m) / δ := by
                rw [le_div_iff₀ hδ]; linarith
              have h6 : n ≤ ⌈-(c' + m) / δ⌉₊ := by exact_mod_cast h5.trans (Nat.le_ceil _)
              exact Set.mem_iUnion₂.2 ⟨n, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le h6)),
                γ, ⟨by linarith, h3⟩, rfl⟩
            set ρ := max (max T ρv) (max ρf 1) with hρ
            have tfacts : ∀ t, ρ < t → 0 < t ∧ T ≤ t ∧ ρv < t ∧ ρf < t := by
              intro t ht
              have a1 := le_max_left (max T ρv) (max ρf 1)
              have a2 := le_max_right (max T ρv) (max ρf 1)
              have a3 := le_max_left T ρv
              have a4 := le_max_right T ρv
              have a5 := le_max_left ρf 1
              have a6 := le_max_right ρf 1
              refine ⟨by linarith, by linarith, by linarith, by linarith⟩
            have hK : ∀ t, ρ < t →
                Summable (fun p : ℕ × ℝ => |(pw p.1).coeff p.2 / c| * t ^ (p.2 - m)) := by
              intro t ht
              obtain ⟨htp, hTt, hvt, _⟩ := tfacts t ht
              have hsvt := hsv t hvt
              have hVlt := hT' t hTt
              have hV0 : 0 ≤ ∑' γ, |v.coeff γ| * t ^ γ :=
                tsum_nonneg fun γ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg htp.le _)
              have hterm : ∀ (n : ℕ) (γ : ℝ), |(pw n).coeff γ / c| * t ^ (γ - m) =
                  |(pw n).coeff γ| * t ^ γ * (1 / (c * t ^ m)) := by
                intro n γ; rw [abs_div, abs_of_pos hc, Real.rpow_sub htp]; ring
              have hK0 : 0 ≤ 1 / (c * t ^ m) := by
                have := Real.rpow_pos_of_pos htp m; positivity
              refine (summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _)
                (Real.rpow_nonneg htp.le _))).2 ⟨fun n => ?_, ?_⟩
              · simp only [hterm]; exact (hpw t htp hsvt n).1.mul_right _
              · simp only [hterm]
                refine ((summable_geometric_of_lt_one hV0 (by linarith)).mul_right
                  (1 / (c * t ^ m))).of_nonneg_of_le (fun n => tsum_nonneg fun γ =>
                    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg htp.le _)) hK0) (fun n => ?_)
                rw [tsum_mul_right]
                exact mul_le_mul_of_nonneg_right (hpw t htp hsvt n).2.1 hK0
            obtain ⟨h, -, hkey⟩ := PUSH (ι := ℕ × ℝ) (fun p => (pw p.1).coeff p.2 / c) (fun p => p.2 - m)
              hfinh ⟨ρ, by linarith [(tfacts (ρ + 1) (by linarith)).1, le_max_right ρf 1,
                le_max_right (max T ρv) (max ρf 1)], hK⟩
            refine ⟨h, ?_⟩
            filter_upwards [eventually_gt_atTop ρ] with t ht
            obtain ⟨htp, hTt, hvt, hft⟩ := tfacts t ht
            have hsvt := hsv t hvt
            have hVlt := hT' t hTt
            have hvabs : |v.eval t| < 1 := by
              have : |v.eval t| ≤ ∑' γ, |v.coeff γ| * t ^ γ := by
                unfold Puiseux.eval; rw [← Real.norm_eq_abs]
                refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
                · exact hsvt.congr fun γ => by
                    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htp _)]
                · apply tsum_congr; intro γ
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htp _)]
              linarith
            have hheval : h.eval t = (1 - v.eval t)⁻¹ * (1 / (c * t ^ m)) := by
              rw [(hkey t htp (hK t ht)).2.2]
              have hsig : Summable (fun p : ℕ × ℝ => (pw p.1).coeff p.2 / c * t ^ (p.2 - m)) :=
                Summable.of_norm ((hK t ht).congr fun p => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htp _)])
              rw [hsig.tsum_prod]
              have hin : ∀ n : ℕ, ∑' γ, (pw n).coeff γ / c * t ^ (γ - m) =
                  (v.eval t) ^ n * (1 / (c * t ^ m)) := by
                intro n
                rw [← (hpw t htp hsvt n).2.2]
                unfold Puiseux.eval
                rw [← tsum_mul_right]
                apply tsum_congr; intro γ
                rw [Real.rpow_sub htp]; ring
              simp only [hin]
              rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hvabs]
            have hfeval : f.eval t = c * t ^ m * (1 - v.eval t) := by
              have hfs := SUMM f.coeff t htp (hsf t hft)
              have hve := (hvkey t htp (hvs t hft)).2.2
              have htm : t ^ m ≠ 0 := (Real.rpow_pos_of_pos htp m).ne'
              have e2 : c * t ^ m * v.eval t = -(∑' β, if β = m then 0 else f.coeff β * t ^ β) := by
                rw [hve, ← tsum_mul_left, ← tsum_neg]
                apply tsum_congr; intro β
                split_ifs with hb
                · simp
                · rw [Real.rpow_sub htp]; field_simp
              rw [mul_sub, mul_one, e2, sub_neg_eq_add]
              unfold Puiseux.eval
              exact hfs.tsum_eq_add_tsum_ite m
            rw [hfeval, hheval]
            have h1 : 1 - v.eval t ≠ 0 := by linarith [abs_lt.1 hvabs]
            have h2 : c * t ^ m ≠ 0 := by
              have := Real.rpow_pos_of_pos htp m; positivity
            field_simp
          -- ===== germ layer =====
          obtain ⟨G, hG⟩ : ∃ G : (ℝ → ℝ) → Prop, ∀ φ, G φ ↔ ∃ f : Puiseux, ∀ᶠ t in atTop, f.eval t = φ t :=
            ⟨_, fun _ => Iff.rfl⟩
          have Pval_zero : ∀ f : Puiseux, (∀ᶠ t in atTop, f.eval t = 0) → f.val = ⊥ := by
            intro f hf; exact VB f hf
          have Pval_pos : ∀ f : Puiseux, (∀ᶠ t in atTop, 0 < f.eval t) →
              ∃ v : ℝ, f.val = (v : WithBot ℝ) ∧ Tendsto (fun t => Real.logb t (f.eval t)) atTop (nhds v) := by
            intro f hf
            rcases VAL f with ⟨hz, _⟩ | ⟨m, hm, hub, hv⟩
            · exfalso
              obtain ⟨t, ht⟩ := hf.exists
              rw [Z f hz t] at ht; exact lt_irrefl _ ht
            have hfn : KNonneg f := hf.mono (fun t ht => ht.le)
            have hc := POS f m hfn hm hub
            refine ⟨m, hv, ?_⟩
            have hlow : Tendsto (fun t => m + Real.log (f.coeff m / 2) / Real.log t) atTop (nhds m) := by
              have := (tendsto_const_nhds (x := Real.log (f.coeff m / 2))).div_atTop Real.tendsto_log_atTop
              simpa using (tendsto_const_nhds (x := m)).add this
            have hup : Tendsto (fun t => m + Real.log (2 * f.coeff m) / Real.log t) atTop (nhds m) := by
              have := (tendsto_const_nhds (x := Real.log (2 * f.coeff m))).div_atTop Real.tendsto_log_atTop
              simpa using (tendsto_const_nhds (x := m)).add this
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
            · filter_upwards [TH f m hfn hm hub, eventually_gt_atTop 1] with t h1 ht
              have htp : (0:ℝ) < t := by linarith
              have hl : 0 < Real.log t := Real.log_pos ht
              have hp : 0 < t ^ m := Real.rpow_pos_of_pos htp _
              have h2 : 0 < f.coeff m / 2 * t ^ m := by positivity
              have hlog := Real.log_le_log h2 h1.1
              rw [Real.log_mul (by positivity) hp.ne', Real.log_rpow htp] at hlog
              rw [Real.logb, le_div_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
              linarith
            · filter_upwards [TH f m hfn hm hub, eventually_gt_atTop 1] with t h1 ht
              have htp : (0:ℝ) < t := by linarith
              have hl : 0 < Real.log t := Real.log_pos ht
              have hp : 0 < t ^ m := Real.rpow_pos_of_pos htp _
              have h2 : 0 < f.coeff m / 2 * t ^ m := by positivity
              have hlog := Real.log_le_log (lt_of_lt_of_le h2 h1.1) h1.2
              rw [Real.log_mul (by positivity) hp.ne', Real.log_rpow htp] at hlog
              rw [Real.logb, div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
              linarith
          have Gcongr : ∀ φ ψ : ℝ → ℝ, G φ → (∀ᶠ t in atTop, φ t = ψ t) → G ψ := by
            intro φ ψ hφ h
            obtain ⟨f, hf⟩ := (hG φ).1 hφ
            exact (hG ψ).2 ⟨f, by filter_upwards [hf, h] with t h1 h2; rw [h1, h2]⟩
          have Gmono : ∀ c α : ℝ, G (fun t => c * t ^ α) := by
            intro c α
            obtain ⟨q, _, hq⟩ := MON c α
            exact (hG _).2 ⟨q, Eventually.of_forall hq⟩
          have Gadd : ∀ φ ψ : ℝ → ℝ, G φ → G ψ → G (fun t => φ t + ψ t) := by
            intro φ ψ hφ hψ
            obtain ⟨f, hf⟩ := (hG φ).1 hφ
            obtain ⟨g, hg⟩ := (hG ψ).1 hψ
            obtain ⟨h, hh⟩ := ADDE f g
            exact (hG _).2 ⟨h, by filter_upwards [hf, hg, hh] with t h1 h2 h3; rw [h3, h1, h2]⟩
          have Gmul : ∀ φ ψ : ℝ → ℝ, G φ → G ψ → G (fun t => φ t * ψ t) := by
            intro φ ψ hφ hψ
            obtain ⟨f, hf⟩ := (hG φ).1 hφ
            obtain ⟨g, hg⟩ := (hG ψ).1 hψ
            obtain ⟨h, _, hk⟩ := MUL f g
            obtain ⟨ρf, hρf, hsf⟩ := f.abs_summable
            obtain ⟨ρg, hρg, hsg⟩ := g.abs_summable
            refine (hG _).2 ⟨h, ?_⟩
            filter_upwards [eventually_gt_atTop (max ρf ρg), hf, hg] with t ht h1 h2
            have ht1 : ρf < t := lt_of_le_of_lt (le_max_left _ _) ht
            have ht2 : ρg < t := lt_of_le_of_lt (le_max_right _ _) ht
            rw [(hk t (by linarith) (hsf t ht1) (hsg t ht2)).2.2, h1, h2]
          have Gtri : ∀ φ : ℝ → ℝ, G φ → (∀ᶠ t in atTop, 0 < φ t) ∨ (∀ᶠ t in atTop, φ t = 0) ∨
              (∀ᶠ t in atTop, φ t < 0) := by
            intro φ hφ
            obtain ⟨f, hf⟩ := (hG φ).1 hφ
            rcases VAL f with ⟨hz, _⟩ | ⟨m, hm, hub, _⟩
            · right; left
              filter_upwards [hf] with t h1; rw [← h1, Z f hz t]
            have hε : 0 < |f.coeff m| / 2 := by positivity
            have hL := LEAD f m hm hub _ hε
            rcases lt_or_gt_of_ne hm with hneg | hpos
            · right; right
              filter_upwards [hL, hf, eventually_gt_atTop 0] with t h1 h2 ht
              have hp : 0 < t ^ m := Real.rpow_pos_of_pos ht _
              rw [abs_of_neg hneg] at h1
              have := (abs_le.1 h1).2
              rw [← h2]; nlinarith
            · left
              filter_upwards [hL, hf, eventually_gt_atTop 0] with t h1 h2 ht
              have hp : 0 < t ^ m := Real.rpow_pos_of_pos ht _
              rw [abs_of_pos hpos] at h1
              have := (abs_le.1 h1).1
              rw [← h2]; nlinarith
          have Ginv : ∀ φ : ℝ → ℝ, G φ → G (fun t => (φ t)⁻¹) := by
            have hposinv : ∀ φ : ℝ → ℝ, G φ → (∀ᶠ t in atTop, 0 < φ t) → G (fun t => (φ t)⁻¹) := by
              intro φ hφ hp
              obtain ⟨f, hf⟩ := (hG φ).1 hφ
              have hK : KPositive f := by
                filter_upwards [hf, hp] with t h1 h2; rw [h1]; exact h2
              obtain ⟨h, hh⟩ := INV f hK
              refine (hG _).2 ⟨h, ?_⟩
              filter_upwards [hf, hh] with t h1 h2
              rw [← h1]; exact (inv_eq_of_mul_eq_one_right h2).symm
            intro φ hφ
            rcases Gtri φ hφ with hp | hz | hn
            · exact hposinv φ hφ hp
            · refine Gcongr _ _ (Gmono 0 0) ?_
              filter_upwards [hz] with t ht; rw [ht]; simp
            · have hψ : G (fun t => (-1 * t ^ (0:ℝ)) * φ t) := Gmul _ _ (Gmono (-1) 0) hφ
              have hψp : ∀ᶠ t in atTop, 0 < (-1 * t ^ (0:ℝ)) * φ t := by
                filter_upwards [hn] with t ht; simp only [Real.rpow_zero]; linarith
              have := Gmul _ _ (Gmono (-1) 0) (hposinv _ hψ hψp)
              refine Gcongr _ _ this (Eventually.of_forall fun t => ?_)
              simp only [Real.rpow_zero]
              rw [mul_inv]; ring
          have Gsum : ∀ (J : Type) [Fintype J] (Φ : J → ℝ → ℝ), (∀ j, G (Φ j)) →
              G (fun t => ∑ j, Φ j t) := by
            intro J _ Φ hΦ
            have : ∀ s : Finset J, G (fun t => ∑ j ∈ s, Φ j t) := by
              intro s
              induction s using Finset.induction_on with
              | empty => exact Gcongr _ _ (Gmono 0 0) (Eventually.of_forall fun t => by simp)
              | insert a s ha ih =>
                refine Gcongr _ _ (Gadd _ _ (hΦ a) ih) (Eventually.of_forall fun t => ?_)
                simp only [Finset.sum_insert ha]
            exact this Finset.univ
          have Gdet : ∀ (n : ℕ) (Φ : Fin n → Fin n → ℝ → ℝ), (∀ a b, G (Φ a b)) →
              G (fun t => (Matrix.of fun a b => Φ a b t).det) := by
            intro n Φ hΦ
            have Gprod : ∀ (Ψ : Fin n → ℝ → ℝ), (∀ i, G (Ψ i)) → G (fun t => ∏ i, Ψ i t) := by
              intro Ψ hΨ
              have : ∀ s : Finset (Fin n), G (fun t => ∏ i ∈ s, Ψ i t) := by
                intro s
                induction s using Finset.induction_on with
                | empty => exact Gcongr _ _ (Gmono 1 0) (Eventually.of_forall fun t => by simp)
                | insert a s ha ih =>
                  refine Gcongr _ _ (Gmul _ _ (hΨ a) ih) (Eventually.of_forall fun t => ?_)
                  simp only [Finset.prod_insert ha]
              exact this Finset.univ
            have hS := Gsum (Equiv.Perm (Fin n))
              (fun σ t => ((Equiv.Perm.sign σ : ℤ) : ℝ) * t ^ (0:ℝ) * ∏ i, Φ (σ i) i t)
              (fun σ => Gmul _ _ (Gmono _ 0) (Gprod _ (fun i => hΦ (σ i) i)))
            refine Gcongr _ _ hS (Eventually.of_forall fun t => ?_)
            rw [Matrix.det_apply']
            simp [Real.rpow_zero]
          have Glog : ∀ φ : ℝ → ℝ, G φ → (∀ᶠ t in atTop, 0 < φ t) →
              ∃ v : ℝ, Tendsto (fun t => Real.logb t (φ t)) atTop (nhds v) := by
            intro φ hφ hp
            obtain ⟨f, hf⟩ := (hG φ).1 hφ
            obtain ⟨v, _, hv⟩ := Pval_pos f (by filter_upwards [hf, hp] with t h1 h2; rw [h1]; exact h2)
            refine ⟨v, hv.congr' ?_⟩
            filter_upwards [hf] with t h1; rw [h1]
          have Gdom : ∀ φ ψ : ℝ → ℝ, G φ → G ψ → (∀ᶠ t in atTop, 0 < φ t) →
              ∃ N : ℝ, ∀ᶠ t in atTop, ψ t < t ^ N * φ t := by
            intro φ ψ hφ hψ hp
            obtain ⟨v, hv⟩ := Glog φ hφ hp
            have hle : (∀ᶠ t in atTop, ψ t ≤ 0) → ∃ N : ℝ, ∀ᶠ t in atTop, ψ t < t ^ N * φ t := by
              intro h0
              refine ⟨0, ?_⟩
              filter_upwards [h0, hp] with t h1 h2
              simp only [Real.rpow_zero, one_mul]; linarith
            rcases Gtri ψ hψ with hq | hz | hn
            · obtain ⟨w, hw⟩ := Glog ψ hψ hq
              refine ⟨w - v + 1, ?_⟩
              filter_upwards [hw.eventually (gt_mem_nhds (show w < w + 1/2 by linarith)),
                hv.eventually (lt_mem_nhds (show v - 1/2 < v by linarith)), hq, hp,
                eventually_gt_atTop 1] with t h1 h2 h3 h4 ht
              have htp : (0:ℝ) < t := by linarith
              have e1 : ψ t = t ^ (Real.logb t (ψ t)) := (Real.rpow_logb htp ht.ne' h3).symm
              have e2 : φ t = t ^ (Real.logb t (φ t)) := (Real.rpow_logb htp ht.ne' h4).symm
              rw [e1, e2, ← Real.rpow_add htp]
              rw [Real.rpow_lt_rpow_left_iff ht]
              linarith
            · exact hle (hz.mono fun t h => h.le)
            · exact hle (hn.mono fun t h => h.le)
          -- ===== real conic decomposition =====
          have RGa : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n' : ℕ) (M : Matrix ι (Fin (n'+1)) ℝ)
              (z : Fin (n'+1) → ℝ), M *ᵥ z = 0 → (∀ w, M *ᵥ w = 0 → ∃ c : ℝ, w = c • z) →
              ∃ ρ : Fin n' → ι, ∃ c : ℝ, z = c • (fun k => (Matrix.of
                (Matrix.vecCons (Pi.single k (1:ℝ)) (fun a => M (ρ a)))).det) := by
            intro ι _ _ n' M z hz hker
            have mkL : ∀ w : Fin (n'+1) → ℝ, ∃ L : (Fin (n'+1) → ℝ) →ₗ[ℝ] ℝ,
                ∀ v, L v = ∑ k, v k * w k := fun w =>
              ⟨{ toFun := fun v => ∑ k, v k * w k
                 map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
                 map_smul' := by intro c x; simp [Finset.mul_sum, mul_assoc] }, fun v => rfl⟩
            have orth : ∀ (S : Set (Fin (n'+1) → ℝ)) (w : Fin (n'+1) → ℝ),
                (∀ v ∈ S, ∑ k, v k * w k = 0) → ∀ v ∈ Submodule.span ℝ S, ∑ k, v k * w k = 0 := by
              intro S w hS v hv
              obtain ⟨L, hL⟩ := mkL w
              have hle : Submodule.span ℝ S ≤ LinearMap.ker L := by
                rw [Submodule.span_le]
                intro u hu
                simp only [SetLike.mem_coe, LinearMap.mem_ker, hL]
                exact hS u hu
              have := hle hv
              rw [LinearMap.mem_ker, hL] at this
              exact this
            have Lexp : ∀ (R : Fin n' → Fin (n'+1) → ℝ) (v : Fin (n'+1) → ℝ),
                (Matrix.of (Matrix.vecCons v R)).det =
                  ∑ k, v k * (Matrix.of (Matrix.vecCons (Pi.single k (1:ℝ)) R)).det := by
              intro R v
              have hsub : ∀ (x : Fin (n'+1) → ℝ) (j : Fin (n'+1)),
                  (Matrix.of (Matrix.vecCons x R)).submatrix Fin.succ j.succAbove =
                    (Matrix.of (Matrix.vecCons (0 : Fin (n'+1) → ℝ) R)).submatrix Fin.succ j.succAbove := by
                intro x j; ext a c; simp
              rw [Matrix.det_succ_row_zero]
              simp_rw [Matrix.det_succ_row_zero (Matrix.of (Matrix.vecCons (Pi.single _ (1:ℝ)) R)), hsub]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              simp only [Matrix.of_apply, Matrix.cons_val_zero, Pi.single_apply]
              rw [Finset.mul_sum, Finset.sum_eq_single k]
              · simp; ring
              · intro j _ hj; simp [hj]
              · simp
            by_cases hz0 : z = 0
            · by_cases hι : Nonempty ι
              · exact ⟨fun _ => hι.some, 0, by simp [hz0]⟩
              · exfalso
                have : IsEmpty ι := not_nonempty_iff.1 hι
                obtain ⟨c, hc⟩ := hker (Pi.single 0 1) (by funext i; exact isEmptyElim i)
                have := congr_fun hc 0
                simp [hz0] at this
            have hkerS : LinearMap.ker M.mulVecLin = ℝ ∙ z := by
              ext w
              simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
              constructor
              · intro h; obtain ⟨c, hc⟩ := hker w h; exact ⟨c, hc.symm⟩
              · rintro ⟨c, rfl⟩; rw [Matrix.mulVec_smul, hz, smul_zero]
            have hrk : Module.finrank ℝ (Submodule.span ℝ (Set.range M.row)) = n' := by
              rw [← Matrix.rank_eq_finrank_span_row]
              have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
              rw [hkerS, finrank_span_singleton hz0, Module.finrank_fin_fun] at h1
              unfold Matrix.rank
              omega
            obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ M.row
            letI : Fintype κ := Fintype.ofInjective a ha
            have hcard : Fintype.card κ = n' := by
              rw [← finrank_span_eq_card hli, hspan, hrk]
            let e : Fin n' ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
            let R : Fin n' → Fin (n'+1) → ℝ := fun i => M (a (e i))
            have hR : R = (M.row ∘ a) ∘ e := rfl
            have hspanR : Submodule.span ℝ (Set.range R) = Submodule.span ℝ (Set.range M.row) := by
              rw [hR, e.surjective.range_comp, hspan]
            have hliR : LinearIndependent ℝ R := by rw [hR]; exact hli.comp e e.injective
            refine ⟨fun i => a (e i), ?_⟩
            set cof : Fin (n'+1) → ℝ := fun k =>
              (Matrix.of (Matrix.vecCons (Pi.single k (1:ℝ)) (fun i => M (a (e i))))).det with hcof
            have hcofR : ∀ v ∈ Set.range R, ∑ k, v k * cof k = 0 := by
              rintro _ ⟨i, rfl⟩
              rw [← Lexp R (R i)]
              apply Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm
              ext c; simp [R]
            have hMcof : M *ᵥ cof = 0 := by
              funext i
              have hmem : M i ∈ Submodule.span ℝ (Set.range R) := by
                rw [hspanR]; exact Submodule.subset_span ⟨i, rfl⟩
              have := orth _ cof hcofR (M i) hmem
              simpa [Matrix.mulVec, dotProduct] using this
            obtain ⟨c', hc'⟩ := hker cof hMcof
            have hznot : z ∉ Submodule.span ℝ (Set.range R) := by
              intro hzm
              rw [hspanR] at hzm
              have hrows : ∀ v ∈ Set.range M.row, ∑ k, v k * z k = 0 := by
                rintro _ ⟨i, rfl⟩
                have := congr_fun hz i
                simpa [Matrix.mulVec, dotProduct, Matrix.row] using this
              have hzz := orth _ z hrows z hzm
              apply hz0
              funext k
              have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (z k))).1 hzz k
                (Finset.mem_univ k)
              simpa using this
            have hdet : (Matrix.of (Matrix.vecCons z R)).det ≠ 0 := by
              have hli2 : LinearIndependent ℝ (Fin.cons z R : Fin (n'+1) → Fin (n'+1) → ℝ) :=
                linearIndependent_finCons.2 ⟨hliR, hznot⟩
              have hu : IsUnit (Matrix.of (Matrix.vecCons z R)) :=
                Matrix.linearIndependent_rows_iff_isUnit.1 hli2
              exact (Matrix.isUnit_iff_isUnit_det _).1 hu |>.ne_zero
            rw [Lexp R z] at hdet
            have hc'0 : c' ≠ 0 := by
              rintro rfl
              apply hdet
              have hk : ∀ k, (Matrix.of (Matrix.vecCons (Pi.single k (1:ℝ)) R)).det = cof k :=
                fun k => rfl
              simp only [hk, hc']; simp
            refine ⟨c'⁻¹, ?_⟩
            rw [hc', smul_smul, inv_mul_cancel₀ hc'0, one_smul]
          have RGb : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) ℝ),
              (∀ w, M *ᵥ w = 0 → w = 0) → ∀ z, (∀ i, (M *ᵥ z) i ≤ 0) →
              ∃ (N : ℕ) (g : Fin N → Fin n → ℝ), (∀ j i, (M *ᵥ g j) i ≤ 0) ∧
                (∀ j w, (∀ i, (M *ᵥ g j) i = 0 → (M *ᵥ w) i = 0) → ∃ c : ℝ, w = c • g j) ∧
                z = ∑ j, g j := by
            intro ι _ _ n M hM z hz
            have mv : ∀ (x u : Fin n → ℝ) (θ : ℝ) i,
                (M *ᵥ (x + θ • u)) i = (M *ᵥ x) i + θ * (M *ᵥ u) i := by
              intro x u θ i
              simp [Matrix.mulVec_add, Matrix.mulVec_smul]
            have Sadd : ∀ x y : Fin n → ℝ,
                (∃ (N : ℕ) (g : Fin N → Fin n → ℝ), (∀ j i, (M *ᵥ g j) i ≤ 0) ∧
                  (∀ j w, (∀ i, (M *ᵥ g j) i = 0 → (M *ᵥ w) i = 0) → ∃ c : ℝ, w = c • g j) ∧
                  x = ∑ j, g j) →
                (∃ (N : ℕ) (g : Fin N → Fin n → ℝ), (∀ j i, (M *ᵥ g j) i ≤ 0) ∧
                  (∀ j w, (∀ i, (M *ᵥ g j) i = 0 → (M *ᵥ w) i = 0) → ∃ c : ℝ, w = c • g j) ∧
                  y = ∑ j, g j) →
                (∃ (N : ℕ) (g : Fin N → Fin n → ℝ), (∀ j i, (M *ᵥ g j) i ≤ 0) ∧
                  (∀ j w, (∀ i, (M *ᵥ g j) i = 0 → (M *ᵥ w) i = 0) → ∃ c : ℝ, w = c • g j) ∧
                  x + y = ∑ j, g j) := by
              rintro x y ⟨N1, g1, h1, h2, h3⟩ ⟨N2, g2, k1, k2, k3⟩
              refine ⟨N1 + N2, Fin.append g1 g2, ?_, ?_, ?_⟩
              · intro j
                refine Fin.addCases (fun j => ?_) (fun j => ?_) j
                · simpa using h1 j
                · simpa using k1 j
              · intro j
                refine Fin.addCases (fun j => ?_) (fun j => ?_) j
                · simpa using h2 j
                · simpa using k2 j
              · rw [Fin.sum_univ_add, h3, k3]; simp
            have Ssmul : ∀ (c : ℝ) (x : Fin n → ℝ), 0 ≤ c →
                (∃ (N : ℕ) (g : Fin N → Fin n → ℝ), (∀ j i, (M *ᵥ g j) i ≤ 0) ∧
                  (∀ j w, (∀ i, (M *ᵥ g j) i = 0 → (M *ᵥ w) i = 0) → ∃ c : ℝ, w = c • g j) ∧
                  x = ∑ j, g j) →
                (∃ (N : ℕ) (g : Fin N → Fin n → ℝ), (∀ j i, (M *ᵥ g j) i ≤ 0) ∧
                  (∀ j w, (∀ i, (M *ᵥ g j) i = 0 → (M *ᵥ w) i = 0) → ∃ c : ℝ, w = c • g j) ∧
                  c • x = ∑ j, g j) := by
              rintro c x hc ⟨N, g, h1, h2, h3⟩
              refine ⟨N, fun j => c • g j, ?_, ?_, ?_⟩
              · intro j i
                rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
                exact mul_nonpos_of_nonneg_of_nonpos hc (h1 j i)
              · intro j w hw
                rcases hc.lt_or_eq with hc | hc
                · obtain ⟨c', hc'⟩ := h2 j w (fun i hi => hw i (by
                    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hi, mul_zero]))
                  refine ⟨c' / c, ?_⟩
                  rw [hc', smul_smul]; congr 1; field_simp
                · subst hc
                  have : M *ᵥ w = 0 := by
                    funext i; exact hw i (by simp)
                  refine ⟨0, ?_⟩
                  rw [hM w this]; simp
              · rw [h3, Finset.smul_sum]
            have Sext : ∀ x : Fin n → ℝ, (∀ i, (M *ᵥ x) i ≤ 0) →
                (∀ w, (∀ i, (M *ᵥ x) i = 0 → (M *ᵥ w) i = 0) → ∃ c : ℝ, w = c • x) →
                (∃ (N : ℕ) (g : Fin N → Fin n → ℝ), (∀ j i, (M *ᵥ g j) i ≤ 0) ∧
                  (∀ j w, (∀ i, (M *ᵥ g j) i = 0 → (M *ᵥ w) i = 0) → ∃ c : ℝ, w = c • g j) ∧
                  x = ∑ j, g j) := by
              intro x hx hE
              exact ⟨1, fun _ => x, fun _ => hx, fun _ => hE, by simp⟩
            have EXIT : ∀ x u : Fin n → ℝ, (∀ i, (M *ᵥ x) i ≤ 0) → (∃ i, 0 < (M *ᵥ u) i) →
                ∃ θ : ℝ, ∃ i0, 0 ≤ θ ∧ (∀ i, (M *ᵥ (x + θ • u)) i ≤ 0) ∧
                  (M *ᵥ (x + θ • u)) i0 = 0 ∧ 0 < (M *ᵥ u) i0 ∧
                  θ = -(M *ᵥ x) i0 / (M *ᵥ u) i0 := by
              rintro x u hx ⟨i1, hi1⟩
              have hs : (Finset.univ.filter fun i => 0 < (M *ᵥ u) i).Nonempty :=
                ⟨i1, by simp [hi1]⟩
              obtain ⟨i0, hi0s, hmin⟩ := (Finset.univ.filter fun i => 0 < (M *ᵥ u) i).exists_min_image
                (fun i => -(M *ᵥ x) i / (M *ᵥ u) i) hs
              have hu0 : 0 < (M *ᵥ u) i0 := by simpa using hi0s
              have hθ : 0 ≤ -(M *ᵥ x) i0 / (M *ᵥ u) i0 := div_nonneg (by linarith [hx i0]) hu0.le
              refine ⟨-(M *ᵥ x) i0 / (M *ᵥ u) i0, i0, hθ, ?_, ?_, hu0, rfl⟩
              · intro i
                rw [mv]
                by_cases hui : 0 < (M *ᵥ u) i
                · have := hmin i (by simp [hui])
                  rw [le_div_iff₀ hui] at this
                  linarith
                · push Not at hui
                  nlinarith [hx i]
              · rw [mv]; field_simp; ring
            have CNT : ∀ x y : Fin n → ℝ, (∀ i, (M *ᵥ y) i < 0 → (M *ᵥ x) i < 0) →
                (∃ i0, (M *ᵥ x) i0 < 0 ∧ (M *ᵥ y) i0 = 0) →
                (Finset.univ.filter fun i => (M *ᵥ y) i < 0).card <
                  (Finset.univ.filter fun i => (M *ᵥ x) i < 0).card := by
              rintro x y hsub ⟨i0, h1, h2⟩
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨i0, by simp [h1], by simp [h2]⟩
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact hsub i hi
            have key : ∀ k : ℕ, ∀ z : Fin n → ℝ, (∀ i, (M *ᵥ z) i ≤ 0) →
                (Finset.univ.filter fun i => (M *ᵥ z) i < 0).card = k →
                (∃ (N : ℕ) (g : Fin N → Fin n → ℝ), (∀ j i, (M *ᵥ g j) i ≤ 0) ∧
                  (∀ j w, (∀ i, (M *ᵥ g j) i = 0 → (M *ᵥ w) i = 0) → ∃ c : ℝ, w = c • g j) ∧
                  z = ∑ j, g j) := by
              intro k
              induction k using Nat.strong_induction_on with
              | _ k ih =>
              intro z hz hk
              have IH : ∀ y : Fin n → ℝ, (∀ i, (M *ᵥ y) i ≤ 0) →
                  (Finset.univ.filter fun i => (M *ᵥ y) i < 0).card <
                    (Finset.univ.filter fun i => (M *ᵥ z) i < 0).card →
                  (∃ (N : ℕ) (g : Fin N → Fin n → ℝ), (∀ j i, (M *ᵥ g j) i ≤ 0) ∧
                    (∀ j w, (∀ i, (M *ᵥ g j) i = 0 → (M *ᵥ w) i = 0) → ∃ c : ℝ, w = c • g j) ∧
                    y = ∑ j, g j) := by
                intro y hy hlt
                exact ih _ (hk ▸ hlt) y hy rfl
              by_cases hE : ∀ w, (∀ i, (M *ᵥ z) i = 0 → (M *ᵥ w) i = 0) → ∃ c : ℝ, w = c • z
              · exact Sext z hz hE
              push Not at hE
              obtain ⟨w0, hT0, hnot0⟩ := hE
              -- z has a non-tight row
              have hzneg : ∃ i, (M *ᵥ z) i < 0 := by
                by_contra hcon
                push Not at hcon
                have hz0 : M *ᵥ z = 0 := funext fun i => le_antisymm (hz i) (hcon i)
                have hzz : z = 0 := hM z hz0
                have hw0 : M *ᵥ w0 = 0 := funext fun i => hT0 i (by rw [hz0]; rfl)
                exact hnot0 0 (by rw [hM w0 hw0, zero_smul])
              -- normalize: a direction with some negative row
              obtain ⟨w, hT, hnot, hwneg⟩ : ∃ w : Fin n → ℝ,
                  (∀ i, (M *ᵥ z) i = 0 → (M *ᵥ w) i = 0) ∧ (∀ c : ℝ, w ≠ c • z) ∧
                  ∃ i, (M *ᵥ w) i < 0 := by
                by_cases hneg : ∃ i, (M *ᵥ w0) i < 0
                · exact ⟨w0, hT0, hnot0, hneg⟩
                · push Not at hneg
                  refine ⟨-w0, fun i hi => by rw [Matrix.mulVec_neg, Pi.neg_apply, hT0 i hi, neg_zero],
                    fun c hc => hnot0 (-c) (by rw [neg_smul, ← hc, neg_neg]), ?_⟩
                  by_contra hcon
                  push Not at hcon
                  have : M *ᵥ w0 = 0 := funext fun i => by
                    have h1 := hcon i
                    rw [Matrix.mulVec_neg, Pi.neg_apply] at h1
                    have h2 := hneg i
                    simp only [Pi.zero_apply]
                    linarith
                  exact hnot0 0 (by rw [hM w0 this, zero_smul])
              obtain ⟨i2, hi2⟩ := hwneg
              have hnegw : ∃ i, 0 < (M *ᵥ (-w)) i := ⟨i2, by rw [Matrix.mulVec_neg, Pi.neg_apply]; linarith⟩
              -- exit along -w
              obtain ⟨θ2, j2, hθ2, hb, hbj, hbu, hθ2e⟩ := EXIT z (-w) hz hnegw
              have hzj2 : (M *ᵥ z) j2 < 0 := by
                rcases (hz j2).lt_or_eq with h | h
                · exact h
                · exfalso
                  have := hT j2 h
                  rw [Matrix.mulVec_neg, Pi.neg_apply, this] at hbu; simp at hbu
              have hθ2p : 0 < θ2 := by rw [hθ2e]; exact div_pos (by linarith) hbu
              have hbcnt : (Finset.univ.filter fun i => (M *ᵥ (z + θ2 • -w)) i < 0).card <
                  (Finset.univ.filter fun i => (M *ᵥ z) i < 0).card := by
                apply CNT z _ _ ⟨j2, hzj2, hbj⟩
                intro i hi
                rcases (hz i).lt_or_eq with h | h
                · exact h
                · rw [mv, h, Matrix.mulVec_neg, Pi.neg_apply, hT i h] at hi; simp at hi
              have Sb := IH _ hb hbcnt
              by_cases hpos : ∃ i, 0 < (M *ᵥ w) i
              · -- case A: both directions exit
                obtain ⟨θ1, j1, hθ1, ha, haj, hau, hθ1e⟩ := EXIT z w hz hpos
                have hzj1 : (M *ᵥ z) j1 < 0 := by
                  rcases (hz j1).lt_or_eq with h | h
                  · exact h
                  · exfalso; rw [hT j1 h] at hau; exact lt_irrefl _ hau
                have hθ1p : 0 < θ1 := by rw [hθ1e]; exact div_pos (by linarith) hau
                have hacnt : (Finset.univ.filter fun i => (M *ᵥ (z + θ1 • w)) i < 0).card <
                    (Finset.univ.filter fun i => (M *ᵥ z) i < 0).card := by
                  apply CNT z _ _ ⟨j1, hzj1, haj⟩
                  intro i hi
                  rcases (hz i).lt_or_eq with h | h
                  · exact h
                  · rw [mv, h, hT i h] at hi; simp at hi
                have Sa := IH _ ha hacnt
                have hdec : z = (θ2 / (θ1 + θ2)) • (z + θ1 • w) + (θ1 / (θ1 + θ2)) • (z + θ2 • -w) := by
                  funext k
                  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
                  field_simp
                  ring
                rw [hdec]
                exact Sadd _ _ (Ssmul _ _ (div_nonneg hθ2 (by linarith)) Sa)
                  (Ssmul _ _ (div_nonneg hθ1 (by linarith)) Sb)
              · -- case B: w ∈ C
                push Not at hpos
                obtain ⟨cs, j3, hcs, hws, hwsj, hwsu, hcse⟩ := EXIT w (-z) hpos
                  (by obtain ⟨i, hi⟩ := hzneg; exact ⟨i, by rw [Matrix.mulVec_neg, Pi.neg_apply]; linarith⟩)
                have hzj3 : (M *ᵥ z) j3 < 0 := by
                  rw [Matrix.mulVec_neg, Pi.neg_apply] at hwsu; linarith
                have hwscnt : (Finset.univ.filter fun i => (M *ᵥ (w + cs • -z)) i < 0).card <
                    (Finset.univ.filter fun i => (M *ᵥ z) i < 0).card := by
                  apply CNT z _ _ ⟨j3, hzj3, hwsj⟩
                  intro i hi
                  rcases (hz i).lt_or_eq with h | h
                  · exact h
                  · rw [mv, Matrix.mulVec_neg, Pi.neg_apply, h, hT i h] at hi; simp at hi
                have Sws := IH _ hws hwscnt
                have hlt : θ2 * cs < 1 := by
                  by_contra hge
                  push Not at hge
                  have hcsp : 0 < cs := by
                    rcases hcs.lt_or_eq with h | h
                    · exact h
                    · rw [← h, mul_zero] at hge; linarith
                  have hv : M *ᵥ (z - cs⁻¹ • w) = 0 := by
                    funext i
                    have e : (M *ᵥ (z - cs⁻¹ • w)) i = (M *ᵥ z) i - cs⁻¹ * (M *ᵥ w) i := by
                      simp [Matrix.mulVec_sub, Matrix.mulVec_smul]
                    rw [e, Pi.zero_apply]
                    have h1 := hb i
                    rw [mv, Matrix.mulVec_neg, Pi.neg_apply] at h1
                    have h2 := hws i
                    rw [mv, Matrix.mulVec_neg, Pi.neg_apply] at h2
                    have hwi := hpos i
                    have hinv : cs⁻¹ ≤ θ2 := by
                      rw [inv_le_iff_one_le_mul₀ hcsp]; linarith
                    have hcsinv : 0 < cs⁻¹ := inv_pos.2 hcsp
                    apply le_antisymm
                    · nlinarith
                    · have : (M *ᵥ w) i ≤ cs * (M *ᵥ z) i := by linarith
                      have h3 : cs⁻¹ * (M *ᵥ w) i ≤ cs⁻¹ * (cs * (M *ᵥ z) i) :=
                        mul_le_mul_of_nonneg_left this hcsinv.le
                      rw [← mul_assoc, inv_mul_cancel₀ hcsp.ne', one_mul] at h3
                      linarith
                  have h0 := hM _ hv
                  apply hnot cs
                  have : z = cs⁻¹ • w := sub_eq_zero.1 h0
                  rw [this, smul_smul, mul_inv_cancel₀ hcsp.ne', one_smul]
                have hdec : z = (1 / (1 - θ2 * cs)) • (z + θ2 • -w) +
                    (θ2 / (1 - θ2 * cs)) • (w + cs • -z) := by
                  have hne : (1 - θ2 * cs) ≠ 0 := by linarith
                  funext k
                  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
                  field_simp
                  ring
                rw [hdec]
                exact Sadd _ _ (Ssmul _ _ (div_nonneg zero_le_one (by linarith)) Sb)
                  (Ssmul _ _ (div_nonneg hθ2 (by linarith)) Sws)
            exact key _ z hz rfl
          have RG : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n' : ℕ) (M : Matrix ι (Fin (n'+1)) ℝ),
              (∀ w, M *ᵥ w = 0 → w = 0) → ∀ z, (∀ i, (M *ᵥ z) i ≤ 0) →
              ∃ β : (Fin n' → ι) → ℝ, (∀ ρ i, (M *ᵥ (β ρ • (fun k => (Matrix.of
                  (Matrix.vecCons (Pi.single k (1:ℝ)) (fun a => M (ρ a)))).det))) i ≤ 0) ∧
                z = ∑ ρ, β ρ • (fun k => (Matrix.of
                  (Matrix.vecCons (Pi.single k (1:ℝ)) (fun a => M (ρ a)))).det) := by
            intro ι _ _ n' M hpt z hz
            obtain ⟨N, g, hgC, hgE, hzs⟩ := RGb ι (n'+1) M hpt z hz
            have hj : ∀ j, ∃ ρ : Fin n' → ι, ∃ c : ℝ, g j = c • (fun k => (Matrix.of
                (Matrix.vecCons (Pi.single k (1:ℝ)) (fun a => M (ρ a)))).det) := by
              intro j
              obtain ⟨ρ', c, hc⟩ := RGa {i // (M *ᵥ g j) i = 0} n' (fun i => M i.1) (g j)
                (by funext i; exact i.2) (fun w hw => hgE j w (fun i hi => congrFun hw ⟨i, hi⟩))
              exact ⟨fun a => (ρ' a).1, c, hc⟩
            choose ρf cf hcf using hj
            refine ⟨fun ρ => ∑ j ∈ Finset.univ.filter (fun j => ρf j = ρ), cf j, ?_, ?_⟩
            · have key : ∀ ρ, (∑ j ∈ Finset.univ.filter (fun j => ρf j = ρ), cf j) • (fun k => (Matrix.of
                  (Matrix.vecCons (Pi.single k (1:ℝ)) (fun a => M (ρ a)))).det) =
                  ∑ j ∈ Finset.univ.filter (fun j => ρf j = ρ), g j := by
                intro ρ
                rw [Finset.sum_smul]
                apply Finset.sum_congr rfl
                intro j hj
                rw [hcf j, (Finset.mem_filter.1 hj).2]
              intro ρ i
              rw [key, Matrix.mulVec_sum, Finset.sum_apply]
              exact Finset.sum_nonpos (fun j _ => hgC j i)
            · rw [hzs, ← Finset.sum_fiberwise Finset.univ ρf g]
              apply Finset.sum_congr rfl
              intro ρ _
              rw [Finset.sum_smul]
              apply Finset.sum_congr rfl
              intro j hj
              rw [hcf j, (Finset.mem_filter.1 hj).2]
          -- ===== homogenized cones =====
          obtain ⟨sg, hsg_cs, hsg_last⟩ : ∃ sg : (Fin d → Bool) → Fin (d+1) → ℝ,
              (∀ σ k, sg σ k.castSucc = if σ k then 1 else -1) ∧ (∀ σ, sg σ (Fin.last d) = 1) :=
            ⟨fun σ c => if h : (c : ℕ) < d then (if σ ⟨c, h⟩ then 1 else -1) else 1,
              fun σ k => by simp, fun σ => by simp⟩
          obtain ⟨Mg, hMg_l, hMg_r⟩ : ∃ Mg : (Fin d → Bool) → (Fin p ⊕ Fin (d+1)) → Fin (d+1) → ℝ → ℝ,
              (∀ σ i c t, Mg σ (Sum.inl i) c t =
                if h : (c : ℕ) < d then (A i ⟨c, h⟩).eval t else -(b i).eval t) ∧
              (∀ σ k c t, Mg σ (Sum.inr k) c t = if c = k then -sg σ k else 0) :=
            ⟨fun σ r c t => Sum.elim (fun i => if h : (c : ℕ) < d then (A i ⟨c, h⟩).eval t
                else -(b i).eval t) (fun k => if c = k then -sg σ k else 0) r,
              fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
          obtain ⟨H, hH⟩ : ∃ H : (Fin d → Bool) → (Fin d → (Fin p ⊕ Fin (d+1))) → Bool → Fin (d+1) → ℝ → ℝ,
              ∀ σ ρ s c t, H σ ρ s c t = (if s then 1 else -1) * (Matrix.of (Matrix.vecCons
                (Pi.single c (1:ℝ)) (fun a => (Matrix.of fun r c => Mg σ r c t) (ρ a)))).det :=
            ⟨_, fun _ _ _ _ _ => rfl⟩
          have ROWS : ∀ σ t (z : Fin (d+1) → ℝ),
              (∀ r, ((Matrix.of fun r c => Mg σ r c t) *ᵥ z) r ≤ 0) ↔
              ((∀ i, ∑ k : Fin d, (A i k).eval t * z k.castSucc ≤ (b i).eval t * z (Fin.last d)) ∧
                ∀ c, 0 ≤ sg σ c * z c) := by
            intro σ t z
            have hrow : ∀ r, ((Matrix.of fun r c => Mg σ r c t) *ᵥ z) r = ∑ c, Mg σ r c t * z c := by
              intro r; simp [Matrix.mulVec, dotProduct]
            have hl : ∀ i, ((Matrix.of fun r c => Mg σ r c t) *ᵥ z) (Sum.inl i) =
                ∑ k : Fin d, (A i k).eval t * z k.castSucc - (b i).eval t * z (Fin.last d) := by
              intro i
              rw [hrow, Fin.sum_univ_castSucc]
              simp only [hMg_l, Fin.val_castSucc, Fin.is_lt, dif_pos, Fin.val_last, lt_irrefl,
                dif_neg, not_false_eq_true, Fin.eta]
              ring
            have hr : ∀ k, ((Matrix.of fun r c => Mg σ r c t) *ᵥ z) (Sum.inr k) = -sg σ k * z k := by
              intro k
              rw [hrow]; simp only [hMg_r, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
            constructor
            · intro h
              refine ⟨fun i => ?_, fun c => ?_⟩
              · have := h (Sum.inl i); rw [hl] at this; linarith
              · have := h (Sum.inr c); rw [hr] at this; linarith
            · rintro ⟨h1, h2⟩ r
              rcases r with i | k
              · rw [hl]; linarith [h1 i]
              · rw [hr]; linarith [h2 k]
          have PTD : ∀ σ t (w : Fin (d+1) → ℝ), (Matrix.of fun r c => Mg σ r c t) *ᵥ w = 0 → w = 0 := by
            intro σ t w hw
            funext k
            have h := congrFun hw (Sum.inr k)
            simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hMg_r, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply] at h
            have hs : sg σ k ≠ 0 := by
              induction k using Fin.lastCases with
              | last => rw [hsg_last]; norm_num
              | cast j => rw [hsg_cs]; split_ifs <;> norm_num
            simp only [Pi.zero_apply]
            have : sg σ k * w k = 0 := by linarith
            rcases mul_eq_zero.1 this with h' | h'
            · exact absurd h' hs
            · exact h'
          have HG : ∀ σ ρ s c, G (H σ ρ s c) := by
            have hMgG : ∀ σ r c, G (Mg σ r c) := by
              intro σ r c
              rcases r with i | k
              · by_cases h : (c : ℕ) < d
                · have : G (fun t => (A i ⟨c, h⟩).eval t) :=
                    (hG _).2 ⟨A i ⟨c, h⟩, Eventually.of_forall fun _ => rfl⟩
                  exact Gcongr _ _ this (Eventually.of_forall fun t => by rw [hMg_l, dif_pos h])
                · have hb : G (fun t => (b i).eval t) := (hG _).2 ⟨b i, Eventually.of_forall fun _ => rfl⟩
                  have := Gmul _ _ (Gmono (-1) 0) hb
                  exact Gcongr _ _ this (Eventually.of_forall fun t => by rw [hMg_l, dif_neg h]; simp)
              · exact Gcongr _ _ (Gmono (if c = k then -sg σ k else 0) 0)
                  (Eventually.of_forall fun t => by rw [hMg_r]; simp)
            intro σ ρ s c
            have hent : ∀ (a q : Fin (d+1)), G (fun t => (Matrix.vecCons (Pi.single c (1:ℝ))
                (fun a => (Matrix.of fun r c => Mg σ r c t) (ρ a))) a q) := by
              intro a q
              refine Fin.cases ?_ (fun a' => ?_) a
              · have h0 := Gmono ((Pi.single c (1:ℝ) : Fin (d+1) → ℝ) q) 0
                exact Gcongr _ _ h0 (Eventually.of_forall fun t => by simp)
              · exact Gcongr _ _ (hMgG σ (ρ a') q) (Eventually.of_forall fun t => by simp)
            have hdet := Gdet (d+1) (fun a q t => (Matrix.vecCons (Pi.single c (1:ℝ))
              (fun a => (Matrix.of fun r c => Mg σ r c t) (ρ a))) a q) hent
            exact Gcongr _ _ (Gmul _ _ (Gmono (if s then 1 else -1) 0) hdet)
              (Eventually.of_forall fun t => by rw [hH]; simp only [Real.rpow_zero, mul_one])
          have ROWG : ∀ σ ρ s r, G (fun t => ((Matrix.of fun r c => Mg σ r c t) *ᵥ
              (fun c => H σ ρ s c t)) r) := by
            intro σ ρ s r
            have hMgG : ∀ σ r c, G (Mg σ r c) := by
              intro σ r c
              rcases r with i | k
              · by_cases h : (c : ℕ) < d
                · have : G (fun t => (A i ⟨c, h⟩).eval t) :=
                    (hG _).2 ⟨A i ⟨c, h⟩, Eventually.of_forall fun _ => rfl⟩
                  exact Gcongr _ _ this (Eventually.of_forall fun t => by rw [hMg_l, dif_pos h])
                · have hb : G (fun t => (b i).eval t) := (hG _).2 ⟨b i, Eventually.of_forall fun _ => rfl⟩
                  have := Gmul _ _ (Gmono (-1) 0) hb
                  exact Gcongr _ _ this (Eventually.of_forall fun t => by rw [hMg_l, dif_neg h]; simp)
              · exact Gcongr _ _ (Gmono (if c = k then -sg σ k else 0) 0)
                  (Eventually.of_forall fun t => by rw [hMg_r]; simp)
            have := Gsum (Fin (d+1)) (fun c t => Mg σ r c t * H σ ρ s c t)
              (fun c => Gmul _ _ (hMgG σ r c) (HG σ ρ s c))
            exact Gcongr _ _ this (Eventually.of_forall fun t => by simp [Matrix.mulVec, dotProduct])
          -- ===== dehomogenization and the orthant contradiction =====
          have DEHOM : ∀ Z : Fin (d+1) → ℝ → ℝ, (∀ c, G (Z c)) → (∀ᶠ t in atTop, 0 < Z (Fin.last d) t) →
              (∀ᶠ t in atTop, ∀ i, ∑ k : Fin d, (A i k).eval t * Z k.castSucc t ≤
                (b i).eval t * Z (Fin.last d) t) →
              ∃ y : Fin d → Puiseux, y ∈ kPolyhedron A b ∧
                ∀ k, ∀ᶠ t in atTop, (y k).eval t = Z k.castSucc t / Z (Fin.last d) t := by
            intro Z hZ hlast hrows
            have hex : ∀ k : Fin d, ∃ f : Puiseux, ∀ᶠ t in atTop,
                f.eval t = Z k.castSucc t / Z (Fin.last d) t := by
              intro k
              have h1 := Gmul _ _ (hZ k.castSucc) (Ginv _ (hZ (Fin.last d)))
              obtain ⟨f, hf⟩ := (hG _).1 h1
              exact ⟨f, hf.mono fun t ht => by rw [ht, div_eq_mul_inv]⟩
            choose y hy using hex
            refine ⟨y, ?_, hy⟩
            have hall : ∀ᶠ t in atTop, ∀ k, (y k).eval t = Z k.castSucc t / Z (Fin.last d) t :=
              eventually_all.2 hy
            show ∀ᶠ t in atTop, evalFun y t ∈ realPolyhedron A b t
            filter_upwards [hall, hlast, hrows] with t h1 h2 h3 i
            have h4 := h3 i
            have e : ∑ k, (A i k).eval t * evalFun y t k =
                (∑ k, (A i k).eval t * Z k.castSucc t) / Z (Fin.last d) t := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [evalFun, h1 k]
              ring
            rw [e, div_le_iff₀ h2]
            exact h4
          have NEG : ∀ σ (Hv H' : Fin (d+1) → ℝ → ℝ) (k : Fin d), (∀ c, G (Hv c)) → (∀ c, G (H' c)) →
              (∀ᶠ t in atTop, ∀ r, ((Matrix.of fun r c => Mg σ r c t) *ᵥ (fun c => Hv c t)) r ≤ 0) →
              (∀ᶠ t in atTop, ∀ r, ((Matrix.of fun r c => Mg σ r c t) *ᵥ (fun c => H' c t)) r ≤ 0) →
              (∀ᶠ t in atTop, 0 < H' (Fin.last d) t) → (∀ᶠ t in atTop, Hv k.castSucc t < 0) → False := by
            intro σ Hv H' k hHv hH' hcv hcH' hpos hneg
            have hφ : G (fun t => -Hv k.castSucc t) := by
              refine Gcongr _ _ (Gmul _ _ (Gmono (-1) 0) (hHv k.castSucc)) ?_
              refine Eventually.of_forall fun t => ?_
              simp [Real.rpow_zero]
            obtain ⟨N, hN⟩ := Gdom (fun t => -Hv k.castSucc t) (H' k.castSucc) hφ (hH' _)
              (hneg.mono fun t ht => by linarith)
            have hZ : ∀ c, G (fun t => t ^ N * Hv c t + H' c t) := by
              intro c
              refine Gadd _ _ (Gmul _ _ (Gcongr _ _ (Gmono 1 N) ?_) (hHv c)) (hH' c)
              exact Eventually.of_forall fun t => one_mul _
            have hcv' := hcv.mono fun t ht => (ROWS σ t _).1 ht
            have hcH'' := hcH'.mono fun t ht => (ROWS σ t _).1 ht
            have hZl : ∀ᶠ t in atTop, 0 < t ^ N * Hv (Fin.last d) t + H' (Fin.last d) t := by
              filter_upwards [hcv', hpos, eventually_gt_atTop 0] with t h1 h2 h3
              have h4 := h1.2 (Fin.last d)
              rw [hsg_last, one_mul] at h4
              have h5 : 0 ≤ t ^ N := Real.rpow_nonneg h3.le _
              have := mul_nonneg h5 h4
              linarith
            have hZr : ∀ᶠ t in atTop, ∀ i, ∑ k : Fin d, (A i k).eval t *
                ((fun c t => t ^ N * Hv c t + H' c t) k.castSucc t) ≤
                (b i).eval t * ((fun c t => t ^ N * Hv c t + H' c t) (Fin.last d) t) := by
              filter_upwards [hcv', hcH'', eventually_gt_atTop 0] with t h1 h2 h3 i
              have h5 : 0 ≤ t ^ N := Real.rpow_nonneg h3.le _
              have e : ∑ k : Fin d, (A i k).eval t * (t ^ N * Hv k.castSucc t + H' k.castSucc t) =
                  t ^ N * ∑ k : Fin d, (A i k).eval t * Hv k.castSucc t +
                    ∑ k : Fin d, (A i k).eval t * H' k.castSucc t := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => ?_
                ring
              rw [e]
              have := mul_le_mul_of_nonneg_left (h1.1 i) h5
              have := h2.1 i
              nlinarith
            obtain ⟨y, hy, hyev⟩ := DEHOM (fun c t => t ^ N * Hv c t + H' c t) hZ hZl hZr
            have hk := horthant y hy k
            obtain ⟨t, h1, h2, h3, h4, h5⟩ :=
              (hk.and ((hyev k).and (hZl.and (hN.and (eventually_gt_atTop (0:ℝ)))))).exists
            rw [h2] at h1
            have h6 : t ^ N * Hv k.castSucc t + H' k.castSucc t < 0 := by
              have : t ^ N * -Hv k.castSucc t = -(t ^ N * Hv k.castSucc t) := by ring
              linarith
            have := div_neg_of_neg_of_pos h6 h3
            linarith
          -- ===== the log estimates =====
          have LOGSUM : ∀ (J : Type) [Fintype J] (η t : ℝ), 1 < t → ∀ (γ : J → ℝ) (h : J → ℝ → ℝ),
              (∀ j, 0 ≤ γ j) → (∀ j, 0 < γ j → ∀ᶠ s in atTop, 0 ≤ h j s) → (∀ j, 0 < γ j → 0 ≤ h j t) →
              (∀ j, 0 < h j t → (∀ᶠ s in atTop, 0 < h j s) ∧ ∃ v : ℝ,
                Tendsto (fun s => Real.logb s (h j s)) atTop (nhds v) ∧ |Real.logb t (h j t) - v| ≤ η) →
              (∀ j, h j t = 0 → ∀ᶠ s in atTop, h j s = 0) →
              ((∑ j, γ j * h j t = 0) → ∀ᶠ s in atTop,
                  (∑ j, (if 0 < γ j then s ^ Real.logb t (γ j) else 0) * h j s) = 0) ∧
              (0 < ∑ j, γ j * h j t →
                (∀ᶠ s in atTop, 0 < ∑ j, (if 0 < γ j then s ^ Real.logb t (γ j) else 0) * h j s) ∧
                ∃ E : ℝ, Tendsto (fun s => Real.logb s
                    (∑ j, (if 0 < γ j then s ^ Real.logb t (γ j) else 0) * h j s)) atTop (nhds E) ∧
                  |Real.logb t (∑ j, γ j * h j t) - E| ≤ η + Real.logb t (Fintype.card J)) := by
            intro J _ η t ht γ h hγ hev ht0 hpos hzero
            classical
            have SQ : ∀ (u : ℝ), 1 < u → ∀ (a : J → ℝ) (P : Finset J) (hP : P.Nonempty),
                (∀ j ∈ P, 0 < a j) → (∀ j ∉ P, a j = 0) →
                0 < ∑ j, a j ∧
                P.sup' hP (fun j => Real.logb u (a j)) ≤ Real.logb u (∑ j, a j) ∧
                Real.logb u (∑ j, a j) ≤ P.sup' hP (fun j => Real.logb u (a j)) +
                  Real.logb u (Fintype.card J) := by
              intro u hu a P hP hpo hoff
              have hsum : ∑ j, a j = ∑ j ∈ P, a j :=
                (Finset.sum_subset (Finset.subset_univ P) (fun j _ hj => hoff j hj)).symm
              have hspos : 0 < ∑ j, a j := by
                rw [hsum]; exact Finset.sum_pos hpo hP
              refine ⟨hspos, ?_, ?_⟩
              · obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' hP (fun j => Real.logb u (a j))
                rw [heq]
                apply Real.logb_le_logb_of_le hu (hpo j hj)
                rw [hsum]
                exact Finset.single_le_sum (fun i hi => (hpo i hi).le) hj
              · set m := P.sup' hP (fun j => Real.logb u (a j)) with hm
                have hu0 : 0 < u := by linarith
                have hle : ∑ j, a j ≤ (Fintype.card J : ℝ) * u ^ m := by
                  rw [hsum]
                  calc ∑ j ∈ P, a j ≤ ∑ j ∈ P, u ^ m := by
                        apply Finset.sum_le_sum
                        intro j hj
                        rw [← Real.rpow_logb hu0 hu.ne' (hpo j hj)]
                        exact Real.rpow_le_rpow_of_exponent_le hu.le
                          (Finset.le_sup' (fun j => Real.logb u (a j)) hj)
                    _ = (P.card : ℝ) * u ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ (Fintype.card J : ℝ) * u ^ m := by
                        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hu0.le _)
                        exact_mod_cast Finset.card_le_univ P
                have hcard : (0 : ℝ) < Fintype.card J := by
                  obtain ⟨j, _⟩ := hP
                  exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
                calc Real.logb u (∑ j, a j) ≤ Real.logb u ((Fintype.card J : ℝ) * u ^ m) :=
                      Real.logb_le_logb_of_le hu hspos hle
                  _ = Real.logb u (Fintype.card J) + m := by
                      rw [Real.logb_mul hcard.ne' (Real.rpow_pos_of_pos hu0 m).ne',
                        Real.logb_rpow hu0 hu.ne']
                  _ = m + Real.logb u (Fintype.card J) := by ring
            have hterm_nn : ∀ j, 0 ≤ γ j * h j t := by
              intro j
              rcases (hγ j).lt_or_eq with hg | hg
              · exact mul_nonneg hg.le (ht0 j hg)
              · rw [← hg]; simp
            have KEY : ∀ j, γ j * h j t = 0 → ∀ᶠ s in atTop,
                (if 0 < γ j then s ^ Real.logb t (γ j) else 0) * h j s = 0 := by
              intro j hj
              by_cases hg : 0 < γ j
              · have : h j t = 0 := by
                  rcases mul_eq_zero.1 hj with h1 | h1
                  · exact absurd h1 hg.ne'
                  · exact h1
                filter_upwards [hzero j this] with s hs
                rw [hs, mul_zero]
              · exact Eventually.of_forall (fun s => by rw [if_neg hg, zero_mul])
            refine ⟨fun hS => ?_, fun hS => ?_⟩
            · have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn j)).1 hS
              have : ∀ᶠ s in atTop, ∀ j,
                  (if 0 < γ j then s ^ Real.logb t (γ j) else 0) * h j s = 0 :=
                eventually_all.2 (fun j => KEY j (hall j (Finset.mem_univ j)))
              filter_upwards [this] with s hs
              exact Finset.sum_eq_zero (fun j _ => hs j)
            · set P := Finset.univ.filter (fun j => 0 < γ j * h j t) with hPdef
              have hmemP : ∀ j, j ∈ P ↔ 0 < γ j * h j t := by
                intro j; simp [hPdef]
              have hoffP : ∀ j ∉ P, γ j * h j t = 0 := by
                intro j hj
                rw [hmemP] at hj
                exact le_antisymm (not_lt.1 hj) (hterm_nn j)
              have hP : P.Nonempty := by
                by_contra hne
                have : ∑ j, γ j * h j t = 0 := by
                  apply Finset.sum_eq_zero
                  intro j _
                  exact hoffP j (fun hj => hne ⟨j, hj⟩)
                linarith
              have hPg : ∀ j ∈ P, 0 < γ j ∧ 0 < h j t := by
                intro j hj
                have h1 := (hmemP j).1 hj
                have hg : 0 < γ j := by
                  rcases (hγ j).lt_or_eq with hg | hg
                  · exact hg
                  · rw [← hg, zero_mul] at h1; exact absurd h1 (lt_irrefl _)
                exact ⟨hg, pos_of_mul_pos_right h1 hg.le⟩
              have hv : ∀ j, ∃ v : ℝ, j ∈ P → ((∀ᶠ s in atTop, 0 < h j s) ∧
                  Tendsto (fun s => Real.logb s (h j s)) atTop (nhds v) ∧
                    |Real.logb t (h j t) - v| ≤ η) := by
                intro j
                by_cases hj : j ∈ P
                · obtain ⟨h1, v, h2, h3⟩ := hpos j (hPg j hj).2
                  exact ⟨v, fun _ => ⟨h1, h2, h3⟩⟩
                · exact ⟨0, fun h => absurd h hj⟩
              choose v hv using hv
              set e : J → ℝ := fun j => Real.logb t (γ j) + v j with he
              have hev_all : ∀ᶠ s in atTop, 1 < s ∧ ∀ j,
                  (j ∈ P → 0 < (if 0 < γ j then s ^ Real.logb t (γ j) else 0) * h j s) ∧
                  (j ∉ P → (if 0 < γ j then s ^ Real.logb t (γ j) else 0) * h j s = 0) := by
                refine (eventually_gt_atTop 1).and (eventually_all.2 fun j => ?_)
                by_cases hj : j ∈ P
                · filter_upwards [(hv j hj).1, eventually_gt_atTop 0] with s hs hs0
                  refine ⟨fun _ => ?_, fun h => absurd hj h⟩
                  rw [if_pos (hPg j hj).1]
                  exact mul_pos (Real.rpow_pos_of_pos hs0 _) hs
                · filter_upwards [KEY j (hoffP j hj)] with s hs
                  exact ⟨fun h => absurd h hj, fun _ => hs⟩
              have hlim : ∀ j ∈ P, Tendsto (fun s => Real.logb s
                  ((if 0 < γ j then s ^ Real.logb t (γ j) else 0) * h j s)) atTop (nhds (e j)) := by
                intro j hj
                have := ((hv j hj).2.1).const_add (Real.logb t (γ j))
                apply this.congr'
                filter_upwards [(hv j hj).1, eventually_gt_atTop 1] with s hs hs1
                rw [if_pos (hPg j hj).1, Real.logb_mul (Real.rpow_pos_of_pos (by linarith) _).ne' hs.ne',
                  Real.logb_rpow (by linarith) hs1.ne']
              refine ⟨?_, P.sup' hP e, ?_, ?_⟩
              · filter_upwards [hev_all] with s hs
                exact (SQ s hs.1 _ P hP (fun j hj => (hs.2 j).1 hj) (fun j hj => (hs.2 j).2 hj)).1
              · have hcardlim : Tendsto (fun s : ℝ => Real.logb s (Fintype.card J)) atTop (nhds 0) := by
                  have : Tendsto (fun s : ℝ => Real.log (Fintype.card J) * (Real.log s)⁻¹) atTop
                      (nhds (Real.log (Fintype.card J) * 0)) :=
                    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul _
                  rw [mul_zero] at this
                  refine this.congr' (Eventually.of_forall fun s => ?_)
                  simp [Real.logb, div_eq_mul_inv]
                have hsup := Filter.Tendsto.finset_sup'_nhds_apply hP hlim
                have hsup2 := hsup.add hcardlim
                rw [add_zero] at hsup2
                refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsup hsup2 ?_ ?_
                · filter_upwards [hev_all] with s hs
                  exact (SQ s hs.1 _ P hP (fun j hj => (hs.2 j).1 hj) (fun j hj => (hs.2 j).2 hj)).2.1
                · filter_upwards [hev_all] with s hs
                  exact (SQ s hs.1 _ P hP (fun j hj => (hs.2 j).1 hj) (fun j hj => (hs.2 j).2 hj)).2.2
              · obtain ⟨hSpos, hlo, hhi⟩ := SQ t ht (fun j => γ j * h j t) P hP
                  (fun j hj => (hmemP j).1 hj) hoffP
                have hcard0 : 0 ≤ Real.logb t (Fintype.card J) := by
                  apply Real.logb_nonneg ht
                  obtain ⟨j, _⟩ := hP
                  exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
                have hclose : ∀ j ∈ P, |Real.logb t (γ j * h j t) - e j| ≤ η := by
                  intro j hj
                  rw [Real.logb_mul (hPg j hj).1.ne' (hPg j hj).2.ne', he]
                  have := (hv j hj).2.2
                  convert this using 2; ring
                have hA : P.sup' hP (fun j => Real.logb t (γ j * h j t)) ≤ P.sup' hP e + η := by
                  apply Finset.sup'_le
                  intro j hj
                  have h1 := (abs_le.1 (hclose j hj)).2
                  have h2 := Finset.le_sup' e hj
                  linarith
                have hB : P.sup' hP e ≤ P.sup' hP (fun j => Real.logb t (γ j * h j t)) + η := by
                  apply Finset.sup'_le
                  intro j hj
                  have h1 := (abs_le.1 (hclose j hj)).1
                  have h2 := Finset.le_sup' (fun j => Real.logb t (γ j * h j t)) hj
                  linarith
                try simp only at hlo hhi
                rw [abs_le]; constructor <;> linarith
          have DH : ∀ (L V : Fin d → WithBot ℝ) (δ : ℝ), 0 ≤ δ →
              (∀ k, (L k = ⊥ ∧ V k = ⊥) ∨ ∃ a c : ℝ, L k = (a : WithBot ℝ) ∧ V k = (c : WithBot ℝ) ∧
                |a - c| ≤ δ) →
              dHilbert L V ≤ (((2 * δ : ℝ)) : EReal) := by
            intro L V δ hδ hk
            have hf : ∀ (X Y : Fin d → WithBot ℝ), (∀ k, (X k = ⊥ ∧ Y k = ⊥) ∨ ∃ a c : ℝ,
                X k = (a : WithBot ℝ) ∧ Y k = (c : WithBot ℝ) ∧ |a - c| ≤ δ) →
                funk X Y ≤ (δ : EReal) := by
              intro X Y h
              unfold funk
              refine max_le (by exact_mod_cast hδ) (Finset.sup_le fun k _ => ?_)
              rcases h k with ⟨h1, h2⟩ | ⟨a, c, h1, h2, h3⟩
              · rw [h1, h2]; exact bot_le
              · rw [h1, h2]
                show ((c - a : ℝ) : EReal) ≤ (δ : EReal)
                exact_mod_cast (le_trans (le_abs_self _) (by rw [abs_sub_comm]; exact h3))
            have h1 := hf L V hk
            have h2 := hf V L (fun k => by
              rcases hk k with ⟨h1, h2⟩ | ⟨a, c, h1, h2, h3⟩
              · exact Or.inl ⟨h2, h1⟩
              · exact Or.inr ⟨c, a, h2, h1, by rw [abs_sub_comm]; exact h3⟩)
            unfold dHilbert
            calc funk L V + funk V L ≤ (δ : EReal) + (δ : EReal) := add_le_add h1 h2
              _ = (((2 * δ : ℝ)) : EReal) := by rw [← EReal.coe_add]; ring_nf
          have APPROX : ∀ (J : Type) [Fintype J] (η t : ℝ), 1 < t → 0 ≤ η →
              ∀ (γ : J → ℝ) (Hj : J → Fin (d+1) → ℝ → ℝ) (x : Fin d → ℝ),
              (∀ j c, G (Hj j c)) → (∀ j, 0 ≤ γ j) →
              (∀ j, 0 < γ j → ∀ᶠ s in atTop, (∀ i, ∑ k : Fin d, (A i k).eval s * Hj j k.castSucc s ≤
                  (b i).eval s * Hj j (Fin.last d) s) ∧ ∀ c, 0 ≤ Hj j c s) →
              (∀ j c, 0 < γ j → 0 ≤ Hj j c t) →
              (∀ j c, 0 < Hj j c t → (∀ᶠ s in atTop, 0 < Hj j c s) ∧ ∃ v : ℝ,
                Tendsto (fun s => Real.logb s (Hj j c s)) atTop (nhds v) ∧
                  |Real.logb t (Hj j c t) - v| ≤ η) →
              (∀ j c, Hj j c t = 0 → ∀ᶠ s in atTop, Hj j c s = 0) →
              (∀ k, x k = ∑ j, γ j * Hj j k.castSucc t) → (1 = ∑ j, γ j * Hj j (Fin.last d) t) →
              ∃ y ∈ kPolyhedron A b, dHilbert (logtVec t x) (valVec y) ≤
                (((4 * (η + Real.logb t (Fintype.card J))) : ℝ) : EReal) := by
            intro J _ η t ht hη γ Hj x hHG hγ hrows hnn hposH hzeroH hx h1
            obtain ⟨Z, hZ⟩ : ∃ Z : Fin (d+1) → ℝ → ℝ, ∀ c s, Z c s =
                ∑ j, (if 0 < γ j then s ^ Real.logb t (γ j) else 0) * Hj j c s := ⟨_, fun _ _ => rfl⟩
            have hcoefG : ∀ j, G (fun s : ℝ => if 0 < γ j then s ^ Real.logb t (γ j) else 0) := by
              intro j
              by_cases hj : 0 < γ j
              · simp only [hj, if_true]
                exact Gcongr _ _ (Gmono 1 (Real.logb t (γ j))) (Eventually.of_forall fun s => one_mul _)
              · simp only [hj, if_false]
                exact Gcongr _ _ (Gmono 0 0) (Eventually.of_forall fun s => zero_mul _)
            have hZG : ∀ c, G (Z c) := by
              intro c
              refine Gcongr _ _ (Gsum J (fun j s => (if 0 < γ j then s ^ Real.logb t (γ j) else 0) *
                Hj j c s) (fun j => Gmul _ _ (hcoefG j) (hHG j c))) (Eventually.of_forall fun s => ?_)
              rw [hZ]
            have hev1 : ∀ c : Fin (d+1), ∀ j, 0 < γ j → ∀ᶠ s in atTop, 0 ≤ Hj j c s :=
              fun c j hj => (hrows j hj).mono fun s hs => hs.2 c
            have hS1 : 0 < ∑ j, γ j * Hj j (Fin.last d) t := by rw [← h1]; exact one_pos
            have L1 := (LOGSUM J η t ht γ (fun j => Hj j (Fin.last d)) hγ (hev1 _)
              (fun j hj => hnn j _ hj) (fun j => hposH j _) (fun j => hzeroH j _)).2
            beta_reduce at L1
            obtain ⟨hZlpos, El, hEl, hElb⟩ := L1 hS1
            rw [← h1, Real.logb_one, zero_sub, abs_neg] at hElb
            have hZpos : ∀ᶠ s in atTop, 0 < Z (Fin.last d) s := by
              filter_upwards [hZlpos] with s hs; rw [hZ]; exact hs
            have hall : ∀ᶠ s in atTop, ∀ j, 0 < γ j → ((∀ i, ∑ k : Fin d, (A i k).eval s *
                Hj j k.castSucc s ≤ (b i).eval s * Hj j (Fin.last d) s) ∧ ∀ c, 0 ≤ Hj j c s) := by
              refine Filter.eventually_all.2 fun j => ?_
              by_cases hj : 0 < γ j
              · exact (hrows j hj).mono fun s hs _ => hs
              · exact Eventually.of_forall fun s h => absurd h hj
            have hrowZ : ∀ᶠ s in atTop, ∀ i, ∑ k : Fin d, (A i k).eval s * Z k.castSucc s ≤
                (b i).eval s * Z (Fin.last d) s := by
              filter_upwards [hall, eventually_gt_atTop 0] with s hs hs0 i
              simp only [hZ, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hj : 0 < γ j
              · simp only [hj, if_true]
                have hc : 0 ≤ s ^ Real.logb t (γ j) := Real.rpow_nonneg hs0.le _
                have hr := (hs j hj).1 i
                have e : ∑ k : Fin d, (A i k).eval s * (s ^ Real.logb t (γ j) * Hj j k.castSucc s) =
                    s ^ Real.logb t (γ j) * ∑ k : Fin d, (A i k).eval s * Hj j k.castSucc s := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
                rw [e]
                nlinarith [mul_le_mul_of_nonneg_left hr hc]
              · simp [hj]
            obtain ⟨y, hy, hyev⟩ := DEHOM Z hZG hZpos hrowZ
            have hLnn : 0 ≤ η + Real.logb t (Fintype.card J) := le_trans (abs_nonneg _) hElb
            have hk : ∀ k, (logtVec t x k = ⊥ ∧ valVec y k = ⊥) ∨ ∃ a c : ℝ,
                logtVec t x k = (a : WithBot ℝ) ∧ valVec y k = (c : WithBot ℝ) ∧
                |a - c| ≤ 2 * (η + Real.logb t (Fintype.card J)) := by
              intro k
              have Lk := LOGSUM J η t ht γ (fun j => Hj j k.castSucc) hγ (hev1 _)
                (fun j hj => hnn j _ hj) (fun j => hposH j _) (fun j => hzeroH j _)
              beta_reduce at Lk
              have hSk : 0 ≤ ∑ j, γ j * Hj j k.castSucc t := by
                refine Finset.sum_nonneg fun j _ => ?_
                by_cases hj : 0 < γ j
                · exact mul_nonneg hj.le (hnn j _ hj)
                · rw [le_antisymm (not_lt.1 hj) (hγ j), zero_mul]
              rcases hSk.eq_or_lt with h0 | h0
              · left
                have hZk := Lk.1 h0.symm
                constructor
                · unfold logtVec logt; rw [hx k, ← h0]; simp
                · apply Pval_zero
                  filter_upwards [hyev k, hZk] with s h2 h3
                  rw [h2, hZ, h3, zero_div]
              · right
                obtain ⟨hZkpos, Ek, hEk, hEkb⟩ := Lk.2 h0
                have hyp : ∀ᶠ s in atTop, 0 < (y k).eval s := by
                  filter_upwards [hyev k, hZkpos, hZpos] with s h2 h3 h4
                  rw [h2, hZ]; exact div_pos h3 h4
                obtain ⟨v, hv, hvlim⟩ := Pval_pos (y k) hyp
                have hlim2 : Tendsto (fun s => Real.logb s ((y k).eval s)) atTop (nhds (Ek - El)) := by
                  refine (hEk.sub hEl).congr' ?_
                  filter_upwards [hyev k, hZkpos, hZpos] with s h2 h3 h4
                  rw [h2, Real.logb_div (by rw [hZ]; exact h3.ne') h4.ne', hZ, hZ]
                have hvE : v = Ek - El := tendsto_nhds_unique hvlim hlim2
                refine ⟨Real.logb t (x k), v, ?_, hv, ?_⟩
                · unfold logtVec logt; rw [if_pos (by rw [hx k]; exact h0)]
                · rw [hvE, hx k]
                  rw [abs_le] at hEkb hElb ⊢
                  constructor <;> linarith [hEkb.1, hEkb.2, hElb.1, hElb.2]
            have := DH (logtVec t x) (valVec y) (2 * (η + Real.logb t (Fintype.card J)))
              (by linarith) hk
            refine ⟨y, hy, le_trans this (le_of_eq ?_)⟩
            congr 1; ring
          -- ===== assembly =====
          have FRZ : ∀ P : ℝ → Prop, ((∀ᶠ t in atTop, P t) ∨ (∀ᶠ t in atTop, ¬ P t)) →
              ∀ᶠ t in atTop, (P t → ∀ᶠ t' in atTop, P t') := by
            intro P h
            rcases h with h | h
            · exact Eventually.of_forall (fun _ _ => h)
            · exact h.mono (fun t ht hp => absurd hp ht)
          have INCd : ∀ σ ρ s, (∀ᶠ t in atTop, ∀ r, ((Matrix.of fun r c => Mg σ r c t) *ᵥ
                (fun c => H σ ρ s c t)) r ≤ 0) ∨
              (∀ᶠ t in atTop, ¬ ∀ r, ((Matrix.of fun r c => Mg σ r c t) *ᵥ
                (fun c => H σ ρ s c t)) r ≤ 0) := by
            intro σ ρ s
            by_cases hall : ∀ r, ∀ᶠ t in atTop, ((Matrix.of fun r c => Mg σ r c t) *ᵥ
                (fun c => H σ ρ s c t)) r ≤ 0
            · left; exact eventually_all.2 hall
            · right
              obtain ⟨r, hr⟩ := not_forall.1 hall
              rcases Gtri _ (ROWG σ ρ s r) with h | h | h
              · exact h.mono fun t ht hc => (not_le.2 ht) (hc r)
              · exact absurd (h.mono fun t ht => ht.le) hr
              · exact absurd (h.mono fun t ht => ht.le) hr
          have FROZEN : ∀ᶠ t in atTop, ∀ σ ρ s,
              ((∀ r, ((Matrix.of fun r c => Mg σ r c t) *ᵥ (fun c => H σ ρ s c t)) r ≤ 0) →
                ∀ᶠ t' in atTop, ∀ r, ((Matrix.of fun r c => Mg σ r c t') *ᵥ
                  (fun c => H σ ρ s c t')) r ≤ 0) ∧
              ∀ c, (0 < H σ ρ s c t → ∀ᶠ t' in atTop, 0 < H σ ρ s c t') ∧
                (H σ ρ s c t = 0 → ∀ᶠ t' in atTop, H σ ρ s c t' = 0) ∧
                (H σ ρ s c t < 0 → ∀ᶠ t' in atTop, H σ ρ s c t' < 0) := by
            refine eventually_all.2 fun σ => eventually_all.2 fun ρ => eventually_all.2 fun s => ?_
            refine (FRZ _ (INCd σ ρ s)).and (eventually_all.2 fun c => ?_)
            rcases Gtri _ (HG σ ρ s c) with h | h | h
            · filter_upwards [h] with t ht
              exact ⟨fun _ => h, fun h0 => absurd h0 ht.ne', fun h0 => absurd h0 (not_lt.2 ht.le)⟩
            · filter_upwards [h] with t ht
              exact ⟨fun h0 => absurd ht h0.ne', fun _ => h, fun h0 => absurd ht h0.ne⟩
            · filter_upwards [h] with t ht
              exact ⟨fun h0 => absurd h0 (not_lt.2 ht.le), fun h0 => absurd h0 ht.ne, fun _ => h⟩
          have DEC : ∀ σ t (z : Fin (d+1) → ℝ), (∀ r, ((Matrix.of fun r c => Mg σ r c t) *ᵥ z) r ≤ 0) →
              ∃ γ : (Fin d → (Fin p ⊕ Fin (d+1))) × Bool → ℝ, (∀ j, 0 ≤ γ j) ∧
                (∀ j, 0 < γ j → ∀ r, ((Matrix.of fun r c => Mg σ r c t) *ᵥ
                  (fun c => H σ j.1 j.2 c t)) r ≤ 0) ∧
                ∀ c, z c = ∑ j, γ j * H σ j.1 j.2 c t := by
            intro σ t z hz
            obtain ⟨β, hβC, hβz⟩ := RG (Fin p ⊕ Fin (d+1)) d (Matrix.of fun r c => Mg σ r c t)
              (PTD σ t) z hz
            refine ⟨fun j => if j.2 then max (β j.1) 0 else max (-β j.1) 0, fun j => ?_, fun j hj r => ?_,
              fun c => ?_⟩
            · dsimp only; split_ifs <;> exact le_max_right _ _
            · obtain ⟨ρ, s⟩ := j
              have hr := hβC ρ r
              rw [Matrix.mulVec_smul] at hr
              have hHf : (fun c => H σ ρ s c t) = (if s then (1:ℝ) else -1) • (fun k => (Matrix.of
                  (Matrix.vecCons (Pi.single k (1:ℝ)) (fun a => (Matrix.of fun r c => Mg σ r c t) (ρ a)))).det) := by
                funext c; rw [hH]; rfl
              rw [hHf, Matrix.mulVec_smul]
              simp only [Pi.smul_apply, smul_eq_mul] at hr ⊢
              cases s
              · simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢
                have : β ρ < 0 := by
                  by_contra hh; push_neg at hh; simp [max_eq_right (by linarith : -β ρ ≤ 0)] at hj
                nlinarith
              · simp only [↓reduceIte] at hj ⊢
                have : 0 < β ρ := by
                  by_contra hh; push_neg at hh; simp [max_eq_right hh] at hj
                nlinarith
            · have hc := congrFun hβz c
              rw [hc, Finset.sum_apply, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun ρ _ => ?_
              rw [Fintype.sum_bool, hH, hH]
              simp only [Pi.smul_apply, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
              have := max_zero_sub_eq_self (β ρ)
              linear_combination (-(Matrix.of (Matrix.vecCons (Pi.single c (1:ℝ))
                (fun a => (Matrix.of fun r c => Mg σ r c t) (ρ a)))).det) * this
          have LOGU : ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop, ∀ σ ρ s c, 0 < H σ ρ s c t →
              ∃ v : ℝ, Tendsto (fun t' => Real.logb t' (H σ ρ s c t')) atTop (nhds v) ∧
                |Real.logb t (H σ ρ s c t) - v| ≤ η := by
            intro η hη
            refine eventually_all.2 fun σ => eventually_all.2 fun ρ => eventually_all.2 fun s =>
              eventually_all.2 fun c => ?_
            rcases Gtri _ (HG σ ρ s c) with h | h | h
            · obtain ⟨v, hv⟩ := Glog _ (HG σ ρ s c) h
              filter_upwards [hv.eventually (Metric.closedBall_mem_nhds v hη)] with t ht _
              exact ⟨v, hv, by simpa [Metric.mem_closedBall, Real.dist_eq] using ht⟩
            · filter_upwards [h] with t ht hp; exact absurd ht hp.ne'
            · filter_upwards [h] with t ht hp; exact absurd hp (not_lt.2 ht.le)
          have hpos : ∀ᶠ t in atTop, ∀ x ∈ realPolyhedron A b t, ∀ i, 0 ≤ x i := by
            filter_upwards [FROZEN] with t hF
            intro x hx k
            by_contra hneg
            push_neg at hneg
            let σ : Fin d → Bool := fun k => decide (0 ≤ x k)
            let z : Fin (d+1) → ℝ := Fin.snoc x 1
            have hzC : ∀ r, ((Matrix.of fun r c => Mg σ r c t) *ᵥ z) r ≤ 0 := by
              rw [ROWS]
              refine ⟨fun i => ?_, fun c => ?_⟩
              · simpa [z] using hx i
              · refine Fin.lastCases ?_ (fun j => ?_) c
                · simp [z, hsg_last]
                · rw [hsg_cs]
                  by_cases h : 0 ≤ x j
                  · simp [z, σ, h]
                  · simp [z, σ, h]; linarith
            obtain ⟨γ, hγ0, hγC, hγz⟩ := DEC σ t z hzC
            have h1 : ∑ j, γ j * H σ j.1 j.2 k.castSucc t < ∑ j : (Fin d → (Fin p ⊕ Fin (d+1))) × Bool, (0:ℝ) := by
              rw [← hγz]; simpa [z] using hneg
            obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt h1
            have h2 : ∑ j : (Fin d → (Fin p ⊕ Fin (d+1))) × Bool, (0:ℝ) < ∑ j, γ j * H σ j.1 j.2 (Fin.last d) t := by
              rw [← hγz]; simp [z]
            obtain ⟨j', -, hj'⟩ := Finset.exists_lt_of_sum_lt h2
            have hγj : 0 < γ j := by
              rcases (hγ0 j).lt_or_eq with h | h
              · exact h
              · rw [← h] at hj; simp at hj
            have hHj : H σ j.1 j.2 k.castSucc t < 0 := by
              by_contra hh; push_neg at hh; nlinarith [hγ0 j]
            have hγj' : 0 < γ j' := by
              rcases (hγ0 j').lt_or_eq with h | h
              · exact h
              · rw [← h] at hj'; simp at hj'
            have hHj' : 0 < H σ j'.1 j'.2 (Fin.last d) t := by
              by_contra hh; push_neg at hh; nlinarith [hγ0 j']
            exact NEG σ (fun c => H σ j.1 j.2 c) (fun c => H σ j'.1 j'.2 c) k
              (fun c => HG _ _ _ c) (fun c => HG _ _ _ c)
              ((hF σ j.1 j.2).1 (hγC j hγj)) ((hF σ j'.1 j'.2).1 (hγC j' hγj'))
              (((hF σ j'.1 j'.2).2 (Fin.last d)).1 hHj') (((hF σ j.1 j.2).2 k.castSucc).2.2 hHj)
          have happrox : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ x ∈ realPolyhedron A b t,
              ∃ y ∈ kPolyhedron A b, dHilbert (logtVec t x) (valVec y) ≤ (ε : EReal) := by
            intro ε hε
            have hcard : ∀ᶠ t in atTop,
                Real.logb t (Fintype.card ((Fin d → (Fin p ⊕ Fin (d+1))) × Bool)) ≤ ε / 8 := by
              have hT : Tendsto (fun t => Real.log (Fintype.card ((Fin d → (Fin p ⊕ Fin (d+1))) × Bool))
                  / Real.log t) atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
              filter_upwards [hT.eventually (eventually_le_nhds (by positivity : (0:ℝ) < ε / 8))]
                with t ht
              exact ht
            have hsg1 : ∀ c, sg (fun _ => true) c = 1 := by
              intro c
              refine Fin.lastCases ?_ (fun j => ?_) c
              · exact hsg_last _
              · rw [hsg_cs]; rfl
            filter_upwards [hpos, FROZEN, LOGU (ε/8) (by positivity), hcard, eventually_gt_atTop 1]
              with t hP hF hL hc ht1
            intro x hx
            let σ : Fin d → Bool := fun _ => true
            let z : Fin (d+1) → ℝ := Fin.snoc x 1
            have hzC : ∀ r, ((Matrix.of fun r c => Mg σ r c t) *ᵥ z) r ≤ 0 := by
              rw [ROWS]
              refine ⟨fun i => ?_, fun c => ?_⟩
              · simpa [z] using hx i
              · rw [hsg1]
                refine Fin.lastCases ?_ (fun j => ?_) c
                · simp [z]
                · simpa [z] using hP x hx j
            obtain ⟨γ, hγ0, hγC, hγz⟩ := DEC σ t z hzC
            obtain ⟨y, hy, hdist⟩ := APPROX _ (ε/8) t ht1 (by positivity) γ
              (fun j c => H σ j.1 j.2 c) x (fun j c => HG _ _ _ c) hγ0
              (fun j hj => by
                filter_upwards [(hF σ j.1 j.2).1 (hγC j hj)] with s hs
                have := (ROWS σ s _).1 hs
                exact ⟨this.1, fun c => by
                  have h := this.2 c
                  rwa [show sg σ c = 1 from hsg1 c, one_mul] at h⟩)
              (fun j c hj => by
                have h := ((ROWS σ t _).1 (hγC j hj)).2 c
                rwa [show sg σ c = 1 from hsg1 c, one_mul] at h)
              (fun j c hj => ⟨((hF σ j.1 j.2).2 c).1 hj, hL σ j.1 j.2 c hj⟩)
              (fun j c hj => ((hF σ j.1 j.2).2 c).2.1 hj)
              (fun k => by rw [← hγz]; simp [z])
              (by rw [← hγz]; simp [z])
            refine ⟨y, hy, hdist.trans ?_⟩
            have : 4 * (ε / 8 + Real.logb t (Fintype.card ((Fin d → (Fin p ⊕ Fin (d+1))) × Bool))) ≤ ε := by
              linarith
            exact_mod_cast this
          have hred : ∀ (X Y : Set (Fin d → WithBot ℝ)) (ε : ℝ), 0 < ε →
              (∀ x ∈ X, ∃ y ∈ Y, dHilbert x y ≤ (ε : EReal)) →
              hausdorffH X Y ≤ (ε : EReal) := by
            intro X Y ε hε h
            unfold hausdorffH directedDistance
            refine max_le (by exact_mod_cast hε.le) ?_
            refine iSup₂_le fun x hx => ?_
            obtain ⟨y, hy, hxy⟩ := h x hx
            exact (iInf₂_le y hy).trans hxy
          refine ⟨hpos, fun ε hε => ?_⟩
          filter_upwards [happrox ε hε] with t ht
          refine hred _ _ ε hε ?_
          rintro _ ⟨x, hx, rfl⟩
          obtain ⟨y, hy, hxy⟩ := ht x hx
          exact ⟨valVec y, ⟨y, hy, rfl⟩, hxy⟩
