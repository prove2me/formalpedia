-- Prove2me | solution 1 for DoubleAuctionEff.Repeated.Supplement.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:42.309943+00:00
-- url     : https://prove2.me/submissions/1ffbab18-1209-49cb-b3a9-bcbe76a4159d

import Mathlib
import Definitions.hex_ba.hex_99.Def_DoubleAuctionEff_Repeated_Model

open DoubleAuctionEff
open DoubleAuctionEff.Repeated

theorem solution {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    (u : I → (J → ℝ) → EReal) (g : J → ℝ) (x0 : I → J → ℝ)
    (h1 : ∀ i, Assumption1 (u i) g) (h3 : Assumption3 u) :
    ∃ xbar : I → J → ℝ, SolvesP u g x0 xbar := by
      classical
      rcases isEmpty_or_nonempty I with hI | hI
      · exact ⟨0, by simp, fun y _ => by simp⟩
      obtain ⟨i0⟩ := hI
      have hD0 : ∀ i, (0 : EReal) ≤ indiffPrice (u i) g (x0 i) 0 := by
        intro i
        exact le_iSup₂_of_le (0:ℝ) (by simp) (by simp)
      by_cases hbot : ∃ i, u i (x0 i) = ⊥
      · obtain ⟨j, hj⟩ := hbot
        refine ⟨0, by simp, fun y _ => ?_⟩
        have htop : indiffPrice (u j) g (x0 j) 0 = ⊤ := by
          unfold indiffPrice
          rw [hj]
          simp only [bot_le, iSup_pos]
          refine iSup_eq_top.mpr fun b hb => ?_
          obtain ⟨r, hr, -⟩ := EReal.lt_iff_exists_real_btwn.mp hb
          exact ⟨r, hr⟩
        have : ∑ i, indiffPrice (u i) g (x0 i) ((0 : I → J → ℝ) i) = ⊤ := by
          simp only [Pi.zero_apply]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), htop]
          apply EReal.top_add_of_ne_bot
          exact ne_bot_of_le_ne_bot (by simp) (Finset.sum_nonneg fun i _ => hD0 i)
        rw [this]; exact le_top
      push_neg at hbot
      have hmono : ∀ i x, ⊥ < u i x → ∀ r : ℝ, 0 < r → u i x < u i (x + r • g) :=
        fun i x hx r hr => (h1 i).2.2 x hx r hr
      have hmono' : ∀ i x, ⊥ < u i x → ∀ r : ℝ, 0 ≤ r → u i x ≤ u i (x + r • g) := by
        intro i x hx r hr
        rcases hr.eq_or_lt with h | h
        · simp [← h]
        · exact (hmono i x hx r h).le
      have hntop : ∀ i x, ⊥ < u i x → u i x ≠ ⊤ := fun i x hx =>
        (hmono i x hx 1 one_pos).ne_top
      replace hbot : ∀ i, ⊥ < u i (x0 i) := fun i => bot_lt_iff_ne_bot.mpr (hbot i)
      -- recession lemma
      have hrec : ∀ i (e : J → ℝ), (∀ l : ℝ, 0 ≤ l → u i (x0 i) ≤ u i (x0 i + l • e)) →
          IsRecessionDir (u i) e := by
        intro i e he x hx α hα
        obtain ⟨a, ha⟩ : ∃ a : ℝ, u i (x0 i) = a :=
          ⟨(u i (x0 i)).toReal, (EReal.coe_toReal (hntop i _ (hbot i)) (hbot i).ne').symm⟩
        obtain ⟨b, hb⟩ : ∃ b : ℝ, u i x = b :=
          ⟨(u i x).toReal, (EReal.coe_toReal (hntop i _ hx) hx.ne').symm⟩
        by_contra hcon
        push Not at hcon
        rw [hb] at hcon
        obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
        have husc := (h1 i).1 (x + α • e) c hc1
        have ht1 : Filter.Tendsto (fun t : ℝ => x + α • e + t • (x0 i - x))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (x + α • e)) := by
          have : Filter.Tendsto (fun t : ℝ => x + α • e + t • (x0 i - x)) (nhds 0)
              (nhds (x + α • e + (0:ℝ) • (x0 i - x))) :=
            ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0)
          simp only [zero_smul, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        have ht2 : Filter.Tendsto (fun t : ℝ => (1 - t) * b + t * a)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds b) := by
          have : Filter.Tendsto (fun t : ℝ => (1 - t) * b + t * a) (nhds 0)
              (nhds ((1 - 0) * b + 0 * a)) := by
            exact ((Continuous.tendsto (by fun_prop) 0))
          simp only [sub_zero, one_mul, zero_mul, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        have hcb : c < b := by exact_mod_cast hc2
        have e3 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
        have e4 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t < 1 :=
          nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))
        have hev := (ht1.eventually husc).and ((ht2.eventually (lt_mem_nhds hcb)).and (e3.and e4))
        obtain ⟨t, hut, hct, ht0, ht1'⟩ := hev.exists
        have hP1 : ((x, b) : (J → ℝ) × ℝ) ∈ {q : (J → ℝ) × ℝ | ((q.2 : ℝ) : EReal) ≤ u i q.1} := by
          simp [hb]
        have hP2 : ((x0 i + (α / t) • e, a) : (J → ℝ) × ℝ) ∈
            {q : (J → ℝ) × ℝ | ((q.2 : ℝ) : EReal) ≤ u i q.1} := by
          simp only [Set.mem_setOf_eq]
          rw [← ha]; exact he _ (div_nonneg hα.le ht0.le)
        have hmem := (h1 i).2.1 hP1 hP2 (sub_nonneg.mpr ht1'.le) ht0.le (by ring)
        simp only [Set.mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmem
        have heq : (1 - t) • x + t • (x0 i + (α / t) • e) = x + α • e + t • (x0 i - x) := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
          field_simp
          ring
        rw [heq] at hmem
        have : ((c : ℝ) : EReal) < u i (x + α • e + t • (x0 i - x)) :=
          lt_of_lt_of_le (by exact_mod_cast hct) hmem
        exact absurd (this.trans hut) (lt_irrefl _)
      set K : Set ((I → J → ℝ) × ℝ) := {p | ∑ i, p.1 i + p.2 • g = ∑ i, x0 i ∧
        (∀ i, u i (x0 i) ≤ u i (p.1 i)) ∧ 0 ≤ p.2} with hKdef
      have hp0 : ((x0, 0) : (I → J → ℝ) × ℝ) ∈ K := by simp [hKdef]
      have hKclosed : IsClosed K := by
        refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
          (IsClosed.inter ?_ (isClosed_le continuous_const continuous_snd))
        have hc : IsClosed (⋂ i, {p : (I → J → ℝ) × ℝ | u i (x0 i) ≤ u i (p.1 i)}) :=
          isClosed_iInter fun i => by
            have := (h1 i).1.isClosed_preimage (u i (x0 i))
            exact this.preimage (f := fun p : (I → J → ℝ) × ℝ => p.1 i) (by fun_prop)
        have e : (⋂ i, {p : (I → J → ℝ) × ℝ | u i (x0 i) ≤ u i (p.1 i)}) =
            {p : (I → J → ℝ) × ℝ | ∀ i, u i (x0 i) ≤ u i (p.1 i)} := by ext p; simp
        rw [e] at hc; exact hc
      have hKconv : Convex ℝ K := by
        intro p hp q hq θ η hθ hη hθη
        obtain ⟨hp1, hp2, hp3⟩ := hp
        obtain ⟨hq1, hq2, hq3⟩ := hq
        refine ⟨?_, ?_, ?_⟩
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
            Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, add_smul, smul_eq_mul, mul_smul]
          calc θ • ∑ i, p.1 i + η • ∑ i, q.1 i + (θ • p.2 • g + η • q.2 • g)
              = θ • (∑ i, p.1 i + p.2 • g) + η • (∑ i, q.1 i + q.2 • g) := by
                simp only [smul_add]; abel
            _ = ∑ i, x0 i := by rw [hp1, hq1, ← add_smul, hθη, one_smul]
        · intro i
          obtain ⟨a, ha⟩ : ∃ a : ℝ, u i (x0 i) = a :=
            ⟨(u i (x0 i)).toReal, (EReal.coe_toReal (hntop i _ (hbot i)) (hbot i).ne').symm⟩
          have hP1 : ((p.1 i, a) : (J → ℝ) × ℝ) ∈
              {q : (J → ℝ) × ℝ | ((q.2 : ℝ) : EReal) ≤ u i q.1} := by
            simp only [Set.mem_setOf_eq]; rw [← ha]; exact hp2 i
          have hP2 : ((q.1 i, a) : (J → ℝ) × ℝ) ∈
              {q : (J → ℝ) × ℝ | ((q.2 : ℝ) : EReal) ≤ u i q.1} := by
            simp only [Set.mem_setOf_eq]; rw [← ha]; exact hq2 i
          have hmem := (h1 i).2.1 hP1 hP2 hθ hη hθη
          simp only [Set.mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmem
          rw [ha]
          have : θ * a + η * a = a := by rw [← add_mul, hθη, one_mul]
          rw [this] at hmem
          simpa using hmem
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; positivity
      have hKbdd : Bornology.IsBounded K := by
        by_contra hnb
        rw [Metric.isBounded_iff_subset_closedBall ((x0, 0) : (I → J → ℝ) × ℝ)] at hnb
        set p0 : (I → J → ℝ) × ℝ := (x0, 0) with hp0def
        have hex : ∀ n : ℕ, ∃ p ∈ K, (n : ℝ) < dist p p0 := by
          intro n
          by_contra hc
          push Not at hc
          exact hnb ⟨n, fun p hp => Metric.mem_closedBall.mpr (hc p hp)⟩
        choose P hPK hPd using hex
        have hNpos : ∀ n, 0 < ‖P n - p0‖ := fun n => by
          rw [← dist_eq_norm]; exact lt_of_le_of_lt (Nat.cast_nonneg n) (hPd n)
        let q : ℕ → (I → J → ℝ) × ℝ := fun n => ‖P n - p0‖⁻¹ • (P n - p0)
        have hq : ∀ n, q n ∈ Metric.sphere (0 : (I → J → ℝ) × ℝ) 1 := by
          intro n
          simp only [mem_sphere_zero_iff_norm, q, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (hNpos n).ne'
        obtain ⟨d, hd, φ, hφ, hlim⟩ :=
          (isCompact_sphere (0 : (I → J → ℝ) × ℝ) 1).tendsto_subseq hq
        have hdK : ∀ l : ℝ, 0 ≤ l → p0 + l • d ∈ K := by
          intro l hl
          apply hKclosed.mem_of_tendsto (tendsto_const_nhds.add (hlim.const_smul l))
          filter_upwards [Filter.eventually_ge_atTop ⌈l⌉₊] with n hn
          have hφn : (n:ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
          have hlN : l ≤ ‖P (φ n) - p0‖ := by
            have h2 := hPd (φ n)
            rw [dist_eq_norm] at h2
            have : l ≤ n := le_trans (Nat.le_ceil l) (by exact_mod_cast hn)
            linarith
          have hmem := hKconv.add_smul_sub_mem hp0 (hPK (φ n)) (t := l / ‖P (φ n) - p0‖)
            ⟨div_nonneg hl (norm_nonneg _), (div_le_one (hNpos _)).mpr hlN⟩
          convert hmem using 2
          simp only [Function.comp, q, smul_smul, div_eq_mul_inv]
        have hd1 : ∑ i, d.1 i + d.2 • g = 0 := by
          have h := (hdK 1 zero_le_one).1
          simp only [hp0def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
            Pi.smul_apply, one_smul, zero_add, Finset.sum_add_distrib] at h
          simpa [add_assoc] using h
        have hρ : 0 ≤ d.2 := by
          have h := (hdK 1 zero_le_one).2.2
          simpa [hp0def] using h
        have hlev : ∀ i (l : ℝ), 0 ≤ l → u i (x0 i) ≤ u i (x0 i + l • d.1 i) := by
          intro i l hl
          have h := (hdK l hl).2.1 i
          simpa [hp0def] using h
        let e : I → J → ℝ := fun i => d.1 i + (if i = i0 then d.2 else 0) • g
        have he_sum : ∑ i, e i = 0 := by
          simp only [e, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          exact hd1
        have he_rec : ∀ i, IsRecessionDir (u i) (e i) := fun i => hrec i (e i) (fun l hl => by
          have h := hlev i l hl
          have hx : ⊥ < u i (x0 i + l • d.1 i) := lt_of_lt_of_le (hbot i) h
          have h' := hmono' i _ hx (l * (if i = i0 then d.2 else 0))
            (mul_nonneg hl (by split_ifs <;> simp [hρ]))
          calc u i (x0 i) ≤ _ := h
            _ ≤ _ := h'
            _ = u i (x0 i + l • e i) := by
              congr 1; simp only [e, smul_add, smul_smul]; abel)
        have he0 := h3 e he_rec he_sum
        have hρ0 : d.2 = 0 := by
          by_contra hne
          have hρpos : 0 < d.2 := lt_of_le_of_ne hρ (Ne.symm hne)
          have h := congrFun he0 i0
          simp only [e, if_true, Pi.zero_apply] at h
          have hd1i : d.1 i0 = -(d.2 • g) := eq_neg_of_add_eq_zero_left h
          have hl := hlev i0 1 zero_le_one
          rw [one_smul, hd1i, ← sub_eq_add_neg] at hl
          have hx : ⊥ < u i0 (x0 i0 - d.2 • g) := lt_of_lt_of_le (hbot i0) hl
          have hm := hmono i0 _ hx d.2 hρpos
          rw [sub_add_cancel] at hm
          exact absurd (lt_of_le_of_lt hl hm) (lt_irrefl _)
        have hd0 : d = 0 := by
          refine Prod.ext (funext fun i => ?_) hρ0
          have h := congrFun he0 i
          simpa [e, hρ0] using h
        rw [hd0] at hd
        simp at hd
      have hKcpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKclosed hKbdd
      obtain ⟨pm, hpmK, hpmax⟩ := hKcpt.exists_isMaxOn ⟨_, hp0⟩ continuous_snd.continuousOn
      have hsplit : ∀ (x y : EReal) (b : ℝ), (b : EReal) < x + y →
          ∃ b1 b2 : ℝ, b1 + b2 = b ∧ (b1 : EReal) < x ∧ (b2 : EReal) < y := by
        intro x y b h
        induction x using EReal.rec with
        | bot => simp at h
        | top =>
          induction y using EReal.rec with
          | bot => simp at h
          | top => exact ⟨0, b, by ring, EReal.coe_lt_top _, EReal.coe_lt_top _⟩
          | coe Y => exact ⟨b - Y + 1, Y - 1, by ring, EReal.coe_lt_top _,
              by exact_mod_cast (by linarith : Y - 1 < Y)⟩
        | coe X =>
          induction y using EReal.rec with
          | bot => simp at h
          | top => exact ⟨X - 1, b - X + 1, by ring, by exact_mod_cast (by linarith : X - 1 < X),
              EReal.coe_lt_top _⟩
          | coe Y =>
            have h' : b < X + Y := by exact_mod_cast h
            exact ⟨X - (X+Y-b)/2, Y - (X+Y-b)/2, by ring,
              by exact_mod_cast (by linarith : X - (X+Y-b)/2 < X),
              by exact_mod_cast (by linarith : Y - (X+Y-b)/2 < Y)⟩
      have hsum : ∀ (y : I → J → ℝ) (s : Finset I) (b : ℝ),
          (b : EReal) < ∑ i ∈ s, indiffPrice (u i) g (x0 i) (y i) →
          ∃ r : I → ℝ, (∀ i ∈ s, u i (x0 i) ≤ u i (x0 i + y i - r i • g)) ∧ b < ∑ i ∈ s, r i := by
        intro y s
        induction s using Finset.induction_on with
        | empty => intro b hb; exact ⟨0, by simp, by simpa using hb⟩
        | insert a s ha ih =>
          intro b hb
          rw [Finset.sum_insert ha] at hb
          obtain ⟨b1, b2, hb12, hb1, hb2⟩ := hsplit _ _ b hb
          obtain ⟨r, hr, hrb⟩ := ih b2 hb2
          unfold indiffPrice at hb1
          obtain ⟨ra, hra⟩ := lt_iSup_iff.mp hb1
          obtain ⟨hqa, hra'⟩ := lt_iSup_iff.mp hra
          refine ⟨Function.update r a ra, ?_, ?_⟩
          · intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi
            · simpa using hqa
            · have : i ≠ a := fun h => ha (h ▸ hi)
              simpa [Function.update_of_ne this] using hr i hi
          · rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl
              (fun i hi => Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _)]
            have : b1 < ra := by exact_mod_cast hra'
            linarith
      have hpm1 := hpmK.1
      have hpm2 := hpmK.2.1
      let c : I → ℝ := fun i => if i = i0 then pm.2 else 0
      refine ⟨fun i => pm.1 i - x0 i + c i • g, ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, c,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [← hpm1]; abel
      · intro y hy
        have hlow : (pm.2 : EReal) ≤
            ∑ i, indiffPrice (u i) g (x0 i) (pm.1 i - x0 i + c i • g) := by
          calc (pm.2 : EReal) = ∑ i, ((c i : ℝ) : EReal) := by
                simp [c, apply_ite, Finset.sum_ite_eq']
            _ ≤ _ := Finset.sum_le_sum fun i _ => le_iSup₂_of_le (c i) (by
                  have : x0 i + (pm.1 i - x0 i + c i • g) - c i • g = pm.1 i := by abel
                  rw [this]; exact hpm2 i) le_rfl
        refine le_trans ?_ hlow
        by_contra hcon
        push Not at hcon
        obtain ⟨r, hr, hrb⟩ := hsum y Finset.univ pm.2 hcon
        have hmemK : ((fun i => x0 i + y i - r i • g, ∑ i, r i) : (I → J → ℝ) × ℝ) ∈ K := by
          refine ⟨?_, fun i => hr i (Finset.mem_univ i), by linarith [hpmK.2.2]⟩
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, hy]
          abel
        have := hpmax hmemK
        simp at this
        linarith
