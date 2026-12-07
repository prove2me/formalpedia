-- Prove2me | solution 1 for VolunteerNotify.Supplement.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:11:36.501026+00:00
-- url     : https://prove2.me/submissions/49796b26-f0ab-4228-92a9-d4fb4aea9ee4

import Mathlib
import Definitions.hex_21.hex_0f.Def_VolunteerNotify_lpValue
import Definitions.hex_83.hex_94.Def_VolunteerNotify_Supplement_OnlinePolicy
import Definitions.hex_73.hex_e5.Def_VolunteerNotify_Supplement_instanceI3

open VolunteerNotify
open VolunteerNotify.Supplement

/-- Lemma 6, Manshadi–Rodilitz, arXiv:2002.08474v7, p.23: in instance `I3` (`V = n` "for
sufficiently large `n`", p.23), the expected number of completed tasks under any online policy is
at most `0.334 × LP_{I3}`.

**Formalization Note.** "Sufficiently large" is `∃ N, ∀ n ≥ N`. The bound fails at `n = 1`
(one volunteer, one period, `λ = p = 1`: `POL = LP = 1`), so the qualifier is part of
the statement. `0.334` is the exact decimal `334/1000`. -/
theorem solution :
    ∃ N : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N ≤ n → ∀ π : OnlinePolicy (instanceI3 n hn),
      polValue (instanceI3 n hn) π ≤ 334 / 1000 * lpValue (instanceI3 n hn) := by
        classical
        have hA : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
          ∀ H : ℕ → ℝ, (∀ r, H r = if r ≤ n * 45 / 100 then 1 - (1 - 1/(n:ℝ))^r
              else 1 - (1 - 1/(n:ℝ))^(n*45/100) + ((r:ℝ) - (n*45/100 : ℕ)) * (1/(n:ℝ)) * (1 - 1/(n:ℝ))^(n*45/100)) →
          (∀ r, 0 ≤ H r) ∧
          (∀ r k : ℕ, k ≤ r → r ≤ n → ∀ q : ℝ, 0 ≤ q → q ≤ 1 - (1 - 1/(n:ℝ))^(n-1) →
              1 - (1 - 1/(n:ℝ))^k + q * H (r - k) ≤ H r) ∧
          (∀ k : ℕ, k ≤ n → 1 - (1 - 1/(n:ℝ))^k + (1 - (1 - 1/(n:ℝ))^(n-1)) * H (n - k) ≤ 6678/10000) := by
          refine ⟨1000000, ?_⟩
          intro n hn H hH
          obtain ⟨m, hm⟩ : ∃ m, m = n * 45 / 100 := ⟨_, rfl⟩
          rw [← hm] at hH
          have hmN : 100 * m ≤ 45 * n ∧ 45 * n < 100 * m + 100 := by omega
          have hnR : (1000000:ℝ) ≤ n := by exact_mod_cast hn
          have hn0 : (0:ℝ) < n := by linarith only [hnR]
          have hmR1 : 100 * (m:ℝ) ≤ 45 * n := by exact_mod_cast hmN.1
          have hmR2 : 45 * (n:ℝ) < 100 * m + 100 := by exact_mod_cast hmN.2
          set p : ℝ := 1 / (n:ℝ) with hp
          have hpn : p * n = 1 := by rw [hp]; field_simp
          have hp0 : 0 < p := by positivity
          have hp1 : p ≤ 1 / 1000000 := by
            rw [hp]; exact one_div_le_one_div_of_le (by norm_num) hnR
          set β : ℝ := 1 - p with hβ
          have hβ0 : 0 < β := by linarith only [hp1, hβ]
          have hβ1 : β ≤ 1 := by linarith only [hp0, hβ]
          -- Bernoulli facts
          have F1 : ∀ j : ℕ, 1 - j * p ≤ β ^ j := by
            intro j
            have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -p by linarith) j
            rw [show 1 + -p = β by ring] at h
            linarith only [h]
          have F2 : ∀ j : ℕ, β ^ j * (1 + j * p) ≤ 1 := by
            intro j
            have h := one_add_mul_le_pow (show (-2:ℝ) ≤ p by linarith) j
            have h2 : β ^ j * (1 + p) ^ j ≤ 1 := by
              rw [← mul_pow]
              have e : β * (1 + p) = 1 - p ^ 2 := by rw [hβ]; ring
              apply pow_le_one₀
              · exact mul_nonneg hβ0.le (by linarith only [hp0])
              · rw [e]; linarith only [sq_nonneg p]
            calc β ^ j * (1 + j * p) ≤ β ^ j * (1 + p) ^ j :=
                  mul_le_mul_of_nonneg_left h (pow_nonneg hβ0.le _)
              _ ≤ 1 := h2
          set b : ℝ := β ^ (n - 1) with hb
          have hn1 : 1 ≤ n := by omega
          have ht : ((n - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by push_cast [Nat.cast_sub hn1]; ring
          have htpos : (0:ℝ) < (n:ℝ) - 1 := by linarith only [hnR]
          have hbinv : b * (1 + 1 / ((n:ℝ) - 1)) ^ (n - 1) = 1 := by
            rw [hb, ← mul_pow]
            have : β * (1 + 1 / ((n:ℝ) - 1)) = 1 := by
              rw [hβ, hp]; field_simp; ring
            rw [this, one_pow]
          have hb_lo : 36787 / 100000 ≤ b := by
            have h1 : (1 + 1 / ((n:ℝ) - 1)) ^ (n - 1) ≤ Real.exp 1 := by
              have h2 : (1 + 1 / ((n:ℝ) - 1)) ≤ Real.exp (1 / ((n:ℝ) - 1)) := by
                have := Real.add_one_le_exp (1 / ((n:ℝ) - 1)); linarith only [this]
              calc (1 + 1 / ((n:ℝ) - 1)) ^ (n - 1) ≤ Real.exp (1 / ((n:ℝ) - 1)) ^ (n - 1) :=
                    pow_le_pow_left₀ (by positivity) h2 _
                _ = Real.exp (((n - 1 : ℕ) : ℝ) * (1 / ((n:ℝ) - 1))) := by rw [Real.exp_nat_mul]
                _ = Real.exp 1 := by rw [ht]; field_simp
            have he := Real.exp_one_lt_d9
            have hb0 : 0 ≤ b := by positivity
            linarith only [mul_le_mul_of_nonneg_left (h1.trans he.le) hb0, hbinv]
          have hb_hi : b ≤ 1 / 2 := by
            have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 / ((n:ℝ) - 1) by
              have : 0 < 1 / ((n:ℝ) - 1) := by positivity
              linarith only [this]) (n - 1)
            rw [ht, show ((n:ℝ) - 1) * (1 / ((n:ℝ) - 1)) = 1 by field_simp] at h
            have hb0 : 0 ≤ b := by positivity
            linarith only [mul_le_mul_of_nonneg_left h hb0, hbinv]
          set x : ℝ := β ^ m with hx
          have hx0 : 0 < x := by positivity
          have hx1 : x ≤ 1 := pow_le_one₀ hβ0.le hβ1
          have hβn : β ^ n = β * b := by
            rw [hb, ← pow_succ']; congr 1; omega
          have hx_lo : 63213 / 100000 ≤ x := by
            have h1 : β ^ (9 * n) ≤ x ^ 20 := by
              rw [hx, ← pow_mul]
              exact pow_le_pow_of_le_one hβ0.le hβ1 (by omega)
            have h2 : β ^ (9 * n) = (β * b) ^ 9 := by
              rw [← hβn, ← pow_mul]; ring_nf
            have h3 : (3674 / 10000 : ℝ) ≤ β * b := by
              have hβlo : (999999 / 1000000 : ℝ) ≤ β := by linarith only [hβ, hp1]
              linarith only [mul_le_mul hβlo hb_lo (by norm_num) hβ0.le]
            have h4 : (3674 / 10000 : ℝ) ^ 9 ≤ (β * b) ^ 9 := pow_le_pow_left₀ (by norm_num) h3 _
            by_contra hcon
            push Not at hcon
            have h5 : x ^ 20 < (63213 / 100000 : ℝ) ^ 20 := pow_lt_pow_left₀ hcon hx0.le (by norm_num)
            have h6 : (63213 / 100000 : ℝ) ^ 20 < (3674 / 10000 : ℝ) ^ 9 := by norm_num
            rw [h2] at h1
            linarith only [h1, h4, h5, h6]
          have hHle : ∀ r, r ≤ m → H r = 1 - β ^ r := by
            intro r hr; rw [hH r, if_pos hr]
          have hHgt : ∀ r, m < r → H r = 1 - x + ((r:ℝ) - m) * p * x := by
            intro r hr; rw [hH r, if_neg (by omega)]
          -- G fact
          have G : ∀ k : ℕ, 1 - β ^ k ≤ 1 - x - m * p * x + k * p * x := by
            intro k
            rcases le_or_gt k m with hk | hk
            · have e : x = β ^ k * β ^ (m - k) := by rw [hx, ← pow_add]; congr 1; omega
              have hc : ((m - k : ℕ) : ℝ) = (m:ℝ) - k := by push_cast [Nat.cast_sub hk]; ring
              have := F2 (m - k)
              rw [hc] at this
              have h0 : 0 ≤ β ^ k := by positivity
              have h1 : x * (1 + ((m:ℝ) - k) * p) ≤ β ^ k := by
                rw [e]
                calc β ^ k * β ^ (m - k) * (1 + ((m:ℝ) - k) * p)
                    = β ^ k * (β ^ (m - k) * (1 + ((m:ℝ) - k) * p)) := by ring
                  _ ≤ β ^ k * 1 := mul_le_mul_of_nonneg_left this h0
                  _ = β ^ k := mul_one _
              linear_combination h1
            · have e : β ^ k = x * β ^ (k - m) := by rw [hx, ← pow_add]; congr 1; omega
              have hc : ((k - m : ℕ) : ℝ) = (k:ℝ) - m := by push_cast [Nat.cast_sub hk.le]; ring
              have := F1 (k - m)
              rw [hc] at this
              rw [e]; linear_combination mul_le_mul_of_nonneg_left this hx0.le
          have KF : ∀ q : ℝ, 0 ≤ q → q ≤ x → q * (1 - x) ≤ m * p * x := by
            intro q hq0 hqx
            have h1 := F1 m
            have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
            have h3 := mul_le_mul_of_nonneg_right hqx (show 0 ≤ 1 - x by linarith only [hx1])
            linear_combination h3 + h2
          have hQx : 1 - b ≤ x := by linarith only [hb_lo, hx_lo]
          refine ⟨?_, ?_, ?_⟩
          · intro r
            rcases le_or_gt r m with hr | hr
            · rw [hHle r hr]; have := pow_le_one₀ (n := r) hβ0.le hβ1; linarith only [this]
            · rw [hHgt r hr]
              have : (m:ℝ) < r := by exact_mod_cast hr
              have : 0 ≤ ((r:ℝ) - m) * p * x := by
                apply mul_nonneg (mul_nonneg (by linarith only [this]) hp0.le) hx0.le
              linarith only [this, hx1]
          · intro r k hkr hrn q hq0 hqQ
            have hqx : q ≤ x := by linarith only [hqQ, hQx]
            have hq1 : q ≤ 1 := by linarith only [hqx, hx1]
            have hcast : ((r - k : ℕ) : ℝ) = (r:ℝ) - k := by push_cast [Nat.cast_sub hkr]; ring
            have hkrR : (k:ℝ) ≤ r := by exact_mod_cast hkr
            have Gk := G k
            have KFq := KF q hq0 hqx
            rcases le_or_gt r m with hr | hr
            · rw [hHle r hr, hHle (r - k) (by omega)]
              have e : β ^ r = β ^ k * β ^ (r - k) := by rw [← pow_add]; congr 1; omega
              have hxk : x ≤ β ^ k := pow_le_pow_of_le_one hβ0.le hβ1 (by omega)
              have hw : β ^ (r - k) ≤ 1 := pow_le_one₀ hβ0.le hβ1
              rw [e]
              linear_combination mul_le_mul_of_nonneg_right (hqx.trans hxk) (show 0 ≤ 1 - β ^ (r - k) by linarith only [hw])
            · rw [hHgt r hr]
              rcases le_or_gt (r - k) m with hrk | hrk
              · rw [hHle (r - k) hrk]
                have hw : β ^ (r - k) ≤ 1 := pow_le_one₀ hβ0.le hβ1
                rcases le_or_gt k m with hk | hk
                · have e : β ^ r = β ^ k * β ^ (r - k) := by rw [← pow_add]; congr 1; omega
                  have hxk : x ≤ β ^ k := pow_le_pow_of_le_one hβ0.le hβ1 (by omega)
                  have Gr := G r
                  have h1 : q * (1 - β ^ (r - k)) ≤ β ^ k * (1 - β ^ (r - k)) :=
                    mul_le_mul_of_nonneg_right (hqx.trans hxk) (by linarith only [hw])
                  rw [e] at Gr
                  linear_combination h1 + Gr
                · have F := F1 (r - k)
                  rw [hcast] at F
                  have h1 : q * (1 - β ^ (r - k)) ≤ x * (((r:ℝ) - k) * p) := by
                    apply mul_le_mul hqx (by linarith only [F]) (by linarith only [hw]) hx0.le
                  have Gk' := G k
                  linear_combination h1 + Gk'
              · rw [hHgt (r - k) hrk, hcast]
                have hrk' : (m:ℝ) < (r:ℝ) - k := by rw [← hcast]; exact_mod_cast hrk
                have h0 : 0 ≤ ((r:ℝ) - k - m) * p * x :=
                  mul_nonneg (mul_nonneg (by linarith only [hrk']) hp0.le) hx0.le
                linear_combination Gk + KFq + mul_le_mul_of_nonneg_right hq1 h0
          · intro k hk
            have AG : ∀ u w : ℝ, 0 < u → u * w = β * b → 1 - u + (1 - b) * (1 - w) ≤ 6678 / 10000 := by
              intro u w hu huw
              have hc : (13322 / 10000 - b) ^ 2 ≤ 4 * (1 - b) * b * β := by
                have hβlo : 999999 / 1000000 ≤ β := by linarith only [hβ, hp1]
                have h1 : 0 ≤ (1 - b) * b := mul_nonneg (by linarith only [hb_hi]) (by linarith only [hb_lo])
                nlinarith only [mul_le_mul_of_nonneg_left hβlo h1,
                  mul_nonneg (show 0 ≤ b - 36787 / 100000 by linarith only [hb_lo]) (show 0 ≤ 1 / 2 - b by linarith only [hb_hi]), hb_lo, hb_hi]
              have h2 : 0 ≤ u * (u + (1 - b) * w - (13322 / 10000 - b)) := by
                have : u * (u + (1 - b) * w - (13322 / 10000 - b))
                    = u ^ 2 + (1 - b) * (β * b) - (13322 / 10000 - b) * u := by rw [← huw]; ring
                rw [this]
                nlinarith only [sq_nonneg (u - (13322 / 10000 - b) / 2), hc]
              have h3 : 0 ≤ u + (1 - b) * w - (13322 / 10000 - b) :=
                (mul_nonneg_iff_of_pos_left hu).mp h2
              linarith only [h3]
            have hcast : ((n - k : ℕ) : ℝ) = (n:ℝ) - k := by push_cast [Nat.cast_sub hk]; ring
            rcases le_or_gt (n - k) m with hnk | hnk
            · rw [hHle (n - k) hnk]
              apply AG (β ^ k) (β ^ (n - k)) (by positivity)
              rw [← pow_add, ← hβn]; congr 1; omega
            · rw [hHgt (n - k) hnk, hcast]
              set y : ℝ := β ^ (n - m) with hy
              have hy0 : 0 < y := by positivity
              have hxy : y * x = β * b := by rw [hy, hx, ← pow_add, ← hβn]; congr 1; omega
              have hc2 : ((n - m - k : ℕ) : ℝ) = (n:ℝ) - k - m := by
                have : m + k ≤ n := by omega
                rw [show n - m - k = n - (m + k) by omega]
                push_cast [Nat.cast_sub this]; ring
              have hyk : y * (1 + ((n:ℝ) - k - m) * p) ≤ β ^ k := by
                have e : y = β ^ k * β ^ (n - m - k) := by rw [hy, ← pow_add]; congr 1; omega
                have := F2 (n - m - k)
                rw [hc2] at this
                rw [e]
                have h0 : 0 ≤ β ^ k := by positivity
                calc β ^ k * β ^ (n - m - k) * (1 + ((n:ℝ) - k - m) * p)
                    = β ^ k * (β ^ (n - m - k) * (1 + ((n:ℝ) - k - m) * p)) := by ring
                  _ ≤ β ^ k * 1 := mul_le_mul_of_nonneg_left this h0
                  _ = β ^ k := mul_one _
              have hy2 : (1 - b) * b * β ≤ y ^ 2 := by
                have e : y ^ 2 = b * β ^ (n + 1 - 2 * m) := by
                  rw [hy, hb, ← pow_mul, ← pow_add]; congr 1; omega
                have hc3 : ((n + 1 - 2 * m : ℕ) : ℝ) = (n:ℝ) + 1 - 2 * m := by
                  have : 2 * m ≤ n + 1 := by omega
                  push_cast [Nat.cast_sub this]; ring
                have := F1 (n + 1 - 2 * m)
                rw [hc3] at this
                have h4 : ((n:ℝ) + 1 - 2 * m) * p ≤ 2 / 10 := by
                  have : (n:ℝ) + 1 - 2 * m ≤ 2 / 10 * n := by linarith only [hmR2, hnR]
                  linear_combination mul_le_mul_of_nonneg_right this hp0.le + (2/10) * hpn
                have hb0 : 0 ≤ b := by linarith only [hb_lo]
                rw [e]
                have h5 : (1 - b) * β ≤ 8 / 10 := by
                  have := mul_le_mul_of_nonneg_left hβ1 (show 0 ≤ 1 - b by linarith only [hb_hi])
                  linarith only [this, hb_lo]
                have h6 := mul_le_mul_of_nonneg_left this hb0
                have h7 := mul_le_mul_of_nonneg_left h5 hb0
                have h8 : b * (8 / 10) ≤ b * (1 - (↑n + 1 - 2 * ↑m) * p) :=
                  mul_le_mul_of_nonneg_left (by linarith only [h4]) hb0
                linear_combination h6 + h7 + h8
              have hQxy : (1 - b) * x ≤ y := by
                by_contra hcon
                push Not at hcon
                have : y * y < y * ((1 - b) * x) := mul_lt_mul_of_pos_left hcon hy0
                have e2 : y * ((1 - b) * x) = (1 - b) * b * β := by linear_combination (1 - b) * hxy
                nlinarith only [this, e2, hy2]
              have hj : 0 ≤ ((n:ℝ) - k - m) * p := by
                have : (m:ℝ) < (n:ℝ) - k := by rw [← hcast]; exact_mod_cast hnk
                exact mul_nonneg (by linarith only [this]) hp0.le
              have := AG y x hy0 hxy
              linear_combination this + mul_le_mul_of_nonneg_left hQxy hj + hyk
        have LS : ∀ {X : Type} [Fintype X] [DecidableEq X] (T : ℕ) (x0 : X)
            (κ : Fin T → (Fin T → X) → X → ℝ)
            (hκ0 : ∀ t ω x, 0 ≤ κ t ω x) (hκ1 : ∀ t ω, ∑ x, κ t ω x = 1)
            (hκpast : ∀ t ω ω', (∀ u, u < t → ω u = ω' u) → ∀ x, κ t ω x = κ t ω' x)
            (c : Fin T → (Fin T → X) → ℝ)
            (hcpast : ∀ t ω ω', (∀ u, u ≤ t → ω u = ω' u) → c t ω = c t ω')
            (Ψ : ℕ → (Fin T → X) → ℝ)
            (hΨpast : ∀ s ω ω', (∀ u : Fin T, (u:ℕ) < s → ω u = ω' u) → Ψ s ω = Ψ s ω')
            (hloc : ∀ (t : Fin T) ω, ∑ x, κ t ω x * (c t (Function.update ω t x) + Ψ ((t:ℕ)+1) (Function.update ω t x)) ≤ Ψ (t:ℕ) ω),
            ∑ ω : Fin T → X, (∏ t, κ t ω (ω t)) * (∑ t, c t ω + Ψ T ω) ≤ Ψ 0 (fun _ => x0) := by
          intro X _ _ T x0 κ hκ0 hκ1 hκpast c hcpast Ψ hΨpast hloc
          classical
          obtain ⟨P, hP⟩ : ∃ P : ℕ → (Fin T → X) → ℝ, ∀ s ω,
              P s ω = ∏ t ∈ Finset.univ.filter (fun t : Fin T => (t:ℕ) < s), κ t ω (ω t) :=
            ⟨_, fun _ _ => rfl⟩
          obtain ⟨I, hI⟩ : ∃ I : ℕ → (Fin T → X) → ℝ, ∀ s ω,
              I s ω = if ∀ t : Fin T, s ≤ (t:ℕ) → ω t = x0 then 1 else 0 := ⟨_, fun _ _ => rfl⟩
          obtain ⟨C, hC⟩ : ∃ C : ℕ → (Fin T → X) → ℝ, ∀ s ω,
              C s ω = ∑ t ∈ Finset.univ.filter (fun t : Fin T => (t:ℕ) < s), c t ω :=
            ⟨_, fun _ _ => rfl⟩
          have hP0 : ∀ s ω, 0 ≤ P s ω := fun s ω => by
            rw [hP]; exact Finset.prod_nonneg (fun t _ => hκ0 _ _ _)
          have hI0 : ∀ s ω, 0 ≤ I s ω := fun s ω => by rw [hI]; split_ifs <;> norm_num
          have hsplit : ∀ (t : Fin T) (F : (Fin T → X) → ℝ),
              ∑ ω, F ω = ∑ ω, if ω t = x0 then ∑ x, F (Function.update ω t x) else 0 := by
            intro t F
            rw [← Finset.sum_filter, Finset.sum_comm]
            conv_lhs => rw [← Finset.sum_fiberwise Finset.univ (fun ω => ω t) F]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            refine Finset.sum_bij' (fun ω _ => Function.update ω t x0)
              (fun ω _ => Function.update ω t x) ?_ ?_ ?_ ?_ ?_
            · intro ω _; simp
            · intro ω _; simp
            · intro ω hω
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
              ext u; by_cases hu : u = t
              · subst hu; simp [hω]
              · simp [hu]
            · intro ω hω
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
              ext u; by_cases hu : u = t
              · subst hu; simp [hω]
              · simp [hu]
            · intro ω hω
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
              congr 1; ext u; by_cases hu : u = t
              · subst hu; simp [hω]
              · simp [hu]
          have step : ∀ s (hs : s < T),
              ∑ ω, P (s+1) ω * I (s+1) ω * (C (s+1) ω + Ψ (s+1) ω)
                ≤ ∑ ω, P s ω * I s ω * (C s ω + Ψ s ω) := by
            intro s hs
            rw [hsplit ⟨s, hs⟩]
            apply Finset.sum_le_sum
            intro ω _
            split_ifs with hωt
            · have hagree : ∀ x (u : Fin T), (u:ℕ) < s → Function.update ω ⟨s, hs⟩ x u = ω u := by
                intro x u hu; rw [Function.update_of_ne]; intro h; rw [h] at hu; simp at hu
              have hfilt : Finset.univ.filter (fun u : Fin T => (u:ℕ) < s+1)
                  = insert ⟨s, hs⟩ (Finset.univ.filter (fun u : Fin T => (u:ℕ) < s)) := by
                ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]; omega
              have htnot : (⟨s, hs⟩ : Fin T) ∉ Finset.univ.filter (fun u : Fin T => (u:ℕ) < s) := by
                simp
              have hPx : ∀ x, P (s+1) (Function.update ω ⟨s, hs⟩ x) = κ ⟨s, hs⟩ ω x * P s ω := by
                intro x
                rw [hP, hP, hfilt, Finset.prod_insert htnot, Function.update_self]
                congr 1
                · exact hκpast _ _ _ (fun u hu => hagree x u (Fin.lt_def.mp hu)) x
                · refine Finset.prod_congr rfl (fun u hu => ?_)
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  rw [hagree x u hu]
                  exact hκpast u _ _ (fun v hv => hagree x v
                    (by have := Fin.lt_def.mp hv; omega)) _
              have hIx : ∀ x, I (s+1) (Function.update ω ⟨s, hs⟩ x) = I s ω := by
                intro x
                rw [hI, hI]
                refine if_congr ?_ rfl rfl
                constructor
                · intro h u hu
                  rcases Nat.lt_or_eq_of_le hu with hu | hu
                  · rw [← h u (by omega), Function.update_of_ne]
                    intro e; subst e; simp at hu
                  · have : u = ⟨s, hs⟩ := Fin.ext hu.symm
                    subst this; exact hωt
                · intro h u hu
                  rw [Function.update_of_ne]
                  · exact h u (by omega)
                  · intro e; subst e; simp at hu
              have hCx : ∀ x, C (s+1) (Function.update ω ⟨s, hs⟩ x)
                  = C s ω + c ⟨s, hs⟩ (Function.update ω ⟨s, hs⟩ x) := by
                intro x
                rw [hC, hC, hfilt, Finset.sum_insert htnot, add_comm]
                congr 1
                refine Finset.sum_congr rfl (fun u hu => ?_)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact hcpast u _ _ (fun v hv => hagree x v
                  (by have := Fin.le_def.mp hv; omega))
              simp_rw [hPx, hIx, hCx]
              have hl : ∑ x, κ ⟨s, hs⟩ ω x * (c ⟨s, hs⟩ (Function.update ω ⟨s, hs⟩ x)
                  + Ψ (s+1) (Function.update ω ⟨s, hs⟩ x)) ≤ Ψ s ω := hloc ⟨s, hs⟩ ω
              have e : ∑ x, κ ⟨s, hs⟩ ω x * P s ω * I s ω * (C s ω + c ⟨s, hs⟩ (Function.update ω ⟨s, hs⟩ x)
                    + Ψ (s+1) (Function.update ω ⟨s, hs⟩ x))
                  = P s ω * I s ω * (C s ω * ∑ x, κ ⟨s, hs⟩ ω x + ∑ x, κ ⟨s, hs⟩ ω x *
                    (c ⟨s, hs⟩ (Function.update ω ⟨s, hs⟩ x) + Ψ (s+1) (Function.update ω ⟨s, hs⟩ x))) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
                exact Finset.sum_congr rfl (fun x _ => by ring)
              rw [e, hκ1, mul_one]
              exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hP0 _ _) (hI0 _ _))
            · have : I s ω = 0 := by
                rw [hI, if_neg]; intro h; exact hωt (h ⟨s, hs⟩ le_rfl)
              rw [this]; simp
          have base : ∑ ω, P 0 ω * I 0 ω * (C 0 ω + Ψ 0 ω) = Ψ 0 (fun _ => x0) := by
            rw [Finset.sum_eq_single (fun _ => x0)]
            · rw [hP, hI, hC]; simp
            · intro ω _ hne
              rw [hI, if_neg]
              · simp
              · intro h; apply hne; funext u; exact h u (Nat.zero_le _)
            · intro h; exact absurd (Finset.mem_univ _) h
          have chain : ∀ s, s ≤ T → ∑ ω, P s ω * I s ω * (C s ω + Ψ s ω) ≤ Ψ 0 (fun _ => x0) := by
            intro s
            induction s with
            | zero => intro _; rw [base]
            | succ n ih => intro hn; exact le_trans (step n (by omega)) (ih (by omega))
          refine le_trans (le_of_eq ?_) (chain T le_rfl)
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          have hfT : Finset.univ.filter (fun t : Fin T => (t:ℕ) < T) = Finset.univ :=
            Finset.filter_true_of_mem (fun t _ => t.isLt)
          rw [hP, hI, hC, hfT, if_pos (fun t ht => absurd t.isLt (by omega)), mul_one]
        obtain ⟨N0, hA⟩ := hA
        refine ⟨max N0 10000, fun n hn hN π => ?_⟩
        have hlp : (n : ℝ) ≤ lpValue (instanceI3 n hn) := by
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
          have hcdf : ∀ m : ℕ, cdf (instanceI3 n hn).g m = if n ≤ m then 1 else 0 := by
            intro m
            simp only [cdf, instanceI3]
            rw [Finset.sum_ite_eq' (Finset.range (m + 1)) n (fun _ => (1 : ℝ))]
            simp only [Finset.mem_range]
            by_cases h : n ≤ m
            · rw [if_pos (by omega), if_pos h]
            · rw [if_neg (by omega), if_neg h]
          have hfeas : (fun _ _ _ => (1 : ℝ)) ∈ feasibleSet (instanceI3 n hn) := by
            intro v
            refine ⟨fun _ _ => ⟨zero_le_one, le_refl _⟩, ?_⟩
            intro t
            simp only [Fin.sum_univ_one, hcdf]
            have hterm : ∀ τ ∈ Finset.Iic t,
                (instanceI3 n hn).lam 0 τ * 1 *
                  (1 - if n ≤ (t : ℕ) - (τ : ℕ) then (1 : ℝ) else 0)
                  = if (t : ℕ) - (τ : ℕ) < n then 1 / (n : ℝ) else 0 := by
              intro τ _
              simp only [instanceI3]
              by_cases h : n ≤ (t : ℕ) - (τ : ℕ)
              · rw [if_pos h, if_neg (by omega)]; ring
              · rw [if_neg h, if_pos (by omega)]; ring
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.Iic t).filter (fun τ : Fin (n ^ 2) => (t : ℕ) - (τ : ℕ) < n)).card ≤ n := by
              have := Finset.card_le_card_of_injOn (fun τ : Fin (n ^ 2) => (t : ℕ) - (τ : ℕ))
                (s := (Finset.Iic t).filter (fun τ : Fin (n ^ 2) => (t : ℕ) - (τ : ℕ) < n))
                (t := Finset.range n) ?_ ?_
              · simpa using this
              · intro τ hτ
                simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hτ
                simpa using hτ.2
              · intro a ha b hb hab
                simp only [Finset.coe_filter, Finset.mem_Iic, Set.mem_ofPred_eq] at ha hb
                have h1 : (a : ℕ) ≤ t := ha.1
                have h2 : (b : ℕ) ≤ t := hb.1
                simp only at hab
                exact Fin.ext (by omega)
            have hcard' : (((Finset.Iic t).filter (fun τ : Fin (n ^ 2) => (t : ℕ) - (τ : ℕ) < n)).card : ℝ) ≤ n := by
              exact_mod_cast hcard
            calc (((Finset.Iic t).filter (fun τ : Fin (n ^ 2) => (t : ℕ) - (τ : ℕ) < n)).card : ℝ) * (1 / n)
                ≤ n * (1 / n) := by gcongr
              _ = 1 := by field_simp
          have hobj : lpObjective (instanceI3 n hn) (fun _ _ _ => (1 : ℝ)) = n := by
            simp only [lpObjective, instanceI3, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, one_mul]
            have : (n : ℝ) * (1 / n) = 1 := by field_simp
            rw [this, min_self]
            push_cast
            field_simp
          have hbdd : BddAbove (lpObjective (instanceI3 n hn) '' feasibleSet (instanceI3 n hn)) := by
            refine ⟨∑ t, ∑ s, (instanceI3 n hn).lam s t, ?_⟩
            rintro _ ⟨x, _, rfl⟩
            apply Finset.sum_le_sum; intro t _
            apply Finset.sum_le_sum; intro s _
            exact mul_le_of_le_one_right ((instanceI3 n hn).lam_nonneg s t) (min_le_right _ _)
          rw [← hobj]
          exact le_csSup hbdd ⟨_, hfeas, rfl⟩
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
        obtain ⟨φa, hφA, hφNo, hφR, hφG⟩ : ∃ φa : (Fin (n^2) → Bool × (Fin n → Bool) × Finset (Fin n)) → Prim n 1 (n^2) → ℕ,
            (∀ ω t, φa ω (.arrival t) = if (ω t).1 then 1 else 0) ∧ (∀ ω v s t, φa ω (.notify v s t) = 0) ∧
            (∀ ω v s t, φa ω (.respond v s t) = if (ω t).2.1 v then 1 else 0) ∧ (∀ ω v t, φa ω (.gap v t) = n) :=
          ⟨fun ω i => match i with
            | .arrival t => if (ω t).1 then 1 else 0
            | .notify _ _ _ => 0
            | .respond v _ t => if (ω t).2.1 v then 1 else 0
            | .gap _ _ => n, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
        obtain ⟨wN, hwN⟩ : ∃ wN : (Fin (n^2) → Bool × (Fin n → Bool) × Finset (Fin n)) → Prim n 1 (n^2) → ℕ,
            ∀ ω, wN ω = withNotif (φa ω) (fun t => (ω t).2.2) := ⟨_, fun _ => rfl⟩
        have F1a : ∀ ω t, arrivalOf (φa ω) t = if (ω t).1 then some 0 else none := by
          intro ω t
          unfold arrivalOf; rw [hφA]; split_ifs <;> simp
        have F1 : ∀ ω t, arrivalOf (wN ω) t = if (ω t).1 then some 0 else none := by
          intro ω t
          rw [← F1a, hwN]; rfl
        have F2 : ∀ ω v t, IsNotified (wN ω) v t ↔ ((ω t).1 = true ∧ v ∈ (ω t).2.2) := by
          intro ω v t
          unfold IsNotified; rw [F1, hwN]
          constructor
          · rintro ⟨s, hs, h1⟩
            split_ifs at hs with hA
            · refine ⟨hA, ?_⟩
              simp only [withNotif] at h1; split_ifs at h1 with h2; exact h2
          · rintro ⟨hA, hv⟩
            refine ⟨0, by simp [hA], ?_⟩
            simp [withNotif, hv]
        have F3 : ∀ ω v t, wN ω (.gap v t) = n := by
          intro ω v t; rw [hwN]; exact hφG ω v t
        have F4 : ∀ ω v m, nextActive (wN ω) v (m+1) = if h : m < n^2 then
            (if nextActive (wN ω) v m ≤ m ∧ ((ω ⟨m,h⟩).1 = true ∧ v ∈ (ω ⟨m,h⟩).2.2) then m + n
              else nextActive (wN ω) v m) else nextActive (wN ω) v m := by
          intro ω v m
          rw [nextActive]
          simp only [F2, F3]
        have F5 : ∀ ω t, respondents (wN ω) t = Finset.univ.filter (fun v => nextActive (wN ω) v t ≤ t ∧
            ((ω t).1 = true ∧ v ∈ (ω t).2.2 ∧ (ω t).2.1 v = true)) := by
          intro ω t
          unfold respondents IsActive
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, F1]
          constructor
          · rintro ⟨h1, s, hs, h2, h3⟩
            split_ifs at hs with hA
            · refine ⟨h1, hA, ?_, ?_⟩
              · rw [hwN] at h2; simp only [withNotif] at h2; split_ifs at h2 with h4; exact h4
              · rw [hwN] at h3; simp only [withNotif, hφR] at h3; split_ifs at h3 with h4; exact h4
          · rintro ⟨h1, hA, hv, hR⟩
            refine ⟨h1, 0, by simp [hA], ?_, ?_⟩
            · rw [hwN]; simp [withNotif, hv]
            · rw [hwN]; simp [withNotif, hφR, hR]
        have D1 : ∀ ω₁ ω₂ v m, (∀ u : Fin (n^2), (u:ℕ) < m → ω₁ u = ω₂ u) →
            nextActive (wN ω₁) v m = nextActive (wN ω₂) v m := by
          intro ω₁ ω₂ v m
          induction m with
          | zero => intro _; rfl
          | succ m ih =>
            intro h
            rw [F4, F4, ih (fun u hu => h u (by omega))]
            by_cases h1 : m < n^2
            · simp only [h1, dif_pos, h ⟨m, h1⟩ (by simp)]
            · simp only [h1, dif_neg, not_false_eq_true]
        have D2 : ∀ ω₁ ω₂ (t : Fin (n^2)), (∀ u, u < t → ω₁ u = ω₂ u) → (ω₁ t).1 = (ω₂ t).1 →
            observe (φa ω₁) (fun u => (ω₁ u).2.2) t = observe (φa ω₂) (fun u => (ω₂ u).2.2) t := by
          intro ω₁ ω₂ t h ht
          have hle : ∀ m, m ≤ t → (ω₁ m).1 = (ω₂ m).1 := by
            intro m hm
            rcases lt_or_eq_of_le hm with hm | hm
            · rw [h m hm]
            · rw [hm, ht]
          have hact : ∀ v (m : Fin (n^2)), m ≤ t → nextActive (wN ω₁) v m = nextActive (wN ω₂) v m := by
            intro v m hm
            exact D1 ω₁ ω₂ v m (fun u hu => h u (lt_of_lt_of_le (Fin.lt_def.mpr hu) hm))
          unfold observe
          simp only [History.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩
          · funext m
            split_ifs with hm
            · rw [F1a, F1a, hle m hm]
            · rfl
          · funext m
            split_ifs with hm
            · apply Finset.filter_congr
              intro v _
              simp only [IsActive]
              rw [← hwN, ← hwN, hact v m hm]
            · rfl
          · funext m
            split_ifs with hm
            · rw [h m hm]
            · rfl
          · funext m
            split_ifs with hm
            · rw [← hwN, ← hwN, F5, F5, h m hm]
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hact v m (le_of_lt hm)]
            · rfl
        obtain ⟨κ, hκ⟩ : ∃ κ : Fin (n^2) → (Fin (n^2) → Bool × (Fin n → Bool) × Finset (Fin n)) →
            Bool × (Fin n → Bool) × Finset (Fin n) → ℝ, ∀ t ω x, κ t ω x =
            (if x.1 then 1/(n:ℝ) else 1 - 1/(n:ℝ)) * (∏ v, if x.2.1 v then 1/(n:ℝ) else 1 - 1/(n:ℝ)) *
              π.rule t (observe (φa (Function.update ω t x)) (fun u => (Function.update ω t x u).2.2) t) x.2.2 :=
          ⟨_, fun _ _ _ => rfl⟩
        have hp0 : (0:ℝ) ≤ 1/(n:ℝ) := by positivity
        have hp1 : (0:ℝ) ≤ 1 - 1/(n:ℝ) := by rw [sub_nonneg]; exact div_le_one_of_le₀ hn1 (by positivity)
        have hκ0 : ∀ t ω x, 0 ≤ κ t ω x := by
          intro t ω x; rw [hκ]
          refine mul_nonneg (mul_nonneg ?_ (Finset.prod_nonneg fun v _ => ?_)) (π.rule_nonneg _ _ _)
          · split_ifs <;> assumption
          · split_ifs <;> assumption
        have hκpast : ∀ t ω ω', (∀ u, u < t → ω u = ω' u) → ∀ x, κ t ω x = κ t ω' x := by
          intro t ω ω' h x
          rw [hκ, hκ, D2 (Function.update ω t x) (Function.update ω' t x) t]
          · intro u hu
            rw [Function.update_of_ne (ne_of_lt hu), Function.update_of_ne (ne_of_lt hu), h u hu]
          · simp
        have hobsx : ∀ t ω (x y : Bool × (Fin n → Bool) × Finset (Fin n)), x.1 = y.1 →
            observe (φa (Function.update ω t x)) (fun u => (Function.update ω t x u).2.2) t =
            observe (φa (Function.update ω t y)) (fun u => (Function.update ω t y u).2.2) t := by
          intro t ω x y hxy
          apply D2
          · intro u hu
            rw [Function.update_of_ne (ne_of_lt hu), Function.update_of_ne (ne_of_lt hu)]
          · simp [hxy]
        have hRsum : ∀ (K : Finset (Fin n)), ∑ R : Fin n → Bool, (∏ v, if R v then 1/(n:ℝ) else 1 - 1/(n:ℝ)) *
            (if ∃ v ∈ K, R v = true then 1 else 0) = 1 - (1 - 1/(n:ℝ))^K.card := by
          intro K
          have h1 : ∀ R : Fin n → Bool, (if ∃ v ∈ K, R v = true then (1:ℝ) else 0) =
              1 - ∏ v, (if v ∈ K ∧ R v = true then 0 else 1) := by
            intro R
            by_cases hR : ∃ v ∈ K, R v = true
            · obtain ⟨v, hv, hRv⟩ := hR
              rw [if_pos ⟨v, hv, hRv⟩, Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv, hRv])]; simp
            · rw [if_neg hR, Finset.prod_eq_one]; · simp
              intro v _; rw [if_neg]; push_neg at hR ⊢; intro hv; simpa using hR v hv
          simp_rw [h1, mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.prod_mul_distrib]
          have e1 : ∑ R : Fin n → Bool, ∏ v, (if R v = true then 1/(n:ℝ) else 1 - 1/(n:ℝ)) =
              ∏ v : Fin n, ∑ c : Bool, (if c = true then 1/(n:ℝ) else 1 - 1/(n:ℝ)) :=
            (Fintype.prod_sum (fun _ c => if c = true then 1/(n:ℝ) else 1 - 1/(n:ℝ))).symm
          have e2 : ∑ R : Fin n → Bool, ∏ v, ((if R v = true then 1/(n:ℝ) else 1 - 1/(n:ℝ)) *
              (if v ∈ K ∧ R v = true then 0 else 1)) =
              ∏ v : Fin n, ∑ c : Bool, ((if c = true then 1/(n:ℝ) else 1 - 1/(n:ℝ)) *
              (if v ∈ K ∧ c = true then 0 else 1)) :=
            (Fintype.prod_sum (fun v c => (if c = true then 1/(n:ℝ) else 1 - 1/(n:ℝ)) *
              (if v ∈ K ∧ c = true then 0 else 1))).symm
          rw [e1, e2]
          have e3 : ∀ v : Fin n, ∑ c : Bool, ((if c = true then 1/(n:ℝ) else 1 - 1/(n:ℝ)) *
              (if v ∈ K ∧ c = true then 0 else 1)) = if v ∈ K then 1 - 1/(n:ℝ) else 1 := by
            intro v; by_cases hv : v ∈ K <;> simp [hv]
          simp only [e3, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
          simp
        have hprim : ∀ ω, primWeight (instanceI3 n hn) (φa ω) = ∏ t, ((if (ω t).1 then 1/(n:ℝ) else 1 - 1/(n:ℝ)) *
            ∏ v, if (ω t).2.1 v then 1/(n:ℝ) else 1 - 1/(n:ℝ)) := by
          intro ω
          unfold primWeight
          let e : (Fin (n^2) ⊕ (Fin n × Fin 1 × Fin (n^2))) ⊕ ((Fin n × Fin 1 × Fin (n^2)) ⊕ (Fin n × Fin (n^2)))
              ≃ Prim n 1 (n^2) :=
            { toFun := fun j => match j with
                | .inl (.inl t) => .arrival t
                | .inl (.inr (v, s, t)) => .notify v s t
                | .inr (.inl (v, s, t)) => .respond v s t
                | .inr (.inr (v, t)) => .gap v t
              invFun := fun i => match i with
                | .arrival t => .inl (.inl t)
                | .notify v s t => .inl (.inr (v, s, t))
                | .respond v s t => .inr (.inl (v, s, t))
                | .gap v t => .inr (.inr (v, t))
              left_inv := by rintro ((t|⟨v,s,t⟩)|(⟨v,s,t⟩|⟨v,t⟩)) <;> rfl
              right_inv := by intro i; cases i <;> rfl }
          rw [← e.prod_comp]
          simp only [Fintype.prod_sum_type, Fintype.prod_prod_type]
          have hm1 : ∀ t, primMass (instanceI3 n hn) 0 (.arrival t) (φa ω (.arrival t)) =
              if (ω t).1 then 1/(n:ℝ) else 1 - 1/(n:ℝ) := by
            intro t; rw [hφA]; split_ifs <;> simp [primMass, Instance.noTask, instanceI3]
          have hm2 : ∀ v s t, primMass (instanceI3 n hn) 0 (.notify v s t) (φa ω (.notify v s t)) = 1 := by
            intro v s t; rw [hφNo]; simp [primMass, coinMass]
          have hm3 : ∀ v s t, primMass (instanceI3 n hn) 0 (.respond v s t) (φa ω (.respond v s t)) =
              if (ω t).2.1 v then 1/(n:ℝ) else 1 - 1/(n:ℝ) := by
            intro v s t; rw [hφR]; split_ifs <;> simp [primMass, coinMass, instanceI3]
          have hm4 : ∀ v t, primMass (instanceI3 n hn) 0 (.gap v t) (φa ω (.gap v t)) = 1 := by
            intro v t; rw [hφG]; simp [primMass, instanceI3]
          simp only [e, Equiv.coe_fn_mk, hm1, hm2, hm3, hm4, Finset.prod_const_one, mul_one, one_mul,
            Fintype.prod_unique]
          rw [Finset.prod_mul_distrib, Finset.prod_comm]
        have hW : ∀ ω, primWeight (instanceI3 n hn) (φa ω) * policyWeight π (φa ω) (fun t => (ω t).2.2) =
            ∏ t, κ t ω (ω t) := by
          intro ω
          simp only [hκ, Function.update_eq_self, hprim, policyWeight, Finset.prod_mul_distrib]
        have hpol : polValue (instanceI3 n hn) π = ∑ ω, (∏ t, κ t ω (ω t)) * completedCount (wN ω) := by
          unfold polValue
          have hg : Function.Injective (fun ω : Fin (n^2) → Bool × (Fin n → Bool) × Finset (Fin n) =>
              (φa ω, fun t => (ω t).2.2)) := by
            intro ω₁ ω₂ h
            simp only [Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            funext t
            have hA := congrFun h1 (.arrival t)
            rw [hφA, hφA] at hA
            have hR : ∀ v, (ω₁ t).2.1 v = (ω₂ t).2.1 v := by
              intro v
              have := congrFun h1 (.respond v 0 t)
              rw [hφR, hφR] at this
              generalize (ω₁ t).2.1 v = b1 at this ⊢
              generalize (ω₂ t).2.1 v = b2 at this ⊢
              cases b1 <;> cases b2 <;> simp at this ⊢
            have hN := congrFun h2 t
            refine Prod.ext ?_ (Prod.ext (funext hR) hN)
            clear hR hN h1 h2
            generalize (ω₁ t).1 = b1 at hA ⊢
            generalize (ω₂ t).1 = b2 at hA ⊢
            cases b1 <;> cases b2 <;> simp at hA ⊢
          rw [← hg.tsum_eq, tsum_fintype]
          · refine Finset.sum_congr rfl fun ω _ => ?_
            simp only
            rw [hW, hwN]
          · intro z hz
            rw [Function.mem_support] at hz
            have hz1 : primWeight (instanceI3 n hn) z.1 ≠ 0 := by
              intro h0; apply hz; rw [h0]; simp
            unfold primWeight at hz1
            rw [Finset.prod_ne_zero_iff] at hz1
            have hz2 : ∀ i, primMass (instanceI3 n hn) 0 i (z.1 i) ≠ 0 := fun i => hz1 i (Finset.mem_univ i)
            refine ⟨fun t => (decide (z.1 (.arrival t) = 1), fun v => decide (z.1 (.respond v 0 t) = 1), z.2 t), ?_⟩
            refine Prod.ext ?_ rfl
            funext i
            cases i with
            | arrival t =>
              show φa _ (.arrival t) = _
              rw [hφA]
              have h := hz2 (.arrival t)
              rcases hk : z.1 (.arrival t) with _ | _ | k
              · simp
              · simp
              · rw [hk] at h; simp [primMass] at h
            | notify v s t =>
              show φa _ (.notify v s t) = _
              rw [hφNo]
              have h := hz2 (.notify v s t)
              rcases hk : z.1 (.notify v s t) with _ | _ | k
              · rfl
              · rw [hk] at h; simp [primMass, coinMass] at h
              · rw [hk] at h; simp [primMass, coinMass] at h
            | respond v s t =>
              have hs : s = 0 := Subsingleton.elim _ _
              subst hs
              show φa _ (.respond v 0 t) = _
              rw [hφR]
              have h := hz2 (.respond v 0 t)
              rcases hk : z.1 (.respond v 0 t) with _ | _ | k
              · simp [hk]
              · simp [hk]
              · rw [hk] at h; simp [primMass, coinMass] at h
            | gap v t =>
              show φa _ (.gap v t) = _
              rw [hφG]
              have h := hz2 (.gap v t)
              simp only [primMass, instanceI3] at h
              split_ifs at h with h5
              · exact h5.symm
              · exact absurd rfl h
        have hcard : ∀ ω (t : Fin (n^2)), completedCount (wN ω) =
            ∑ t, (if (respondents (wN ω) t).Nonempty then (1:ℝ) else 0) := fun _ _ => rfl
        obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, ∀ r, H r = if r ≤ n * 45 / 100 then 1 - (1 - 1/(n:ℝ))^r
              else 1 - (1 - 1/(n:ℝ))^(n*45/100) + ((r:ℝ) - (n*45/100 : ℕ)) * (1/(n:ℝ)) * (1 - 1/(n:ℝ))^(n*45/100) :=
          ⟨_, fun _ => rfl⟩
        obtain ⟨hH0, hC1, hC2⟩ := hA n (le_trans (le_max_left _ _) hN) H hH
        obtain ⟨K, hK⟩ : ∃ K : Fin (n^2) → (Fin (n^2) → Bool × (Fin n → Bool) × Finset (Fin n)) → ℕ, ∀ t ω,
            K t ω = if (ω t).1 then ((ω t).2.2.filter (fun v => nextActive (wN ω) v t ≤ t)).card else 0 :=
          ⟨_, fun _ _ => rfl⟩
        obtain ⟨st, hst0, hstS⟩ : ∃ st : (Fin (n^2) → Bool × (Fin n → Bool) × Finset (Fin n)) → ℕ → ℕ × ℕ,
            (∀ ω, st ω 0 = (0,0)) ∧ ∀ ω s, st ω (s+1) = if h : s < n^2 then
              (if (st ω s).1 ≤ s then (if (ω ⟨s,h⟩).1 then (s + n, K ⟨s,h⟩ ω) else st ω s)
                else ((st ω s).1, (st ω s).2 + K ⟨s,h⟩ ω)) else st ω s :=
          ⟨fun ω m => Nat.rec (motive := fun _ => ℕ × ℕ) (0,0) (fun s acc => if h : s < n^2 then
              (if acc.1 ≤ s then (if (ω ⟨s,h⟩).1 then (s + n, K ⟨s,h⟩ ω) else acc)
                else (acc.1, acc.2 + K ⟨s,h⟩ ω)) else acc) m, fun _ => rfl, fun _ _ => rfl⟩
        have S1 : ∀ s ω ω', (∀ u : Fin (n^2), (u:ℕ) < s → ω u = ω' u) → st ω s = st ω' s := by
          intro s
          induction s with
          | zero => intro ω ω' _; rw [hst0, hst0]
          | succ s ih =>
            intro ω ω' h
            rw [hstS, hstS, ih ω ω' (fun u hu => h u (by omega))]
            by_cases hs : s < n^2
            · have hK' : K ⟨s,hs⟩ ω = K ⟨s,hs⟩ ω' := by
                have hD : ∀ v, nextActive (wN ω) v s = nextActive (wN ω') v s :=
                  fun v => D1 ω ω' v s (fun u hu => h u (by omega))
                rw [hK, hK, h ⟨s,hs⟩ (by simp)]
                simp only [hD]
              simp only [hs, dif_pos, hK', h ⟨s,hs⟩ (by simp)]
            · simp only [hs, dif_neg, not_false_eq_true]
        have S2 : ∀ ω s, (st ω s).1 ≤ s + n ∧ (s < (st ω s).1 → (st ω s).2 ≤
            (Finset.univ.filter (fun v => (st ω s).1 ≤ nextActive (wN ω) v s)).card) := by
          intro ω s
          induction s with
          | zero => rw [hst0]; simp
          | succ s ih =>
            obtain ⟨ih1, ih2⟩ := ih
            rw [hstS]
            by_cases hs : s < n^2
            · have hF : ∀ v, nextActive (wN ω) v (s+1) = if nextActive (wN ω) v s ≤ s ∧
                  ((ω ⟨s,hs⟩).1 = true ∧ v ∈ (ω ⟨s,hs⟩).2.2) then s + n else nextActive (wN ω) v s := by
                intro v; rw [F4, dif_pos hs]
              simp only [hs, dif_pos]
              by_cases he : (st ω s).1 ≤ s
              · rw [if_pos he]
                by_cases hAr : (ω ⟨s,hs⟩).1 = true
                · rw [if_pos hAr]
                  refine ⟨by simp, fun _ => ?_⟩
                  simp only
                  rw [hK, if_pos hAr]
                  apply Finset.card_le_card
                  intro v hv
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                  rw [hF v, if_pos ⟨hv.2, hAr, hv.1⟩]
                · rw [if_neg hAr]
                  exact ⟨by omega, fun h => absurd h (by omega)⟩
              · rw [if_neg he]
                push_neg at he
                refine ⟨by simp only; omega, fun h1 => ?_⟩
                simp only
                have hb := ih2 he
                set e := (st ω s).1 with he_def
                set I := Finset.univ.filter (fun v => e ≤ nextActive (wN ω) v s) with hI
                set J := if (ω ⟨s,hs⟩).1 = true then (ω ⟨s,hs⟩).2.2.filter
                  (fun v => nextActive (wN ω) v s ≤ s) else ∅ with hJ
                have hKJ : K ⟨s,hs⟩ ω = J.card := by
                  rw [hK, hJ]; split_ifs <;> simp
                have hdisj : Disjoint I J := by
                  rw [Finset.disjoint_left]
                  intro v hvI hvJ
                  simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hvI
                  rw [hJ] at hvJ
                  split_ifs at hvJ
                  · simp only [Finset.mem_filter] at hvJ; omega
                  · simp at hvJ
                have hsub : I ∪ J ⊆ Finset.univ.filter (fun v => e ≤ nextActive (wN ω) v (s+1)) := by
                  intro v hv
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [hF v]
                  rcases Finset.mem_union.mp hv with hv | hv
                  · simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hv
                    rw [if_neg (by omega)]; exact hv
                  · rw [hJ] at hv
                    split_ifs at hv with hAr
                    · simp only [Finset.mem_filter] at hv
                      rw [if_pos ⟨hv.2, hAr, hv.1⟩]; omega
                    · simp at hv
                calc (st ω s).2 + K ⟨s,hs⟩ ω ≤ I.card + J.card := by rw [hKJ]; omega
                  _ = (I ∪ J).card := (Finset.card_union_of_disjoint hdisj).symm
                  _ ≤ _ := Finset.card_le_card hsub
            · simp only [hs, dif_neg, not_false_eq_true]
              have hF : ∀ v, nextActive (wN ω) v (s+1) = nextActive (wN ω) v s := by
                intro v; rw [F4, dif_neg hs]
              simp only [hF]
              exact ⟨by omega, fun h => ih2 (by omega)⟩
        have S3 : ∀ ω (t : Fin (n^2)) (X : Finset (Fin n)), (t:ℕ) < (st ω t).1 →
            (X.filter (fun v => nextActive (wN ω) v t ≤ t)).card + (st ω t).2 ≤ n := by
          intro ω t X ht
          have hb := (S2 ω t).2 ht
          have hdisj : Disjoint (Finset.univ.filter (fun v => nextActive (wN ω) v t ≤ t))
              (Finset.univ.filter (fun v => (st ω t).1 ≤ nextActive (wN ω) v t)) := by
            rw [Finset.disjoint_left]
            intro v h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            omega
          have h1 : (X.filter (fun v => nextActive (wN ω) v t ≤ t)).card ≤
              (Finset.univ.filter (fun v => nextActive (wN ω) v t ≤ t)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
          have h2 := Finset.card_union_of_disjoint hdisj
          have h3 := Finset.card_le_univ ((Finset.univ.filter (fun v => nextActive (wN ω) v t ≤ t)) ∪
              (Finset.univ.filter (fun v => (st ω t).1 ≤ nextActive (wN ω) v t)))
          simp only [Fintype.card_fin] at h3
          omega
        obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (6678/10000) / (2 * (n:ℝ) - 1) := ⟨_, rfl⟩
        have hα0 : 0 ≤ α := by rw [hα]; apply div_nonneg (by norm_num); linarith only [hn1]
        have hαeq : α * (2 - 1/(n:ℝ)) = (6678/10000) * (1/(n:ℝ)) := by
          have h2n : (2*(n:ℝ) - 1) ≠ 0 := by linarith only [hn1]
          have hn0 : (n:ℝ) ≠ 0 := by linarith only [hn1]
          rw [hα]; field_simp
        obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℕ → (Fin (n^2) → Bool × (Fin n → Bool) × Finset (Fin n)) → ℝ, ∀ s ω,
            Ψ s ω = (1 - (1 - 1/(n:ℝ))^((st ω s).1 - s)) * H (n - (st ω s).2) +
              α * ((n:ℝ)^2 - max (s:ℝ) ((st ω s).1 : ℝ)) := ⟨_, fun _ _ => rfl⟩
        obtain ⟨c, hc⟩ : ∃ c : Fin (n^2) → (Fin (n^2) → Bool × (Fin n → Bool) × Finset (Fin n)) → ℝ, ∀ t ω,
            c t ω = if (respondents (wN ω) t).Nonempty then 1 else 0 := ⟨_, fun _ _ => rfl⟩
        have hβ0 : (0:ℝ) ≤ 1 - 1/(n:ℝ) := hp1
        have hβ1 : (1 - 1/(n:ℝ)) ≤ 1 := by linarith only [hp0]
        have hPR1 : ∑ R : Fin n → Bool, (∏ v, if R v = true then 1/(n:ℝ) else 1 - 1/(n:ℝ)) = 1 := by
          rw [← Fintype.prod_sum (fun _ c => if c = true then 1/(n:ℝ) else 1 - 1/(n:ℝ))]
          simp
        have hκsplit : ∀ t ω (A : Bool) (R : Fin n → Bool) (X : Finset (Fin n)), κ t ω (A, R, X) =
            (if A then 1/(n:ℝ) else 1 - 1/(n:ℝ)) * (∏ v, if R v then 1/(n:ℝ) else 1 - 1/(n:ℝ)) *
              π.rule t (observe (φa (Function.update ω t (A, fun _ => false, ∅)))
                (fun u => (Function.update ω t (A, fun _ => false, ∅) u).2.2) t) X := by
          intro t ω A R X
          rw [hκ, hobsx t ω (A, R, X) (A, fun _ => false, ∅) rfl]
        have hκ1 : ∀ t ω, ∑ x, κ t ω x = 1 := by
          intro t ω
          have hA' : ∀ A, ∑ y : (Fin n → Bool) × Finset (Fin n), κ t ω (A, y) = (if A then 1/(n:ℝ) else 1 - 1/(n:ℝ)) := by
            intro A
            rw [Fintype.sum_prod_type]
            simp only [hκsplit]
            simp_rw [← Finset.mul_sum, π.rule_sum_one, mul_one, ← Finset.mul_sum, hPR1, mul_one]
          rw [Fintype.sum_prod_type]
          simp only [hA', Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
          ring
        have hloc : ∀ (t : Fin (n^2)) ω, ∑ x, κ t ω x * (c t (Function.update ω t x) +
            Ψ ((t:ℕ)+1) (Function.update ω t x)) ≤ Ψ (t:ℕ) ω := by
          intro t ω
          obtain ⟨e, he⟩ : ∃ e, e = (st ω t).1 := ⟨_, rfl⟩
          obtain ⟨b, hb⟩ : ∃ b, b = (st ω t).2 := ⟨_, rfl⟩
          have hna : ∀ x v, nextActive (wN (Function.update ω t x)) v t = nextActive (wN ω) v t := by
            intro x v
            exact D1 _ _ v t (fun u hu => Function.update_of_ne (ne_of_lt (Fin.lt_def.mpr hu)) _ _)
          have hstt : ∀ x, st (Function.update ω t x) t = st ω t := by
            intro x
            exact S1 t _ _ (fun u hu => Function.update_of_ne (ne_of_lt (Fin.lt_def.mpr hu)) _ _)
          have hKx : ∀ x : Bool × (Fin n → Bool) × Finset (Fin n), K t (Function.update ω t x) =
              if x.1 then (x.2.2.filter (fun v => nextActive (wN ω) v t ≤ t)).card else 0 := by
            intro x
            rw [hK, Function.update_self]
            simp only [hna]
          have hst1 : ∀ x : Bool × (Fin n → Bool) × Finset (Fin n), st (Function.update ω t x) ((t:ℕ)+1) =
              if e ≤ t then (if x.1 then ((t:ℕ) + n, (x.2.2.filter (fun v => nextActive (wN ω) v t ≤ t)).card)
                else (e, b)) else (e, b + if x.1 then (x.2.2.filter (fun v => nextActive (wN ω) v t ≤ t)).card else 0) := by
            intro x
            rw [hstS, dif_pos t.isLt]
            simp only [Fin.eta, hstt, Function.update_self, hKx]
            subst he hb
            split_ifs <;> rfl
          have hcx : ∀ x : Bool × (Fin n → Bool) × Finset (Fin n), c t (Function.update ω t x) =
              if x.1 = true then (if ∃ v ∈ x.2.2.filter (fun v => nextActive (wN ω) v t ≤ t), x.2.1 v = true then 1 else 0)
                else 0 := by
            intro x
            rw [hc, F5]
            simp only [Function.update_self, hna]
            by_cases hx : x.1 = true
            · rw [if_pos hx]
              apply if_congr _ rfl rfl
              simp only [Finset.filter_nonempty_iff, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨v, h1, _, h3, h4⟩; exact ⟨v, ⟨h3, h1⟩, h4⟩
              · rintro ⟨v, ⟨h3, h1⟩, h4⟩; exact ⟨v, h1, hx, h3, h4⟩
            · rw [if_neg hx, if_neg]
              rintro ⟨v, hv⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              exact hx hv.2.1
          obtain ⟨G, hG⟩ : ∃ G : Bool → Finset (Fin n) → ℝ, ∀ A X, G A X =
              (if A then 1 - (1 - 1/(n:ℝ))^((X.filter (fun v => nextActive (wN ω) v t ≤ t)).card) else 0) +
              Ψ ((t:ℕ)+1) (Function.update ω t (A, fun _ => false, X)) := ⟨_, fun _ _ => rfl⟩
          have hΨR : ∀ A R X, Ψ ((t:ℕ)+1) (Function.update ω t (A, R, X)) =
              Ψ ((t:ℕ)+1) (Function.update ω t (A, fun _ => false, X)) := by
            intro A R X
            rw [hΨ, hΨ, hst1, hst1]
          have hsum : ∑ x, κ t ω x * (c t (Function.update ω t x) + Ψ ((t:ℕ)+1) (Function.update ω t x)) =
              ∑ A : Bool, ∑ X : Finset (Fin n), (if A then 1/(n:ℝ) else 1 - 1/(n:ℝ)) *
                π.rule t (observe (φa (Function.update ω t (A, fun _ => false, ∅)))
                  (fun u => (Function.update ω t (A, fun _ => false, ∅) u).2.2) t) X * G A X := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun X _ => ?_
            simp only [hκsplit, hcx, hΨR, hG]
            have : ∀ R : Fin n → Bool, (if A then 1/(n:ℝ) else 1 - 1/(n:ℝ)) * (∏ v, if R v then 1/(n:ℝ) else 1 - 1/(n:ℝ)) *
                π.rule t (observe (φa (Function.update ω t (A, fun _ => false, ∅)))
                  (fun u => (Function.update ω t (A, fun _ => false, ∅) u).2.2) t) X *
                ((if A = true then (if ∃ v ∈ X.filter (fun v => nextActive (wN ω) v t ≤ t), R v = true then 1 else 0) else 0) +
                  Ψ ((t:ℕ)+1) (Function.update ω t (A, fun _ => false, X))) =
                (if A then 1/(n:ℝ) else 1 - 1/(n:ℝ)) * π.rule t (observe (φa (Function.update ω t (A, fun _ => false, ∅)))
                  (fun u => (Function.update ω t (A, fun _ => false, ∅) u).2.2) t) X *
                ((∏ v, if R v then 1/(n:ℝ) else 1 - 1/(n:ℝ)) *
                  (if A = true then (if ∃ v ∈ X.filter (fun v => nextActive (wN ω) v t ≤ t), R v = true then 1 else 0) else 0) +
                 Ψ ((t:ℕ)+1) (Function.update ω t (A, fun _ => false, X)) * (∏ v, if R v then 1/(n:ℝ) else 1 - 1/(n:ℝ))) := by
              intro R; ring
            rw [Finset.sum_congr rfl fun R _ => this R, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hPR1]
            congr 1
            cases A
            · simp
            · simp only [if_true]
              rw [hRsum]; ring
          rw [hsum]
          have hbound : ∀ (A : Bool) (M : ℝ), (∀ X, G A X ≤ M) → ∑ X : Finset (Fin n),
              (if A then 1/(n:ℝ) else 1 - 1/(n:ℝ)) * π.rule t (observe (φa (Function.update ω t (A, fun _ => false, ∅)))
                  (fun u => (Function.update ω t (A, fun _ => false, ∅) u).2.2) t) X * G A X ≤
              (if A then 1/(n:ℝ) else 1 - 1/(n:ℝ)) * M := by
            intro A M hM
            have hmA : 0 ≤ (if A then 1/(n:ℝ) else 1 - 1/(n:ℝ)) := by split_ifs <;> assumption
            calc _ ≤ ∑ X : Finset (Fin n), (if A then 1/(n:ℝ) else 1 - 1/(n:ℝ)) *
                  π.rule t (observe (φa (Function.update ω t (A, fun _ => false, ∅)))
                  (fun u => (Function.update ω t (A, fun _ => false, ∅) u).2.2) t) X * M :=
                  Finset.sum_le_sum (fun X _ => mul_le_mul_of_nonneg_left (hM X)
                    (mul_nonneg hmA (π.rule_nonneg _ _ _)))
              _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, π.rule_sum_one]; ring
          have hqn : (1/(n:ℝ)) * n = 1 := by field_simp
          have hΨt : Ψ (t:ℕ) ω = (1 - (1 - 1/(n:ℝ))^(e - t)) * H (n - b) + α * ((n:ℝ)^2 - max (t:ℝ) (e:ℝ)) := by
            rw [hΨ, ← he, ← hb]
          have hGf : ∀ A X, G A X = (if A then 1 - (1 - 1/(n:ℝ))^((X.filter (fun v => nextActive (wN ω) v t ≤ t)).card) else 0) +
              ((1 - (1 - 1/(n:ℝ))^((if e ≤ t then (if A then ((t:ℕ) + n, (X.filter (fun v => nextActive (wN ω) v t ≤ t)).card)
                else (e, b)) else (e, b + if A then (X.filter (fun v => nextActive (wN ω) v t ≤ t)).card else 0)).1 - ((t:ℕ)+1))) *
                H (n - (if e ≤ t then (if A then ((t:ℕ) + n, (X.filter (fun v => nextActive (wN ω) v t ≤ t)).card)
                else (e, b)) else (e, b + if A then (X.filter (fun v => nextActive (wN ω) v t ≤ t)).card else 0)).2) +
                α * ((n:ℝ)^2 - max ((t:ℝ)+1) (((if e ≤ t then (if A then ((t:ℕ) + n, (X.filter (fun v => nextActive (wN ω) v t ≤ t)).card)
                else (e, b)) else (e, b + if A then (X.filter (fun v => nextActive (wN ω) v t ≤ t)).card else 0)).1 : ℕ) : ℝ))) := by
            intro A X
            rw [hG, hΨ, hst1]
            push_cast
            rfl
          rw [Fintype.sum_bool]
          by_cases het : e ≤ t
          · have hG0 : ∀ X, G false X ≤ α * ((n:ℝ)^2 - ((t:ℝ) + 1)) := by
              intro X
              rw [hGf]
              simp only [if_pos het, Bool.false_eq_true, if_false]
              rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, sub_self, zero_mul, zero_add, zero_add]
              rw [max_eq_left (by exact_mod_cast (by omega : e ≤ (t:ℕ) + 1))]
            have hG1 : ∀ X, G true X ≤ 6678/10000 + α * ((n:ℝ)^2 - ((t:ℝ) + n)) := by
              intro X
              rw [hGf]
              simp only [if_pos het, if_true]
              have hKn : (X.filter (fun v => nextActive (wN ω) v t ≤ t)).card ≤ n := by
                have := Finset.card_le_univ (X.filter (fun v => nextActive (wN ω) v t ≤ t))
                simpa using this
              have h1 := hC2 _ hKn
              rw [show (t:ℕ) + n - ((t:ℕ) + 1) = n - 1 by omega]
              rw [max_eq_right (by push_cast; linarith only [hn1])]
              push_cast
              linarith only [h1]
            refine le_trans (add_le_add (hbound true _ hG1) (hbound false _ hG0)) ?_
            rw [hΨt, Nat.sub_eq_zero_of_le het, pow_zero, sub_self, zero_mul, zero_add,
              max_eq_left (by exact_mod_cast het)]
            simp only [if_true, Bool.false_eq_true, if_false]
            apply le_of_eq
            linear_combination (-1:ℝ) * hαeq - α * hqn
          · push_neg at het
            have hen : e ≤ (t:ℕ) + n := by rw [he]; exact (S2 ω t).1
            have hq0 : 0 ≤ 1 - (1 - 1/(n:ℝ))^(e - ((t:ℕ)+1)) := by
              rw [sub_nonneg]; exact pow_le_one₀ hβ0 hβ1
            have hqQ : 1 - (1 - 1/(n:ℝ))^(e - ((t:ℕ)+1)) ≤ 1 - (1 - 1/(n:ℝ))^(n-1) := by
              have := pow_le_pow_of_le_one hβ0 hβ1 (show e - ((t:ℕ)+1) ≤ n - 1 by omega)
              linarith only [this]
            have hG0 : ∀ X, G false X ≤ (1 - (1 - 1/(n:ℝ))^(e - ((t:ℕ)+1))) * H (n - b) + α * ((n:ℝ)^2 - e) := by
              intro X
              rw [hGf]
              simp only [if_neg (not_le.mpr het), Bool.false_eq_true, if_false, add_zero, zero_add]
              rw [max_eq_right (by exact_mod_cast (show (t:ℕ) + 1 ≤ e by omega))]
            have hG1 : ∀ X, G true X ≤ H (n - b) + α * ((n:ℝ)^2 - e) := by
              intro X
              rw [hGf]
              simp only [if_neg (not_le.mpr het), if_true]
              rw [max_eq_right (by exact_mod_cast (show (t:ℕ) + 1 ≤ e by omega))]
              have hS3 := S3 ω t X (by rw [← he]; exact het)
              rw [← hb] at hS3
              have h1 := hC1 (n - b) (X.filter (fun v => nextActive (wN ω) v t ≤ t)).card (by omega) (by omega)
                _ hq0 hqQ
              rw [show n - (b + (X.filter (fun v => nextActive (wN ω) v t ≤ t)).card) =
                n - b - (X.filter (fun v => nextActive (wN ω) v t ≤ t)).card by omega]
              linarith only [h1]
            refine le_trans (add_le_add (hbound true _ hG1) (hbound false _ hG0)) ?_
            rw [hΨt, max_eq_right (by exact_mod_cast het.le)]
            simp only [if_true, Bool.false_eq_true, if_false]
            rw [show e - (t:ℕ) = (e - ((t:ℕ)+1)) + 1 by omega, pow_succ]
            apply le_of_eq
            ring
        have hcpast : ∀ t ω ω', (∀ u, u ≤ t → ω u = ω' u) → c t ω = c t ω' := by
          intro t ω ω' h
          have hD : ∀ v, nextActive (wN ω) v t = nextActive (wN ω') v t :=
            fun v => D1 ω ω' v t (fun u hu => h u (le_of_lt (Fin.lt_def.mpr hu)))
          rw [hc, hc, F5, F5, h t le_rfl]
          simp only [hD]
        have hΨpast : ∀ s ω ω', (∀ u : Fin (n^2), (u:ℕ) < s → ω u = ω' u) → Ψ s ω = Ψ s ω' := by
          intro s ω ω' h; rw [hΨ, hΨ, S1 s ω ω' h]
        have main := LS (n^2) (false, fun _ => false, ∅) κ hκ0 hκ1 hκpast c hcpast Ψ hΨpast hloc
        have hW1 := LS (n^2) (false, fun _ => false, ∅) κ hκ0 hκ1 hκpast (fun _ _ => 0) (fun _ _ _ _ => rfl)
          (fun _ _ => 1) (fun _ _ _ _ => rfl) (by intro t ω; simp [hκ1])
        simp only [Finset.sum_const_zero, zero_add, mul_one] at hW1
        have hΨ0 : Ψ 0 (fun _ => (false, fun _ => false, ∅)) = α * (n:ℝ)^2 := by
          rw [hΨ, hst0]; simp
        have hΨT : ∀ ω, -(α * n) ≤ Ψ (n^2) ω := by
          intro ω
          rw [hΨ]
          have h1 : 0 ≤ (1 - (1 - 1/(n:ℝ))^((st ω (n^2)).1 - n^2)) * H (n - (st ω (n^2)).2) := by
            apply mul_nonneg _ (hH0 _)
            rw [sub_nonneg]; exact pow_le_one₀ hβ0 hβ1
          have h2 : ((st ω (n^2)).1 : ℝ) ≤ (n^2 : ℕ) + n := by exact_mod_cast (S2 ω (n^2)).1
          have h3 : max ((n^2 : ℕ) : ℝ) ((st ω (n^2)).1 : ℝ) ≤ (n:ℝ)^2 + n := by
            apply max_le <;> push_cast at h2 ⊢ <;> linarith only [h2, hn1]
          push_cast at h3 ⊢
          have h4 := mul_le_mul_of_nonneg_left h3 hα0
          linarith only [h1, h4]
        have hWnn : ∀ ω, 0 ≤ ∏ t, κ t ω (ω t) := fun ω => Finset.prod_nonneg fun t _ => hκ0 _ _ _
        have hcc : ∀ ω, completedCount (wN ω) = ∑ t, c t ω := by
          intro ω; unfold completedCount; simp only [hc]
        have hfin : polValue (instanceI3 n hn) π ≤ α * ((n:ℝ)^2 + n) := by
          rw [hpol]
          simp only [hcc]
          rw [hΨ0] at main
          have h4 : ∑ ω, (∏ t, κ t ω (ω t)) * (-(α * n)) ≤ ∑ ω, (∏ t, κ t ω (ω t)) * Ψ (n^2) ω :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hΨT ω) (hWnn ω)
          rw [← Finset.sum_mul] at h4
          have h5 : ∑ ω, (∏ t, κ t ω (ω t)) * (∑ t, c t ω + Ψ (n^2) ω) =
              ∑ ω, (∏ t, κ t ω (ω t)) * (∑ t, c t ω) + ∑ ω, (∏ t, κ t ω (ω t)) * Ψ (n^2) ω := by
            rw [← Finset.sum_add_distrib]; simp only [mul_add]
          have hαn : 0 ≤ α * n := mul_nonneg hα0 (by linarith only [hn1])
          have h6 := mul_le_mul_of_nonneg_right hW1 hαn
          linarith only [main, h5, h4, h6]
        have hnn : (10000:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right _ _) hN)
        have hfin2 : α * ((n:ℝ)^2 + n) ≤ 334/1000 * n := by
          rw [hα, div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hn1])]
          have h7 : 0 ≤ (n:ℝ) * (2/10000 * n - 10018/10000) := mul_nonneg (by linarith only [hnn]) (by linarith only [hnn])
          nlinarith only [h7]
        calc polValue (instanceI3 n hn) π ≤ 334/1000 * n := le_trans hfin hfin2
          _ ≤ 334/1000 * lpValue (instanceI3 n hn) := by linarith only [hlp]
