-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.circuits_give_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:33:24.415083+00:00
-- url     : https://prove2.me/submissions/18571335-6a26-4d00-b808-6e698f97b5f1

import Mathlib
import Definitions.hex_15.hex_b0.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Sim
import Definitions.hex_49.hex_12.Def_SubsetSumPartialMatch_SubsetSum_Circuit
import Theorems.hex_48.hex_33.Thm_SubsetSumPartialMatch_SubsetSum_uniform_edge_listing

-- ===== part A =====
/-! C33 part A: counted loops and a frame-to-frame copy loop. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace C33

/-- Counted loop: `while mem[rn] > 0 do (B; mem[rn] := mem[rn] - mem[r1])`. -/
def loopB (rn r1 : ℕ) (B : Block) : Block :=
  Block.while rn (B.seq (Block.straight [Instr.sub rn rn r1]))

theorem loopB_noRand {rn r1 : ℕ} {B : Block} (h : B.NoRand) : (loopB rn r1 B).NoRand :=
  (h.seq (Block.noRand_straight (by simp))).while

/-- Overhead per iteration of `loopB` besides the body. -/
def loopCost (rn r1 n : ℕ) : ℕ := 3 * (adrLen rn + adrLen r1 + wordLen (n : ℤ)) + 5

theorem spec_loopB {ω : ℕ → Bool} {rn r1 : ℕ} {B : Block} (hr : rn ≠ r1) (n : ℕ)
    (I : Config → ℕ → Config → Prop) (C : ℕ)
    (hI : ∀ c₀ k c c', I c₀ k c → (∀ a, a ≠ rn → c'.mem a = c.mem a) → c'.coins = c.coins →
      I c₀ k c')
    (hbody : ∀ c₀ k, k < n → Spec ω B
      (fun c => I c₀ k c ∧ c.mem rn = ((n - k : ℕ) : ℤ) ∧ c.mem r1 = 1)
      (fun c c' => I c₀ (k + 1) c' ∧ c'.mem rn = c.mem rn ∧ c'.mem r1 = 1 ∧
        c'.coins = c.coins ∧ c'.cost ≤ c.cost + C)) :
    Spec ω (loopB rn r1 B) (fun c => I c 0 c ∧ c.mem rn = n ∧ c.mem r1 = 1)
      (fun c c' => I c n c' ∧ c'.mem rn = 0 ∧ c'.mem r1 = 1 ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + n * (C + loopCost rn r1 n) + (adrLen rn + 3)) := by
  have hw := spec_while (ω := ω) (r := rn) (B := B.seq (Block.straight [Instr.sub rn rn r1]))
    (fun c => I c 0 c ∧ c.mem rn = n ∧ c.mem r1 = 1)
    (fun c₀ c => ∃ k ≤ n, I c₀ k c ∧ c.mem rn = ((n - k : ℕ) : ℤ) ∧ c.mem r1 = 1 ∧
      c.coins = c₀.coins ∧ c.cost ≤ c₀.cost + k * (C + loopCost rn r1 n))
    (fun _ c => (c.mem rn).toNat)
    (fun c _ ⟨h1, h2, h3⟩ => ⟨0, Nat.zero_le _, h1, by simpa using h2, h3, rfl, by simp⟩)
    (by
      intro c₀ c _ ⟨k, hk, hIk, hrn, hr1, hco, hcost⟩ hpos
      have hkn : k < n := by
        rw [hrn] at hpos; have : 0 < n - k := by exact_mod_cast hpos
        omega
      refine (spec_seq (hbody c₀ k hkn)
        (spec_straight ω [Instr.sub rn rn r1] (by simp [Instr.NonJump]))
        (fun _ _ _ _ _ _ => trivial)).conseq ?_ ?_
      · intro c₁ _ hc₁
        subst hc₁
        exact ⟨hI c₀ k c _ hIk (fun _ _ => rfl) rfl, by simpa using hrn, by simpa using hr1⟩
      · intro c₁ c₂ _ _ hc₁ ⟨c', _, ⟨hI', hrn', hr1', hco', hcost'⟩, hc₂⟩
        subst hc₁ hc₂
        simp only [Config.tick_mem, Config.tick_coins, Config.tick_cost] at hrn' hco' hcost'
        have hm : ∀ a, a ≠ rn → ({ execs [Instr.sub rn rn r1] ω c' with pc := 0 }.tick 1).mem a =
            c'.mem a := by
          intro a ha; simp [execs, exec, Config.write, Function.update_of_ne ha]
        have hrn2 : ({ execs [Instr.sub rn rn r1] ω c' with pc := 0 }.tick 1).mem rn =
            ((n - (k + 1) : ℕ) : ℤ) := by
          simp [execs, exec, Config.write, hrn', hrn, hr1']; omega
        refine ⟨⟨k + 1, hkn, hI c₀ (k + 1) c' _ hI' hm (by simp [execs, exec, Config.write]),
          hrn2, ?_, ?_, ?_⟩, ?_⟩
        · rw [hm r1 (Ne.symm hr), hr1']
        · simp [execs, exec, Config.write, hco', hco]
        · simp only [execs, exec, Config.write, Config.tick_cost, hrn', hrn, hr1', wordLen_one]
          simp only [Config.tick_cost, testCost, hrn] at hcost'
          have hw1 : wordLen (((n - k : ℕ) : ℤ)) ≤ wordLen (n : ℤ) := wordLen_mono (by simp)
          have : loopCost rn r1 n = 3 * (adrLen rn + adrLen r1 + wordLen (n : ℤ)) + 5 := rfl
          have e : (k + 1) * (C + loopCost rn r1 n) = k * (C + loopCost rn r1 n) +
            (C + loopCost rn r1 n) := by ring
          rw [e]
          omega
        · rw [hrn2, hrn]; simp; omega)
  refine hw.conseq (fun _ _ h => h) ?_
  intro c c' _ _ _ ⟨cf, _, ⟨k, hk, hIk, hrn, hr1, hco, hcost⟩, hle, hc'⟩
  subst hc'
  have hkn : k = n := by
    rw [hrn] at hle; have : n - k ≤ 0 := by exact_mod_cast hle
    omega
  subst hkn
  refine ⟨hI c k cf _ hIk (fun _ _ => rfl) rfl, by simpa using hrn, by simpa using hr1,
    by simpa using hco, ?_⟩
  simp only [Config.tick_cost, testCost, hrn, Nat.sub_self, Nat.cast_zero, wordLen_zero]
  omega

/-! ## word-length helpers -/

theorem wl_le {x : ℤ} {M : ℕ} (h0 : 0 ≤ x) (h : x ≤ M) : wordLen x ≤ wordLen (M : ℤ) :=
  wordLen_mono (by omega)

theorem wl_nat_le {x M : ℕ} (h : x ≤ M) : wordLen (x : ℤ) ≤ wordLen (M : ℤ) :=
  wordLen_mono (by simpa using h)

theorem adrLen_le_6 {d : ℕ} (h : d < 32) : adrLen d ≤ 6 := by
  have : adrLen d ≤ adrLen 31 := adrLen_mono (by omega)
  have h31 : adrLen 31 = 6 := by decide
  omega

/-! ## Copy loop
Registers: 4 = 1, 16 = t, 22 = s0, 23 = d0, 24 = Ks, 25 = js, 10 = Kd, 26 = jd, counter 14,
temps 17, 18, 19. Copies `frameAddr Ks js (s0+t)` to `frameAddr Kd jd (d0+t)` for `t < cnt`. -/

def copyIs : List Instr := [
  .add 17 22 16, .add 17 17 4, .mul 17 17 24, .add 17 17 25, .load 18 17,
  .add 19 23 16, .add 19 19 4, .mul 19 19 10, .add 19 19 26, .store 19 18,
  .add 16 16 4 ]

def copyLoop : Block := loopB 14 4 (Block.straight copyIs)

theorem copyLoop_noRand : copyLoop.NoRand :=
  loopB_noRand (Block.noRand_straight (by simp [copyIs]))

theorem copyIs_nonJump : ∀ i ∈ copyIs, i.NonJump := by simp [copyIs, Instr.NonJump]

/-- The copy body on concrete register values. -/
theorem copyIs_exec (ω : ℕ → Bool) (c : Config) (t s0 d0 Ks js Kd jd : ℕ) (h4 : c.mem 4 = 1)
    (h16 : c.mem 16 = t) (h22 : c.mem 22 = s0) (h23 : c.mem 23 = d0) (h24 : c.mem 24 = Ks)
    (h25 : c.mem 25 = js) (h10 : c.mem 10 = Kd) (h26 : c.mem 26 = jd)
    (hs : 32 ≤ frameAddr Ks js (s0 + t)) (hd : 32 ≤ frameAddr Kd jd (d0 + t)) (W : ℕ)
    (hW : frameAddr Ks js (s0 + t) + frameAddr Kd jd (d0 + t) ≤ W) (hKs : 1 ≤ Ks)
    (hKd : 1 ≤ Kd) :
    (execs copyIs ω c).mem =
      Function.update (Function.update (Function.update (Function.update (Function.update
        c.mem 17 (frameAddr Ks js (s0 + t))) 18 (c.mem (frameAddr Ks js (s0 + t))))
        19 (frameAddr Kd jd (d0 + t))) (frameAddr Kd jd (d0 + t))
        (c.mem (frameAddr Ks js (s0 + t)))) 16 (t + 1) ∧
    (execs copyIs ω c).coins = c.coins ∧
    (execs copyIs ω c).cost ≤ c.cost + 300 * wordLen (W : ℤ) * wordLen (W : ℤ) +
      2 * wordLen (c.mem (frameAddr Ks js (s0 + t))) := by
  have e1 : ((s0:ℤ) + t + 1) * Ks + js = (frameAddr Ks js (s0+t) : ℕ) := by simp [frameAddr]
  have e2 : ((d0:ℤ) + t + 1) * Kd + jd = (frameAddr Kd jd (d0+t) : ℕ) := by simp [frameAddr]
  have hs17 : frameAddr Ks js (s0 + t) ≠ 17 := by omega
  have hd16 : frameAddr Kd jd (d0 + t) ≠ 16 := by omega
  have hd17 : frameAddr Kd jd (d0 + t) ≠ 17 := by omega
  have hd18 : frameAddr Kd jd (d0 + t) ≠ 18 := by omega
  have hd19 : frameAddr Kd jd (d0 + t) ≠ 19 := by omega
  have hd16' : 16 ≠ frameAddr Kd jd (d0 + t) := by omega
  have hd4' : 4 ≠ frameAddr Kd jd (d0 + t) := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [copyIs, execs, exec, Config.write, h4, h16, h22, h23, h24, h25, h10, h26]
    simp [Function.update_apply, h4, h16, h22, h23, h24, h25, h10, h26, e1, e2, hs17, hd16', hd4']
  · simp [copyIs, execs, exec, Config.write]
  · have hFs : frameAddr Ks js (s0 + t) ≤ W := by omega
    have hFd : frameAddr Kd jd (d0 + t) ≤ W := by omega
    have fs : (s0 + t + 1) * Ks + js = frameAddr Ks js (s0 + t) := rfl
    have fd : (d0 + t + 1) * Kd + jd = frameAddr Kd jd (d0 + t) := rfl
    have b1 : ∀ x : ℕ, x ≤ frameAddr Ks js (s0 + t) → wordLen (x : ℤ) ≤ wordLen (W : ℤ) :=
      fun x hx => wl_nat_le (by omega)
    have b2 : ∀ x : ℕ, x ≤ frameAddr Kd jd (d0 + t) → wordLen (x : ℤ) ≤ wordLen (W : ℤ) :=
      fun x hx => wl_nat_le (by omega)
    have hst : s0 + t + 1 ≤ frameAddr Ks js (s0 + t) := by
      rw [← fs]; nlinarith
    have hdt : d0 + t + 1 ≤ frameAddr Kd jd (d0 + t) := by
      rw [← fd]; nlinarith
    have hKs' : Ks ≤ frameAddr Ks js (s0 + t) := by rw [← fs]; nlinarith
    have hKd' : Kd ≤ frameAddr Kd jd (d0 + t) := by rw [← fd]; nlinarith
    have hjs : js ≤ frameAddr Ks js (s0 + t) := by rw [← fs]; omega
    have hjd : jd ≤ frameAddr Kd jd (d0 + t) := by rw [← fd]; omega
    have hm1 : (s0 + t + 1) * Ks ≤ frameAddr Ks js (s0 + t) := by rw [← fs]; omega
    have hm2 : (d0 + t + 1) * Kd ≤ frameAddr Kd jd (d0 + t) := by rw [← fd]; omega
    have w1 := b1 s0 (by omega); have w2 := b1 t (by omega); have w3 := b1 (s0 + t) (by omega)
    have w4 := b1 (s0 + t + 1) hst; have w5 := b1 Ks hKs'; have w6 := b1 _ hm1
    have w7 := b1 js hjs; have w8 := b1 _ le_rfl
    have v1 := b2 d0 (by omega); have v2 := b2 t (by omega); have v3 := b2 (d0 + t) (by omega)
    have v4 := b2 (d0 + t + 1) hdt; have v5 := b2 Kd hKd'; have v6 := b2 _ hm2
    have v7 := b2 jd hjd; have v8 := b2 _ le_rfl
    have v9 := b2 (t + 1) (by omega)
    push_cast at w1 w2 w3 w4 w5 w6 w7 w8 v1 v2 v3 v4 v5 v6 v7 v8 v9
    simp only [copyIs, execs, exec, Config.write, h4, h16, h22, h23, h24, h25, h10, h26]
    simp [Function.update_apply, h4, h16, h22, h23, h24, h25, h10, h26, e1, e2, hs17, hd16', hd4']
    have a17 : adrLen 17 ≤ 6 := adrLen_le_6 (by norm_num)
    have a22 : adrLen 22 ≤ 6 := adrLen_le_6 (by norm_num)
    have a16 : adrLen 16 ≤ 6 := adrLen_le_6 (by norm_num)
    have a4 : adrLen 4 ≤ 6 := adrLen_le_6 (by norm_num)
    have a24 : adrLen 24 ≤ 6 := adrLen_le_6 (by norm_num)
    have a25 : adrLen 25 ≤ 6 := adrLen_le_6 (by norm_num)
    have a18 : adrLen 18 ≤ 6 := adrLen_le_6 (by norm_num)
    have a19 : adrLen 19 ≤ 6 := adrLen_le_6 (by norm_num)
    have a23 : adrLen 23 ≤ 6 := adrLen_le_6 (by norm_num)
    have a10 : adrLen 10 ≤ 6 := adrLen_le_6 (by norm_num)
    have a26 : adrLen 26 ≤ 6 := adrLen_le_6 (by norm_num)
    have hW1 : 1 ≤ wordLen (W : ℤ) := one_le_wordLen _
    have p1 : wordLen ((s0:ℤ) + t + 1) * wordLen (Ks : ℤ) ≤ wordLen (W:ℤ) * wordLen (W:ℤ) :=
      Nat.mul_le_mul w4 w5
    have p2 : wordLen ((d0:ℤ) + t + 1) * wordLen (Kd : ℤ) ≤ wordLen (W:ℤ) * wordLen (W:ℤ) :=
      Nat.mul_le_mul v4 v5
    have hWW : wordLen (W:ℤ) ≤ wordLen (W:ℤ) * wordLen (W:ℤ) := Nat.le_mul_of_pos_left _ hW1
    linarith

/-- Specification of the copy loop. -/
theorem spec_copyLoop (ω : ℕ → Bool) (cnt s0 d0 Ks js Kd jd W Wv : ℕ)
    (hKs : 1 ≤ Ks) (hKd : 1 ≤ Kd)
    (hs : ∀ t < cnt, 32 ≤ frameAddr Ks js (s0 + t))
    (hd : ∀ t < cnt, 32 ≤ frameAddr Kd jd (d0 + t))
    (hdisj : ∀ t < cnt, ∀ t' < cnt, frameAddr Ks js (s0 + t) ≠ frameAddr Kd jd (d0 + t'))
    (hW : ∀ t < cnt, frameAddr Ks js (s0 + t) + frameAddr Kd jd (d0 + t) ≤ W) :
    Spec ω copyLoop
      (fun c => c.mem 4 = 1 ∧ c.mem 16 = 0 ∧ c.mem 22 = s0 ∧ c.mem 23 = d0 ∧ c.mem 24 = Ks ∧
        c.mem 25 = js ∧ c.mem 10 = Kd ∧ c.mem 26 = jd ∧ c.mem 14 = cnt ∧
        ∀ t < cnt, wordLen (c.mem (frameAddr Ks js (s0 + t))) ≤ Wv)
      (fun c c' => (∀ t < cnt, c'.mem (frameAddr Kd jd (d0 + t)) = c.mem (frameAddr Ks js (s0 + t))) ∧
        (∀ a, a ≠ 14 → a ≠ 16 → a ≠ 17 → a ≠ 18 → a ≠ 19 →
          (∀ t < cnt, a ≠ frameAddr Kd jd (d0 + t)) → c'.mem a = c.mem a) ∧
        c'.mem 14 = 0 ∧ c'.mem 16 = cnt ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + cnt * ((300 * wordLen (W : ℤ) * wordLen (W : ℤ) + 2 * Wv) +
          loopCost 14 4 cnt) + (adrLen 14 + 3)) := by
  have hdinj : ∀ t t', frameAddr Kd jd (d0 + t) = frameAddr Kd jd (d0 + t') → t = t' := by
    intro t t' h; have := frameAddr_inj (by omega) h; omega
  let I : Config → ℕ → Config → Prop := fun c₀ k c =>
    c₀.mem 4 = 1 ∧ c₀.mem 22 = s0 ∧ c₀.mem 23 = d0 ∧ c₀.mem 24 = Ks ∧
    c₀.mem 25 = js ∧ c₀.mem 10 = Kd ∧ c₀.mem 26 = jd ∧
    (∀ t < cnt, wordLen (c₀.mem (frameAddr Ks js (s0 + t))) ≤ Wv) ∧
    k ≤ cnt ∧ c.mem 16 = k ∧ (∀ t < k, c.mem (frameAddr Kd jd (d0 + t)) = c₀.mem (frameAddr Ks js (s0 + t))) ∧
    (∀ a, a ≠ 14 → a ≠ 16 → a ≠ 17 → a ≠ 18 → a ≠ 19 →
      (∀ t < k, a ≠ frameAddr Kd jd (d0 + t)) → c.mem a = c₀.mem a) ∧ c.coins = c₀.coins
  have hL := spec_loopB (ω := ω) (rn := 14) (r1 := 4) (B := Block.straight copyIs) (by norm_num)
    cnt I (300 * wordLen (W : ℤ) * wordLen (W : ℤ) + 2 * Wv)
    (by
      intro c₀ k c c' ⟨r1, r2, r3, r4, r5, r6, r7, r8, hkc, h16, hcp, hfr, hco⟩ hm hco'
      refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, hkc, by rw [hm 16 (by norm_num), h16], fun t ht => ?_,
        fun a h14 h16' h17 h18 h19 ha => ?_, by rw [hco', hco]⟩
      · rw [hm _ (by have := hd t (by omega); omega)]; exact hcp t ht
      · rw [hm a h14]; exact hfr a h14 h16' h17 h18 h19 ha)
    (by
      intro c₀ k hk
      refine (spec_straight ω copyIs copyIs_nonJump).conseq (fun _ _ _ => trivial) ?_
      intro c c' _ _ ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, _, h16, hcp, hfr, hco⟩, h14, h4⟩ hc'
      subst hc'
      have reg : ∀ a, 20 ≤ a → a < 32 ∨ a = 10 → c.mem a = c₀.mem a := by
        intro a ha1 ha2
        apply hfr a <;> try omega
        intro t ht; have := hd t (by omega); omega
      have g22 := reg 22 (by norm_num) (by norm_num)
      have g23 := reg 23 (by norm_num) (by norm_num)
      have g24 := reg 24 (by norm_num) (by norm_num)
      have g25 := reg 25 (by norm_num) (by norm_num)
      have g26 := reg 26 (by norm_num) (by norm_num)
      have g10 : c.mem 10 = c₀.mem 10 := by
        apply hfr 10 <;> try norm_num
        intro t ht; have := hd t (by omega); omega
      obtain ⟨E1, E2, E3⟩ := copyIs_exec ω c k s0 d0 Ks js Kd jd h4 h16 (g22.trans r2)
        (g23.trans r3) (g24.trans r4) (g25.trans r5) (g10.trans r6) (g26.trans r7)
        (hs k hk) (hd k hk) W (hW k hk) hKs hKd
      have hsrc : c.mem (frameAddr Ks js (s0 + k)) = c₀.mem (frameAddr Ks js (s0 + k)) := by
        apply hfr <;> try (have := hs k hk; omega)
        intro t ht; exact hdisj k hk t (by omega)
      have hdk := hd k hk
      refine ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8, hk, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · simp only [E1]; simp
      · intro t ht
        simp only [E1]
        have hne16 : frameAddr Kd jd (d0 + t) ≠ 16 := by have := hd t (by omega); omega
        rw [Function.update_of_ne hne16]
        by_cases htk : t = k
        · subst htk; simp [hsrc]
        · have hne : frameAddr Kd jd (d0 + t) ≠ frameAddr Kd jd (d0 + k) :=
            fun e => htk (hdinj _ _ e)
          have h19 : frameAddr Kd jd (d0 + t) ≠ 19 := by have := hd t (by omega); omega
          have h18 : frameAddr Kd jd (d0 + t) ≠ 18 := by have := hd t (by omega); omega
          have h17 : frameAddr Kd jd (d0 + t) ≠ 17 := by have := hd t (by omega); omega
          rw [Function.update_of_ne hne, Function.update_of_ne h19, Function.update_of_ne h18,
            Function.update_of_ne h17]
          exact hcp t (by omega)
      · intro a h14 h16' h17 h18 h19 ha
        simp only [E1]
        rw [Function.update_of_ne h16', Function.update_of_ne (ha k (by omega)),
          Function.update_of_ne h19, Function.update_of_ne h18, Function.update_of_ne h17]
        exact hfr a h14 h16' h17 h18 h19 (fun t ht => ha t (by omega))
      · simp [E2, hco]
      · have : (14:ℕ) ≠ frameAddr Kd jd (d0 + k) := by omega
        simp only [E1]; simp [Function.update_apply, this]
      · have : (4:ℕ) ≠ frameAddr Kd jd (d0 + k) := by omega
        simp only [E1]; simp [Function.update_apply, this, h4]
      · simp [E2]
      · simp only; have := r8 k hk; rw [hsrc] at E3; omega)
  refine hL.conseq ?_ ?_
  · intro c _ ⟨h4, h16, h22, h23, h24, h25, h10, h26, h14, hv⟩
    exact ⟨⟨h4, h22, h23, h24, h25, h10, h26, hv, Nat.zero_le _, h16, fun t ht => absurd ht (by omega),
      fun _ _ _ _ _ _ _ => rfl, rfl⟩, h14, h4⟩
  · intro c c' _ _ _ ⟨⟨_, _, _, _, _, _, _, _, _, h16, hcp, hfr, hco⟩, h14, _, _, hcost⟩
    exact ⟨hcp, hfr, h14, h16, hco, hcost⟩

end C33
end SubsetSumPartialMatch.SubsetSum

-- ===== part B =====
/-! C33 part B: loop with variable per-iteration cost; edge processing. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace C33

theorem spec_loopC {ω : ℕ → Bool} {rn r1 : ℕ} {B : Block} (hr : rn ≠ r1) (n : ℕ)
    (I : Config → ℕ → Config → Prop) (C : ℕ → ℕ)
    (hI : ∀ c₀ k c c', I c₀ k c → (∀ a, a ≠ rn → c'.mem a = c.mem a) → c'.coins = c.coins →
      I c₀ k c')
    (hbody : ∀ c₀ k, k < n → Spec ω B
      (fun c => I c₀ k c ∧ c.mem rn = ((n - k : ℕ) : ℤ) ∧ c.mem r1 = 1)
      (fun c c' => I c₀ (k + 1) c' ∧ c'.mem rn = c.mem rn ∧ c'.mem r1 = 1 ∧
        c'.coins = c.coins ∧ c'.cost ≤ c.cost + C k)) :
    Spec ω (loopB rn r1 B) (fun c => I c 0 c ∧ c.mem rn = n ∧ c.mem r1 = 1)
      (fun c c' => I c n c' ∧ c'.mem rn = 0 ∧ c'.mem r1 = 1 ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + (∑ k ∈ Finset.range n, C k) + n * loopCost rn r1 n +
          (adrLen rn + 3)) := by
  have hw := spec_while (ω := ω) (r := rn) (B := B.seq (Block.straight [Instr.sub rn rn r1]))
    (fun c => I c 0 c ∧ c.mem rn = n ∧ c.mem r1 = 1)
    (fun c₀ c => ∃ k ≤ n, I c₀ k c ∧ c.mem rn = ((n - k : ℕ) : ℤ) ∧ c.mem r1 = 1 ∧
      c.coins = c₀.coins ∧
        c.cost ≤ c₀.cost + (∑ i ∈ Finset.range k, C i) + k * loopCost rn r1 n)
    (fun _ c => (c.mem rn).toNat)
    (fun c _ ⟨h1, h2, h3⟩ => ⟨0, Nat.zero_le _, h1, by simpa using h2, h3, rfl, by simp⟩)
    (by
      intro c₀ c _ ⟨k, hk, hIk, hrn, hr1, hco, hcost⟩ hpos
      have hkn : k < n := by
        rw [hrn] at hpos; have : 0 < n - k := by exact_mod_cast hpos
        omega
      refine (spec_seq (hbody c₀ k hkn)
        (spec_straight ω [Instr.sub rn rn r1] (by simp [Instr.NonJump]))
        (fun _ _ _ _ _ _ => trivial)).conseq ?_ ?_
      · intro c₁ _ hc₁
        subst hc₁
        exact ⟨hI c₀ k c _ hIk (fun _ _ => rfl) rfl, by simpa using hrn, by simpa using hr1⟩
      · intro c₁ c₂ _ _ hc₁ ⟨c', _, ⟨hI', hrn', hr1', hco', hcost'⟩, hc₂⟩
        subst hc₁ hc₂
        simp only [Config.tick_mem, Config.tick_coins, Config.tick_cost] at hrn' hco' hcost'
        have hm : ∀ a, a ≠ rn → ({ execs [Instr.sub rn rn r1] ω c' with pc := 0 }.tick 1).mem a =
            c'.mem a := by
          intro a ha; simp [execs, exec, Config.write, Function.update_of_ne ha]
        have hrn2 : ({ execs [Instr.sub rn rn r1] ω c' with pc := 0 }.tick 1).mem rn =
            ((n - (k + 1) : ℕ) : ℤ) := by
          simp [execs, exec, Config.write, hrn', hrn, hr1']; omega
        refine ⟨⟨k + 1, hkn, hI c₀ (k + 1) c' _ hI' hm (by simp [execs, exec, Config.write]),
          hrn2, ?_, ?_, ?_⟩, ?_⟩
        · rw [hm r1 (Ne.symm hr), hr1']
        · simp [execs, exec, Config.write, hco', hco]
        · simp only [execs, exec, Config.write, Config.tick_cost, hrn', hrn, hr1', wordLen_one]
          simp only [Config.tick_cost, testCost, hrn] at hcost'
          have hw1 : wordLen (((n - k : ℕ) : ℤ)) ≤ wordLen (n : ℤ) := wordLen_mono (by simp)
          have : loopCost rn r1 n = 3 * (adrLen rn + adrLen r1 + wordLen (n : ℤ)) + 5 := rfl
          rw [Finset.sum_range_succ]
          have e : (k + 1) * loopCost rn r1 n = k * loopCost rn r1 n + loopCost rn r1 n := by ring
          rw [e]
          omega
        · rw [hrn2, hrn]; simp; omega)
  refine hw.conseq (fun _ _ h => h) ?_
  intro c c' _ _ _ ⟨cf, _, ⟨k, hk, hIk, hrn, hr1, hco, hcost⟩, hle, hc'⟩
  subst hc'
  have hkn : k = n := by
    rw [hrn] at hle; have : n - k ≤ 0 := by exact_mod_cast hle
    omega
  subst hkn
  refine ⟨hI c k cf _ hIk (fun _ _ => rfl) rfl, by simpa using hrn, by simpa using hr1,
    by simpa using hco, ?_⟩
  simp only [Config.tick_cost, testCost, hrn, Nat.sub_self, Nat.cast_zero, wordLen_zero]
  omega


/-! ## Edge address computation
Registers: 4 = 1, 10 = K, 11 = j, 27 = k (edge index); output: 28 = name v, 29 = coef w,
30 = table address of v. -/

def addrIs : List Instr := [.add 30 27 27, .add 30 30 4, .add 30 30 4, .mul 30 30 10,
  .add 30 30 11, .load 28 30, .add 30 30 10, .load 29 30]

def posIs : List Instr := [.add 30 28 4, .mul 30 30 10, .add 30 30 4]
def negIs : List Instr := [.sub 30 4 28, .mul 30 30 10, .add 30 30 4, .add 30 30 4]

def edgeAddr : Block :=
  (Block.straight addrIs).seq (Block.ite 28 (Block.straight posIs) (Block.straight negIs))

theorem edgeAddr_noRand : edgeAddr.NoRand :=
  (Block.noRand_straight (by simp [addrIs])).seq
    ((Block.noRand_straight (by simp [posIs])).ite (Block.noRand_straight (by simp [negIs])))

/-- Table address of a key `v`: frame 1 for `v > 0`, frame 2 for `v ≤ 0`. -/
def tabAddr (K : ℕ) (v : ℤ) : ℕ := if 0 < v then frameAddr K 1 v.toNat else frameAddr K 2 (-v).toNat

theorem addrIs_exec (ω : ℕ → Bool) (c : Config) (k K j : ℕ) (h4 : c.mem 4 = 1)
    (h10 : c.mem 10 = K) (h11 : c.mem 11 = j) (h27 : c.mem 27 = k) (hK : 32 ≤ K) (G : ℕ)
    (hG : wordLen ((frameAddr K j (2 * k + 2) : ℕ) : ℤ) ≤ G) :
    (execs addrIs ω c).mem = Function.update (Function.update (Function.update c.mem
      30 (frameAddr K j (2 * k + 2))) 28 (c.mem (frameAddr K j (2 * k + 1))))
      29 (c.mem (frameAddr K j (2 * k + 2))) ∧
    (execs addrIs ω c).coins = c.coins ∧
    (execs addrIs ω c).cost ≤ c.cost + 200 * G * G +
      wordLen (c.mem (frameAddr K j (2 * k + 1))) + wordLen (c.mem (frameAddr K j (2 * k + 2))) := by
  have e1 : ((k:ℤ) + k + 1 + 1) * K + j = (frameAddr K j (2 * k + 1) : ℕ) := by
    push_cast [frameAddr]; ring
  have e2 : ((frameAddr K j (2 * k + 1) : ℕ) : ℤ) + K = (frameAddr K j (2 * k + 2) : ℕ) := by
    push_cast [frameAddr]; ring
  have l1 : K ≤ frameAddr K j (2 * k + 1) := le_frameAddr _ _ _
  have l2 : frameAddr K j (2 * k + 1) + K = frameAddr K j (2 * k + 2) := by
    simp [frameAddr]; ring
  have n28 : frameAddr K j (2 * k + 1) ≠ 28 := by omega
  have n30 : frameAddr K j (2 * k + 1) ≠ 30 := by omega
  have m28 : frameAddr K j (2 * k + 2) ≠ 28 := by omega
  have m30 : frameAddr K j (2 * k + 2) ≠ 30 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [addrIs, execs, exec, Config.write, h4, h10, h11, h27]
    simp only [Function.update_apply, h4, h10, h11, h27, e1, e2, n28, n30, m28, m30]
    funext a
    simp [Function.update_apply, h4, h10, h11, h27, e1, e2, n28, n30, m28, m30]
    split_ifs <;> simp_all
  · simp [addrIs, execs, exec, Config.write]
  · simp only [addrIs, execs, exec, Config.write, h4, h10, h11, h27]
    simp [Function.update_apply, h4, h10, h11, h27, e1, e2, n28, n30, m28, m30]
    have fF : frameAddr K j (2 * k + 2) = (2 * k + 3) * K + j := by unfold frameAddr; ring
    have wlb : ∀ x : ℕ, x ≤ frameAddr K j (2 * k + 2) → wordLen (x : ℤ) ≤ G :=
      fun x hx => (wl_nat_le hx).trans hG
    have w1 := wlb k (by rw [fF]; nlinarith)
    have w2 := wlb (k + k) (by rw [fF]; nlinarith)
    have w3 := wlb (k + k + 1) (by rw [fF]; nlinarith)
    have w4 := wlb (k + k + 1 + 1) (by rw [fF]; nlinarith)
    have w5 := wlb K (by rw [fF]; nlinarith)
    have w6 := wlb ((k + k + 1 + 1) * K) (by rw [fF]; nlinarith)
    have w7 := wlb j (by rw [fF]; nlinarith)
    have w8 := wlb _ (le_of_lt (by omega : frameAddr K j (2 * k + 1) < frameAddr K j (2 * k + 2)))
    have w9 := wlb _ le_rfl
    push_cast at w1 w2 w3 w4 w5 w6 w7 w8 w9
    have a27 : adrLen 27 ≤ 6 := adrLen_le_6 (by norm_num)
    have a28 : adrLen 28 ≤ 6 := adrLen_le_6 (by norm_num)
    have a29 : adrLen 29 ≤ 6 := adrLen_le_6 (by norm_num)
    have a30 : adrLen 30 ≤ 6 := adrLen_le_6 (by norm_num)
    have a4 : adrLen 4 ≤ 6 := adrLen_le_6 (by norm_num)
    have a10 : adrLen 10 ≤ 6 := adrLen_le_6 (by norm_num)
    have a11 : adrLen 11 ≤ 6 := adrLen_le_6 (by norm_num)
    have hG1 : 1 ≤ G := (one_le_wordLen _).trans w1
    have p1 : wordLen ((k:ℤ) + k + 1 + 1) * wordLen (K : ℤ) ≤ G * G := Nat.mul_le_mul w4 w5
    have hGG : G ≤ G * G := Nat.le_mul_of_pos_left _ hG1
    linarith

theorem tabAddr_pos {K : ℕ} {v : ℤ} (hv : 0 < v) : ((tabAddr K v : ℕ) : ℤ) = (v + 1) * K + 1 := by
  simp only [tabAddr, if_pos hv, frameAddr]; push_cast; rw [Int.toNat_of_nonneg hv.le]

theorem tabAddr_nonpos {K : ℕ} {v : ℤ} (hv : v ≤ 0) :
    ((tabAddr K v : ℕ) : ℤ) = (1 - v) * K + 1 + 1 := by
  simp only [tabAddr, if_neg (not_lt.mpr hv), frameAddr]; push_cast
  rw [Int.toNat_of_nonneg (by omega)]; ring

theorem posIs_exec (ω : ℕ → Bool) (c : Config) (v : ℤ) (K G : ℕ) (hv : 0 < v) (h4 : c.mem 4 = 1)
    (h10 : c.mem 10 = K) (h28 : c.mem 28 = v) (hG : wordLen (K : ℤ) ≤ G) :
    (execs posIs ω c).mem = Function.update c.mem 30 (tabAddr K v) ∧
    (execs posIs ω c).coins = c.coins ∧
    (execs posIs ω c).cost ≤ c.cost + 100 * G * (G + wordLen v) := by
  have e : (v + 1) * K + 1 = ((tabAddr K v : ℕ) : ℤ) := (tabAddr_pos hv).symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [posIs, execs, exec, Config.write, h4, h10, h28]
    funext a
    simp [Function.update_apply, h4, h10, h28, e]
    split_ifs <;> simp_all
  · simp [posIs, execs, exec, Config.write]
  · simp only [posIs, execs, exec, Config.write, h4, h10, h28]
    simp [Function.update_apply, h4, h10, h28]
    have w1 : wordLen (v + 1) ≤ wordLen v + 2 := (wordLen_add_le v 1).trans (by simp)
    have w2 : wordLen ((v + 1) * K) ≤ wordLen v + 2 + G :=
      (wordLen_mul_le_add _ _).trans (by omega)
    have p1 : wordLen (v + 1) * wordLen (K : ℤ) ≤ (wordLen v + 2) * G := Nat.mul_le_mul w1 hG
    have a28 : adrLen 28 ≤ 6 := adrLen_le_6 (by norm_num)
    have a30 : adrLen 30 ≤ 6 := adrLen_le_6 (by norm_num)
    have a4 : adrLen 4 ≤ 6 := adrLen_le_6 (by norm_num)
    have a10 : adrLen 10 ≤ 6 := adrLen_le_6 (by norm_num)
    have hG1 : 1 ≤ G := (one_le_wordLen _).trans hG
    have hv1 := one_le_wordLen v
    nlinarith

theorem negIs_exec (ω : ℕ → Bool) (c : Config) (v : ℤ) (K G : ℕ) (hv : v ≤ 0) (h4 : c.mem 4 = 1)
    (h10 : c.mem 10 = K) (h28 : c.mem 28 = v) (hG : wordLen (K : ℤ) ≤ G) :
    (execs negIs ω c).mem = Function.update c.mem 30 (tabAddr K v) ∧
    (execs negIs ω c).coins = c.coins ∧
    (execs negIs ω c).cost ≤ c.cost + 100 * G * (G + wordLen v) := by
  have e : (1 - v) * K + 1 + 1 = ((tabAddr K v : ℕ) : ℤ) := (tabAddr_nonpos hv).symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [negIs, execs, exec, Config.write, h4, h10, h28]
    funext a
    simp [Function.update_apply, h4, h10, h28, e]
    split_ifs <;> simp_all
  · simp [negIs, execs, exec, Config.write]
  · simp only [negIs, execs, exec, Config.write, h4, h10, h28]
    simp [Function.update_apply, h4, h10, h28]
    have w1 : wordLen (1 - v) ≤ wordLen v + 2 := (wordLen_sub_le 1 v).trans (by simp; omega)
    have w2 : wordLen ((1 - v) * K) ≤ wordLen v + 2 + G :=
      (wordLen_mul_le_add _ _).trans (by omega)
    have w3 : wordLen ((1 - v) * K + 1) ≤ wordLen v + 4 + G :=
      (wordLen_add_le _ _).trans (by simp; omega)
    have p1 : wordLen (1 - v) * wordLen (K : ℤ) ≤ (wordLen v + 2) * G := Nat.mul_le_mul w1 hG
    have a28 : adrLen 28 ≤ 6 := adrLen_le_6 (by norm_num)
    have a30 : adrLen 30 ≤ 6 := adrLen_le_6 (by norm_num)
    have a4 : adrLen 4 ≤ 6 := adrLen_le_6 (by norm_num)
    have a10 : adrLen 10 ≤ 6 := adrLen_le_6 (by norm_num)
    have hG1 : 1 ≤ G := (one_le_wordLen _).trans hG
    have hv1 := one_le_wordLen v
    nlinarith

theorem spec_edgeAddr (ω : ℕ → Bool) (k K j G : ℕ) (hK : 32 ≤ K)
    (hG : wordLen ((frameAddr K j (2 * k + 2) : ℕ) : ℤ) ≤ G) :
    Spec ω edgeAddr (fun c => c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 27 = k)
      (fun c c' => c'.mem = Function.update (Function.update (Function.update c.mem
        30 (tabAddr K (c.mem (frameAddr K j (2 * k + 1))))) 28 (c.mem (frameAddr K j (2 * k + 1))))
        29 (c.mem (frameAddr K j (2 * k + 2))) ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + 400 * G * (G + wordLen (c.mem (frameAddr K j (2 * k + 1))) +
          wordLen (c.mem (frameAddr K j (2 * k + 2))))) := by
  have hKG : wordLen (K : ℤ) ≤ G :=
    (wl_nat_le (by have := le_frameAddr K j (2 * k + 2); omega)).trans hG
  have hite := spec_ite (ω := ω) (r := 28) (pre := fun _ => True)
    (spec_straight ω posIs (by simp [posIs, Instr.NonJump]))
    (spec_straight ω negIs (by simp [negIs, Instr.NonJump]))
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
  refine (spec_seq (spec_straight ω addrIs (by simp [addrIs, Instr.NonJump])) hite
    (fun _ _ _ _ _ _ => trivial)).conseq (fun _ _ _ => trivial) ?_
  intro c c'' _ _ ⟨h4, h10, h11, h27⟩ ⟨c', _, hc', hpost⟩
  subst hc'
  obtain ⟨E1, E2, E3⟩ := addrIs_exec ω c k K j h4 h10 h11 h27 hK G hG
  set v := c.mem (frameAddr K j (2 * k + 1)) with hvdef
  set w := c.mem (frameAddr K j (2 * k + 2)) with hwdef
  have hG1 : 1 ≤ G := (one_le_wordLen _).trans hKG
  have hv1 := one_le_wordLen v
  have hw1 := one_le_wordLen w
  have a28 : adrLen 28 ≤ 6 := adrLen_le_6 (by norm_num)
  have M1 : ({ execs addrIs ω c with pc := 0 } : Config).mem = Function.update (Function.update
      (Function.update c.mem 30 (frameAddr K j (2 * k + 2))) 28 v) 29 w := E1
  have C1 : ({ execs addrIs ω c with pc := 0 } : Config).coins = c.coins := E2
  have K1 : ({ execs addrIs ω c with pc := 0 } : Config).cost ≤ c.cost + 200 * G * G +
      wordLen v + wordLen w := E3
  generalize ({ execs addrIs ω c with pc := 0 } : Config) = c1 at M1 C1 K1 hpost
  have r28 : c1.mem 28 = v := by rw [M1]; simp
  have r4 : c1.mem 4 = 1 := by rw [M1]; simp [h4]
  have r10 : c1.mem 10 = K := by rw [M1]; simp [h10]
  rcases hpost with ⟨hpos, hc''⟩ | ⟨hneg, c₂, _, hc₂, hc''⟩
  · subst hc''
    rw [r28] at hpos
    obtain ⟨F1, F2, F3⟩ := posIs_exec ω (c1.tick (testCost 28 c1)) v K G hpos (by simpa using r4)
      (by simpa using r10) (by simpa using r28) hKG
    simp only [testCost, r28, Config.tick_cost] at F3
    refine ⟨?_, ?_, ?_⟩
    · show (execs posIs ω (c1.tick (testCost 28 c1))).mem = _
      rw [F1]; simp only [Config.tick_mem, M1]
      funext a; simp only [Function.update_apply]; split_ifs <;> simp_all
    · show (execs posIs ω (c1.tick (testCost 28 c1))).coins = _
      rw [F2]; simp [C1]
    · show (execs posIs ω (c1.tick (testCost 28 c1))).cost ≤ _
      simp only [testCost, r28]; nlinarith
  · subst hc₂ hc''
    rw [r28] at hneg
    obtain ⟨F1, F2, F3⟩ := negIs_exec ω (c1.tick (testCost 28 c1)) v K G hneg (by simpa using r4)
      (by simpa using r10) (by simpa using r28) hKG
    simp only [testCost, r28, Config.tick_cost] at F3
    refine ⟨?_, ?_, ?_⟩
    · show (execs negIs ω (c1.tick (testCost 28 c1))).mem = _
      rw [F1]; simp only [Config.tick_mem, M1]
      funext a; simp only [Function.update_apply]; split_ifs <;> simp_all
    · show (execs negIs ω (c1.tick (testCost 28 c1))).coins = _
      rw [F2]; simp [C1]
    · show (execs negIs ω (c1.tick (testCost 28 c1))).cost + 1 ≤ _
      simp only [testCost, r28]; nlinarith

/-! ## Edge tails -/

def tailA : List Instr := [.load 31 30, .add 31 31 29, .mod 31 31 12, .store 30 31, .add 27 27 4]
def tailB : List Instr := [.load 31 30, .mul 31 31 29, .add 21 21 31, .mod 21 21 12, .add 27 27 4]

theorem wl_lt_M {x : ℤ} {M : ℕ} (h0 : 0 ≤ x) (h : x < M) : wordLen x ≤ wordLen (M : ℤ) :=
  wordLen_mono (by omega)

theorem tailA_exec (ω : ℕ → Bool) (c : Config) (p k M G : ℕ) (w : ℤ) (hp : 32 ≤ p)
    (h4 : c.mem 4 = 1) (h30 : c.mem 30 = p) (h29 : c.mem 29 = w) (h12 : c.mem 12 = M)
    (h27 : c.mem 27 = k) (hM : 0 < M) (hold0 : 0 ≤ c.mem p) (hold : c.mem p < M)
    (hMG : wordLen (M : ℤ) ≤ G) (hkG : wordLen ((k : ℤ) + 1) ≤ G) :
    (execs tailA ω c).mem = Function.update (Function.update (Function.update c.mem
      31 ((c.mem p + w) % M)) p ((c.mem p + w) % M)) 27 (k + 1) ∧
    (execs tailA ω c).coins = c.coins ∧
    (execs tailA ω c).cost ≤ c.cost + 2 * wordLen (p : ℤ) + 100 * G * (G + wordLen w) := by
  have n31 : p ≠ 31 := by omega
  have n27 : p ≠ 27 := by omega
  have n31' : (31 : ℕ) ≠ p := by omega
  have n4' : (4 : ℕ) ≠ p := by omega
  have n27' : (27 : ℕ) ≠ p := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [tailA, execs, exec, Config.write, h4, h30, h29, h12, h27]
    funext a
    simp [Function.update_apply, h4, h30, h29, h12, h27, n31, n27, n31', n4', n27']
  · simp [tailA, execs, exec, Config.write]
  · simp only [tailA, execs, exec, Config.write, h4, h30, h29, h12, h27]
    simp [Function.update_apply, h4, h30, h29, h12, h27, n31, n27, n31', n4', n27']
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    have wo : wordLen (c.mem p) ≤ G := (wl_lt_M hold0 hold).trans hMG
    have wn : wordLen ((c.mem p + w) % M) ≤ G :=
      (wl_lt_M (Int.emod_nonneg _ hM'.ne') (Int.emod_lt_of_pos _ hM')).trans hMG
    have ws : wordLen (c.mem p + w) ≤ G + wordLen w := (wordLen_add_le _ _).trans (by omega)
    have wk : wordLen (k : ℤ) ≤ G := (wordLen_mono (by omega)).trans hkG
    have p1 : wordLen (c.mem p + w) * wordLen (M : ℤ) ≤ (G + wordLen w) * G := Nat.mul_le_mul ws hMG
    have a := fun d (h : d < 32) => adrLen_le_6 h
    have a27 := a 27 (by norm_num); have a29 := a 29 (by norm_num); have a30 := a 30 (by norm_num)
    have a31 := a 31 (by norm_num); have a12 := a 12 (by norm_num); have a4 := a 4 (by norm_num)
    have hG1 : 1 ≤ G := (one_le_wordLen _).trans hMG
    have hw1 := one_le_wordLen w
    nlinarith

theorem tailB_exec (ω : ℕ → Bool) (c : Config) (p k M G : ℕ) (w : ℤ) (hp : 32 ≤ p)
    (h4 : c.mem 4 = 1) (h30 : c.mem 30 = p) (h29 : c.mem 29 = w) (h12 : c.mem 12 = M)
    (h27 : c.mem 27 = k) (hM : 0 < M) (hold0 : 0 ≤ c.mem p) (hold : c.mem p < M)
    (hS0 : 0 ≤ c.mem 21) (hS : c.mem 21 < M)
    (hMG : wordLen (M : ℤ) ≤ G) (hkG : wordLen ((k : ℤ) + 1) ≤ G) :
    (execs tailB ω c).mem = Function.update (Function.update (Function.update c.mem
      31 (c.mem p * w)) 21 ((c.mem 21 + c.mem p * w) % M)) 27 (k + 1) ∧
    (execs tailB ω c).coins = c.coins ∧
    (execs tailB ω c).cost ≤ c.cost + wordLen (p : ℤ) + 100 * G * (G + wordLen w) := by
  have n31 : p ≠ 31 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [tailB, execs, exec, Config.write, h4, h30, h29, h12, h27]
    funext a
    simp [Function.update_apply, h4, h30, h29, h12, h27, n31]
  · simp [tailB, execs, exec, Config.write]
  · simp only [tailB, execs, exec, Config.write, h4, h30, h29, h12, h27]
    simp [Function.update_apply, h4, h30, h29, h12, h27, n31]
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    have wo : wordLen (c.mem p) ≤ G := (wl_lt_M hold0 hold).trans hMG
    have wS : wordLen (c.mem 21) ≤ G := (wl_lt_M hS0 hS).trans hMG
    have wm : wordLen (c.mem p * w) ≤ G + wordLen w := (wordLen_mul_le_add _ _).trans (by omega)
    have ws : wordLen (c.mem 21 + c.mem p * w) ≤ 2 * G + wordLen w :=
      (wordLen_add_le _ _).trans (by omega)
    have wk : wordLen (k : ℤ) ≤ G := (wordLen_mono (by omega)).trans hkG
    have p1 : wordLen (c.mem p) * wordLen w ≤ G * wordLen w := Nat.mul_le_mul_right _ wo
    have p2 : wordLen (c.mem 21 + c.mem p * w) * wordLen (M : ℤ) ≤ (2 * G + wordLen w) * G :=
      Nat.mul_le_mul ws hMG
    have a := fun d (h : d < 32) => adrLen_le_6 h
    have a27 := a 27 (by norm_num); have a29 := a 29 (by norm_num); have a30 := a 30 (by norm_num)
    have a31 := a 31 (by norm_num); have a12 := a 12 (by norm_num); have a4 := a 4 (by norm_num)
    have a21 := a 21 (by norm_num)
    have hG1 : 1 ≤ G := (one_le_wordLen _).trans hMG
    have hw1 := one_le_wordLen w
    nlinarith

/-! ## Frames and table addresses -/

theorem frameAddr_eq {K j j' i i' : ℕ} (hj : j < K) (hj' : j' < K)
    (h : frameAddr K j i = frameAddr K j' i') : j = j' ∧ i = i' := by
  have hK : 0 < K := by omega
  have hm : frameAddr K j i % K = j := by
    unfold frameAddr; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hm' : frameAddr K j' i' % K = j' := by
    unfold frameAddr; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
  have hjj : j = j' := by rw [← hm, ← hm', h]
  subst hjj
  exact ⟨rfl, frameAddr_inj hK h⟩

theorem tabAddr_inj {K : ℕ} (hK : 2 < K) {v v' : ℤ} (h : tabAddr K v = tabAddr K v') : v = v' := by
  unfold tabAddr at h
  split_ifs at h with h1 h2 h2
  · have := (frameAddr_eq (by omega) (by omega) h).2; omega
  · have := (frameAddr_eq (by omega) (by omega) h).1; omega
  · have := (frameAddr_eq (by omega) (by omega) h).1; omega
  · have := (frameAddr_eq (by omega) (by omega) h).2; omega

theorem tabAddr_ne_frame {K j i : ℕ} (hj : 3 ≤ j) (hjK : j < K) (v : ℤ) :
    tabAddr K v ≠ frameAddr K j i := by
  unfold tabAddr
  split_ifs
  · intro h; have := (frameAddr_eq (by omega) hjK h).1; omega
  · intro h; have := (frameAddr_eq (by omega) hjK h).1; omega

theorem le_tabAddr (K : ℕ) (v : ℤ) : K ≤ tabAddr K v := by
  unfold tabAddr; split_ifs <;> exact le_frameAddr _ _ _

/-! ## Edge lists -/

/-- Name of the `k`-th edge of an output list. -/
def ev (out : List ℤ) (k : ℕ) : ℤ := out.getD (2 * k) 0
/-- Coefficient of the `k`-th edge of an output list. -/
def ew (out : List ℤ) (k : ℕ) : ℤ := out.getD (2 * k + 1) 0

def coefPart (out : List ℤ) (k : ℕ) (v : ℤ) : ℤ :=
  ∑ i ∈ Finset.range k, if ev out i = v then ew out i else 0

def dotPart (T : ℤ → ℤ) (out : List ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, T (ev out i) * ew out i

theorem coefPart_succ (out : List ℤ) (k : ℕ) (v : ℤ) :
    coefPart out (k + 1) v = coefPart out k v + if ev out k = v then ew out k else 0 := by
  unfold coefPart; rw [Finset.sum_range_succ]

theorem dotPart_succ (T : ℤ → ℤ) (out : List ℤ) (k : ℕ) :
    dotPart T out (k + 1) = dotPart T out k + T (ev out k) * ew out k := by
  unfold dotPart; rw [Finset.sum_range_succ]

def edgeA : Block := edgeAddr.seq (Block.straight tailA)
def edgeB : Block := edgeAddr.seq (Block.straight tailB)

theorem edgeA_noRand : edgeA.NoRand := edgeAddr_noRand.seq (Block.noRand_straight (by simp [tailA]))
theorem edgeB_noRand : edgeB.NoRand := edgeAddr_noRand.seq (Block.noRand_straight (by simp [tailB]))

def edgeCost (K G : ℕ) (out : List ℤ) (k : ℕ) : ℕ :=
  2 * wordLen ((tabAddr K (ev out k) : ℕ) : ℤ) + 500 * G * (G + wordLen (ev out k) + wordLen (ew out k))

/-- One edge of phase A. -/
theorem spec_edgeA (ω : ℕ → Bool) (out : List ℤ) (k K j M G : ℕ) (hK : 32 ≤ K) (hj : 3 ≤ j)
    (hjK : j < K) (hM : 0 < M) (hk : 2 * k + 2 ≤ out.length)
    (hG : wordLen ((frameAddr K j (2 * k + 2) : ℕ) : ℤ) ≤ G) (hMG : wordLen (M : ℤ) ≤ G)
    (base : ℤ → ℤ) :
    Spec ω edgeA (fun c => c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 12 = M ∧
        c.mem 27 = k ∧ (∀ i (hi : i < out.length), c.mem (frameAddr K j (i + 1)) = out[i]) ∧
        ∀ v, c.mem (tabAddr K v) = (base v + coefPart out k v) % M)
      (fun c c' => (∀ v, c'.mem (tabAddr K v) = (base v + coefPart out (k + 1) v) % M) ∧
        c'.mem 27 = k + 1 ∧
        (∀ a, a ≠ 27 → a ≠ 28 → a ≠ 29 → a ≠ 30 → a ≠ 31 → (∀ v, a ≠ tabAddr K v) →
          c'.mem a = c.mem a) ∧ c'.coins = c.coins ∧ c'.cost ≤ c.cost + edgeCost K G out k) := by
  refine (spec_seq (spec_edgeAddr ω k K j G hK hG)
    (spec_straight ω tailA (by simp [tailA, Instr.NonJump]))
    (fun _ _ _ _ _ _ => trivial)).conseq (fun c _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩) ?_
  intro c c'' _ _ ⟨h4, h10, h11, h12, h27, hout, htab⟩ ⟨c', _, ⟨M1, C1, K1⟩, hc''⟩
  subst hc''
  have hv : c.mem (frameAddr K j (2 * k + 1)) = ev out k := by
    rw [hout (2 * k) (by omega)]; simp [ev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 * k < out.length by omega)]
  have hw : c.mem (frameAddr K j (2 * k + 2)) = ew out k := by
    rw [hout (2 * k + 1) (by omega)]; simp [ew, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 * k + 1 < out.length by omega)]
  rw [hv, hw] at M1 K1
  set v := ev out k
  set w := ew out k
  set p := tabAddr K v
  have hp : 32 ≤ p := le_trans hK (le_tabAddr K v)
  have g : ∀ a, 32 ≤ a → c'.mem a = c.mem a := by
    intro a ha; rw [M1]; simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  have hold := htab v
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hkG : wordLen ((k : ℤ) + 1) ≤ G := by
    refine le_trans (wordLen_mono ?_) hG
    have : k + 1 ≤ frameAddr K j (2 * k + 2) := by unfold frameAddr; nlinarith
    omega
  obtain ⟨F1, F2, F3⟩ := tailA_exec ω c' p k M G w hp (by rw [M1]; simp [h4])
    (by rw [M1]; simp) (by rw [M1]; simp) (by rw [M1]; simp [h12]) (by rw [M1]; simp [h27]) hM
    (by rw [g p hp, hold]; exact Int.emod_nonneg _ hM'.ne')
    (by rw [g p hp, hold]; exact Int.emod_lt_of_pos _ hM') hMG hkG
  rw [g p hp, hold] at F1
  have hnew : ((base v + coefPart out k v) % M + w) % M = (base v + coefPart out (k + 1) v) % M := by
    rw [coefPart_succ, if_pos rfl, Int.emod_add_emod, add_assoc]
  refine ⟨fun v' => ?_, ?_, fun a h27' h28 h29 h30 h31 ht => ?_, ?_, ?_⟩
  · show (execs tailA ω c').mem _ = _
    rw [F1]
    by_cases hvv : v' = v
    · rw [hvv]
      change Function.update (Function.update (Function.update c'.mem 31 _) p _) 27 _ p = _
      rw [Function.update_of_ne (by omega : p ≠ 27), Function.update_self, hnew]
    · have hne : tabAddr K v' ≠ p := fun e => hvv (tabAddr_inj (by omega) e)
      have h32 : 32 ≤ tabAddr K v' := le_trans hK (le_tabAddr K v')
      rw [Function.update_of_ne (by omega), Function.update_of_ne hne, Function.update_of_ne (by omega),
        g _ h32, htab v', coefPart_succ, if_neg (Ne.symm hvv), add_zero]
  · show (execs tailA ω c').mem 27 = _
    rw [F1]; simp
  · show (execs tailA ω c').mem a = _
    rw [F1, Function.update_of_ne h27', Function.update_of_ne (ht v), Function.update_of_ne h31, M1]
    simp only [Function.update_apply, if_neg h29, if_neg h28, if_neg h30]
  · show (execs tailA ω c').coins = _
    rw [F2, C1]
  · show (execs tailA ω c').cost ≤ _
    unfold edgeCost
    have := F3
    nlinarith

/-- One edge of phase B. -/
theorem spec_edgeB (ω : ℕ → Bool) (out : List ℤ) (k K j M G : ℕ) (hK : 32 ≤ K) (hj : 3 ≤ j)
    (hjK : j < K) (hM : 0 < M) (hk : 2 * k + 2 ≤ out.length)
    (hG : wordLen ((frameAddr K j (2 * k + 2) : ℕ) : ℤ) ≤ G) (hMG : wordLen (M : ℤ) ≤ G)
    (T : ℤ → ℤ) (hT : ∀ v, 0 ≤ T v ∧ T v < M) (Sb : ℤ) :
    Spec ω edgeB (fun c => c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 12 = M ∧
        c.mem 27 = k ∧ (∀ i (hi : i < out.length), c.mem (frameAddr K j (i + 1)) = out[i]) ∧
        (∀ v, c.mem (tabAddr K v) = T v) ∧ c.mem 21 = (Sb + dotPart T out k) % M)
      (fun c c' => c'.mem 21 = (Sb + dotPart T out (k + 1)) % M ∧
        c'.mem 27 = k + 1 ∧
        (∀ a, a ≠ 21 → a ≠ 27 → a ≠ 28 → a ≠ 29 → a ≠ 30 → a ≠ 31 →
          c'.mem a = c.mem a) ∧ c'.coins = c.coins ∧ c'.cost ≤ c.cost + edgeCost K G out k) := by
  refine (spec_seq (spec_edgeAddr ω k K j G hK hG)
    (spec_straight ω tailB (by simp [tailB, Instr.NonJump]))
    (fun _ _ _ _ _ _ => trivial)).conseq (fun c _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩) ?_
  intro c c'' _ _ ⟨h4, h10, h11, h12, h27, hout, htab, h21⟩ ⟨c', _, ⟨M1, C1, K1⟩, hc''⟩
  subst hc''
  have hv : c.mem (frameAddr K j (2 * k + 1)) = ev out k := by
    rw [hout (2 * k) (by omega)]; simp [ev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 * k < out.length by omega)]
  have hw : c.mem (frameAddr K j (2 * k + 2)) = ew out k := by
    rw [hout (2 * k + 1) (by omega)]; simp [ew, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 2 * k + 1 < out.length by omega)]
  rw [hv, hw] at M1 K1
  set v := ev out k
  set w := ew out k
  set p := tabAddr K v
  have hp : 32 ≤ p := le_trans hK (le_tabAddr K v)
  have g : ∀ a, 32 ≤ a → c'.mem a = c.mem a := by
    intro a ha; rw [M1]; simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hkG : wordLen ((k : ℤ) + 1) ≤ G := by
    refine le_trans (wordLen_mono ?_) hG
    have : k + 1 ≤ frameAddr K j (2 * k + 2) := by unfold frameAddr; nlinarith
    omega
  have r21 : c'.mem 21 = (Sb + dotPart T out k) % M := by rw [M1]; simp [h21]
  obtain ⟨F1, F2, F3⟩ := tailB_exec ω c' p k M G w hp (by rw [M1]; simp [h4])
    (by rw [M1]; simp) (by rw [M1]; simp) (by rw [M1]; simp [h12]) (by rw [M1]; simp [h27]) hM
    (by rw [g p hp, htab]; exact (hT v).1) (by rw [g p hp, htab]; exact (hT v).2)
    (by rw [r21]; exact Int.emod_nonneg _ hM'.ne') (by rw [r21]; exact Int.emod_lt_of_pos _ hM')
    hMG hkG
  rw [g p hp, htab, r21] at F1
  refine ⟨?_, ?_, fun a h21' h27' h28 h29 h30 h31 => ?_, ?_, ?_⟩
  · show (execs tailB ω c').mem 21 = _
    rw [F1]; simp only [Function.update_apply]; simp
    rw [dotPart_succ, add_assoc]
  · show (execs tailB ω c').mem 27 = _
    rw [F1]; simp
  · show (execs tailB ω c').mem a = _
    rw [F1, Function.update_of_ne h27', Function.update_of_ne h21', Function.update_of_ne h31, M1]
    simp only [Function.update_apply, if_neg h29, if_neg h28, if_neg h30]
  · show (execs tailB ω c').coins = _
    rw [F2, C1]
  · show (execs tailB ω c').cost ≤ _
    unfold edgeCost
    have := F3
    nlinarith

def FrameHolds (m : ℕ → ℤ) (K j : ℕ) (out : List ℤ) : Prop :=
  ∀ i (hi : i < out.length), m (frameAddr K j (i + 1)) = out[i]

theorem spec_edgeLoopA (ω : ℕ → Bool) (out : List ℤ) (E K j M G : ℕ) (hK : 32 ≤ K) (hj : 3 ≤ j)
    (hjK : j < K) (hM : 0 < M) (hE : 2 * E ≤ out.length)
    (hG : ∀ k < E, wordLen ((frameAddr K j (2 * k + 2) : ℕ) : ℤ) ≤ G) (hMG : wordLen (M : ℤ) ≤ G)
    (base : ℤ → ℤ) :
    Spec ω (loopB 20 4 edgeA) (fun c => c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 12 = M ∧
        c.mem 27 = 0 ∧ c.mem 20 = E ∧ FrameHolds c.mem K j out ∧
        ∀ v, c.mem (tabAddr K v) = base v % M)
      (fun c c' => (∀ v, c'.mem (tabAddr K v) = (base v + coefPart out E v) % M) ∧
        (∀ a, a ≠ 20 → a ≠ 27 → a ≠ 28 → a ≠ 29 → a ≠ 30 → a ≠ 31 → (∀ v, a ≠ tabAddr K v) →
          c'.mem a = c.mem a) ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + (∑ k ∈ Finset.range E, edgeCost K G out k) + E * loopCost 20 4 E +
          (adrLen 20 + 3)) := by
  have hfr : ∀ i, 32 ≤ frameAddr K j i := fun i => le_trans hK (le_frameAddr _ _ _)
  have htb : ∀ v, 32 ≤ tabAddr K v := fun v => le_trans hK (le_tabAddr _ _)
  let I : Config → ℕ → Config → Prop := fun c₀ k c =>
    c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 12 = M ∧ c.mem 27 = k ∧
    FrameHolds c.mem K j out ∧ (∀ v, c.mem (tabAddr K v) = (base v + coefPart out k v) % M) ∧
    (∀ a, a ≠ 20 → a ≠ 27 → a ≠ 28 → a ≠ 29 → a ≠ 30 → a ≠ 31 → (∀ v, a ≠ tabAddr K v) →
      c.mem a = c₀.mem a) ∧ c.coins = c₀.coins
  have hL := spec_loopC (ω := ω) (rn := 20) (r1 := 4) (B := edgeA) (by norm_num) E I
    (edgeCost K G out)
    (by
      intro c₀ k c c' ⟨r4, r10, r11, r12, r27, hF, hT, hfc, hco⟩ hm hco'
      refine ⟨by rw [hm 4 (by norm_num), r4], by rw [hm 10 (by norm_num), r10],
        by rw [hm 11 (by norm_num), r11], by rw [hm 12 (by norm_num), r12],
        by rw [hm 27 (by norm_num), r27], fun i hi => ?_, fun v => ?_,
        fun a h20 h27 h28 h29 h30 h31 ht => ?_, by rw [hco', hco]⟩
      · rw [hm _ (by have := hfr (i + 1); omega)]; exact hF i hi
      · rw [hm _ (by have := htb v; omega)]; exact hT v
      · rw [hm a h20]; exact hfc a h20 h27 h28 h29 h30 h31 ht)
    (by
      intro c₀ k hk
      refine (spec_edgeA ω out k K j M G hK hj hjK hM (by omega) (hG k hk) hMG base).conseq
        (fun c _ ⟨⟨r4, r10, r11, r12, r27, hF, hT, _, _⟩, _, _⟩ =>
          ⟨r4, r10, r11, r12, r27, hF, hT⟩) ?_
      intro c c' _ _ ⟨⟨r4, r10, r11, r12, r27, hF, hT, hfc, hco⟩, _, _⟩ ⟨hT', h27', hfr', hco', hcost'⟩
      refine ⟨⟨?_, ?_, ?_, ?_, h27', fun i hi => ?_, hT', fun a h20 h27 h28 h29 h30 h31 ht => ?_,
        by rw [hco', hco]⟩, ?_, ?_, by rw [hco'], hcost'⟩
      · rw [hfr' 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun v => by have := htb v; omega), r4]
      · rw [hfr' 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun v => by have := htb v; omega), r10]
      · rw [hfr' 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun v => by have := htb v; omega), r11]
      · rw [hfr' 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun v => by have := htb v; omega), r12]
      · have := hfr (i + 1)
        rw [hfr' _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun v => tabAddr_ne_frame hj hjK v |>.symm)]
        exact hF i hi
      · rw [hfr' a h27 h28 h29 h30 h31 ht]; exact hfc a h20 h27 h28 h29 h30 h31 ht
      · exact hfr' 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun v => by have := htb v; omega)
      · rw [hfr' 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (fun v => by have := htb v; omega), r4])
  refine hL.conseq ?_ ?_
  · intro c _ ⟨r4, r10, r11, r12, r27, r20, hF, hT⟩
    refine ⟨⟨r4, r10, r11, r12, r27, hF, fun v => by simp [coefPart, hT v], fun _ _ _ _ _ _ _ _ => rfl,
      rfl⟩, r20, r4⟩
  · intro c c' _ _ _ ⟨⟨_, _, _, _, _, _, hT, hfc, hco⟩, _, _, _, hcost⟩
    exact ⟨hT, hfc, hco, hcost⟩

theorem spec_edgeLoopB (ω : ℕ → Bool) (out : List ℤ) (E K j M G : ℕ) (hK : 32 ≤ K) (hj : 3 ≤ j)
    (hjK : j < K) (hM : 0 < M) (hE : 2 * E ≤ out.length)
    (hG : ∀ k < E, wordLen ((frameAddr K j (2 * k + 2) : ℕ) : ℤ) ≤ G) (hMG : wordLen (M : ℤ) ≤ G)
    (T : ℤ → ℤ) (hT : ∀ v, 0 ≤ T v ∧ T v < M) (Sb : ℤ) :
    Spec ω (loopB 20 4 edgeB) (fun c => c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 12 = M ∧
        c.mem 27 = 0 ∧ c.mem 20 = E ∧ FrameHolds c.mem K j out ∧
        (∀ v, c.mem (tabAddr K v) = T v) ∧ c.mem 21 = Sb % M)
      (fun c c' => c'.mem 21 = (Sb + dotPart T out E) % M ∧
        (∀ a, a ≠ 20 → a ≠ 21 → a ≠ 27 → a ≠ 28 → a ≠ 29 → a ≠ 30 → a ≠ 31 →
          c'.mem a = c.mem a) ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + (∑ k ∈ Finset.range E, edgeCost K G out k) + E * loopCost 20 4 E +
          (adrLen 20 + 3)) := by
  have hfr : ∀ i, 32 ≤ frameAddr K j i := fun i => le_trans hK (le_frameAddr _ _ _)
  have htb : ∀ v, 32 ≤ tabAddr K v := fun v => le_trans hK (le_tabAddr _ _)
  let I : Config → ℕ → Config → Prop := fun c₀ k c =>
    c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 12 = M ∧ c.mem 27 = k ∧
    FrameHolds c.mem K j out ∧ (∀ v, c.mem (tabAddr K v) = T v) ∧
    c.mem 21 = (Sb + dotPart T out k) % M ∧
    (∀ a, a ≠ 20 → a ≠ 21 → a ≠ 27 → a ≠ 28 → a ≠ 29 → a ≠ 30 → a ≠ 31 →
      c.mem a = c₀.mem a) ∧ c.coins = c₀.coins
  have hL := spec_loopC (ω := ω) (rn := 20) (r1 := 4) (B := edgeB) (by norm_num) E I
    (edgeCost K G out)
    (by
      intro c₀ k c c' ⟨r4, r10, r11, r12, r27, hF, hT', h21, hfc, hco⟩ hm hco'
      refine ⟨by rw [hm 4 (by norm_num), r4], by rw [hm 10 (by norm_num), r10],
        by rw [hm 11 (by norm_num), r11], by rw [hm 12 (by norm_num), r12],
        by rw [hm 27 (by norm_num), r27], fun i hi => ?_, fun v => ?_,
        by rw [hm 21 (by norm_num), h21],
        fun a h20 h21' h27 h28 h29 h30 h31 => ?_, by rw [hco', hco]⟩
      · rw [hm _ (by have := hfr (i + 1); omega)]; exact hF i hi
      · rw [hm _ (by have := htb v; omega)]; exact hT' v
      · rw [hm a h20]; exact hfc a h20 h21' h27 h28 h29 h30 h31)
    (by
      intro c₀ k hk
      refine (spec_edgeB ω out k K j M G hK hj hjK hM (by omega) (hG k hk) hMG T hT Sb).conseq
        (fun c _ ⟨⟨r4, r10, r11, r12, r27, hF, hT', h21, _, _⟩, _, _⟩ =>
          ⟨r4, r10, r11, r12, r27, hF, hT', h21⟩) ?_
      intro c c' _ _ ⟨⟨r4, r10, r11, r12, r27, hF, hT', h21, hfc, hco⟩, _, _⟩
        ⟨h21', h27', hfr', hco', hcost'⟩
      have keep : ∀ a, 32 ≤ a → c'.mem a = c.mem a := fun a ha =>
        hfr' a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨⟨?_, ?_, ?_, ?_, h27', fun i hi => ?_, fun v => ?_, h21',
        fun a h20 h21 h27 h28 h29 h30 h31 => ?_, by rw [hco', hco]⟩, ?_, ?_, by rw [hco'], hcost'⟩
      · rw [hfr' 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), r4]
      · rw [hfr' 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), r10]
      · rw [hfr' 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), r11]
      · rw [hfr' 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), r12]
      · rw [keep _ (hfr _)]; exact hF i hi
      · rw [keep _ (htb v)]; exact hT' v
      · rw [hfr' a h21 h27 h28 h29 h30 h31]; exact hfc a h20 h21 h27 h28 h29 h30 h31
      · exact hfr' 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      · rw [hfr' 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num), r4])
  refine hL.conseq ?_ ?_
  · intro c _ ⟨r4, r10, r11, r12, r27, r20, hF, hT', h21⟩
    refine ⟨⟨r4, r10, r11, r12, r27, hF, hT', by simp [dotPart, h21], fun _ _ _ _ _ _ _ _ => rfl,
      rfl⟩, r20, r4⟩
  · intro c c' _ _ _ ⟨⟨_, _, _, _, _, _, _, h21, hfc, hco⟩, _, _, _, hcost⟩
    exact ⟨h21, hfc, hco, hcost⟩

end C33
end SubsetSumPartialMatch.SubsetSum

-- ===== part C =====
/-! C33 part C: one black-box call with its input built from frame 0. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace C33

/-- `callQ` with an extra bound on the length cell of the output memory. -/
theorem spec_callQ' {R : SimRegs} {K j : ℕ} (hR : R.OK K) (ω : ℕ → Bool) {Q : Program}
    (hQ : Deterministic Q) {inp out : List ℤ} {T : ℝ}
    (ho : Outputs Q blankTape inp out) (hc : CostWithin Q blankTape inp T) :
    Spec ω (simBlock R Q)
      (fun c => c.mem R.rK = K ∧ c.mem R.rJ = j ∧ ∀ n, c.mem (frameAddr K j n) = initMem inp n)
      (fun c c' => c'.coins = c.coins ∧
        (∃ qm : ℕ → ℤ, Agree R K j c.mem c'.mem qm ∧ outputOf ⟨0, qm, 0, 0⟩ = out ∧
          (wordLen (qm 0) : ℝ) ≤ wordLen (inp.length : ℤ) + T) ∧
        (c'.cost : ℝ) ≤ c.cost + 200 * R.W K j * T) := by
  obtain ⟨t, hhalt, hout, hcost⟩ := outputs_costWithin ho hc
  refine (spec_simBlock hR ω hQ (initConfig inp) rfl t hhalt).conseq (fun c _ h => h) ?_
  intro c c' _ _ _ ⟨hco, hag, hcost'⟩
  have hg := Reaches.wordLen_le (P := Q) (ω := blankTape) (c := initConfig inp)
    ⟨t, rfl⟩ 0
  have h0 : (initConfig inp).cost = 0 := rfl
  have hm0 : (initConfig inp).mem 0 = inp.length := rfl
  rw [h0, hm0, add_zero] at hg
  refine ⟨hco, ⟨_, hag, hout, ?_⟩, ?_⟩
  · have : ((wordLen (((step Q blankTape)^[t] (initConfig inp)).mem 0) : ℕ) : ℝ) ≤
        wordLen (inp.length : ℤ) + ((runFor Q blankTape inp t).cost : ℕ) := by exact_mod_cast hg
    linarith
  · rw [h0, mul_zero, add_zero] at hcost'
    have h1 : ((c'.cost : ℕ) : ℝ) ≤ c.cost + 200 * R.W K j * (runFor Q blankTape inp t).cost := by
      exact_mod_cast hcost'
    have hW : (0 : ℝ) ≤ 200 * R.W K j := by positivity
    calc (c'.cost : ℝ) ≤ c.cost + 200 * R.W K j * (runFor Q blankTape inp t).cost := h1
      _ ≤ c.cost + 200 * R.W K j * T := by gcongr

def pre1Is : List Instr := [.add 30 10 11, .add 31 1 4, .store 30 31, .add 30 30 10, .store 30 1,
  .const 23 2, .const 26 0, .add 26 26 11, .const 16 0, .const 14 0, .add 14 14 1]

theorem pre1Is_exec (ω : ℕ → Bool) (c : Config) (n K j G : ℕ) (h1 : c.mem 1 = n) (h4 : c.mem 4 = 1)
    (h10 : c.mem 10 = K) (h11 : c.mem 11 = j) (hK : 32 ≤ K)
    (hG : wordLen ((frameAddr K j 1 : ℕ) : ℤ) ≤ G) (hnG : wordLen ((n : ℤ) + 1) ≤ G) :
    (execs pre1Is ω c).mem = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update c.mem 30 (frameAddr K j 0 : ℤ)) 31 ((n : ℤ) + 1)) (frameAddr K j 0) ((n : ℤ) + 1)) 30 (frameAddr K j 1 : ℤ)) (frameAddr K j 1) (n : ℤ)) 23 2) 26 (j : ℤ)) 16 0) 14 (n : ℤ) ∧
    (execs pre1Is ω c).coins = c.coins ∧
    (execs pre1Is ω c).cost ≤ c.cost + 300 * G := by
  have e0 : (K : ℤ) + j = (frameAddr K j 0 : ℕ) := by push_cast [frameAddr]; ring
  have e1 : ((frameAddr K j 0 : ℕ) : ℤ) + K = (frameAddr K j 1 : ℕ) := by
    push_cast [frameAddr]; ring
  have l0 : K ≤ frameAddr K j 0 := le_frameAddr _ _ _
  have l1 : frameAddr K j 0 + K = frameAddr K j 1 := by unfold frameAddr; ring
  have e1' : (((frameAddr K j 0 : ℕ) : ℤ) + K).natAbs = frameAddr K j 1 := by
    rw [e1]; exact Int.natAbs_natCast _
  have ne1 : frameAddr K j 0 ≠ frameAddr K j 1 := by omega
  have f0_1 : frameAddr K j 0 ≠ 1 := by omega
  have f0_1' : (1:ℕ) ≠ frameAddr K j 0 := by omega
  have f0_4 : frameAddr K j 0 ≠ 4 := by omega
  have f0_4' : (4:ℕ) ≠ frameAddr K j 0 := by omega
  have f0_10 : frameAddr K j 0 ≠ 10 := by omega
  have f0_10' : (10:ℕ) ≠ frameAddr K j 0 := by omega
  have f0_11 : frameAddr K j 0 ≠ 11 := by omega
  have f0_11' : (11:ℕ) ≠ frameAddr K j 0 := by omega
  have f0_14 : frameAddr K j 0 ≠ 14 := by omega
  have f0_14' : (14:ℕ) ≠ frameAddr K j 0 := by omega
  have f0_16 : frameAddr K j 0 ≠ 16 := by omega
  have f0_16' : (16:ℕ) ≠ frameAddr K j 0 := by omega
  have f0_23 : frameAddr K j 0 ≠ 23 := by omega
  have f0_23' : (23:ℕ) ≠ frameAddr K j 0 := by omega
  have f0_26 : frameAddr K j 0 ≠ 26 := by omega
  have f0_26' : (26:ℕ) ≠ frameAddr K j 0 := by omega
  have f0_30 : frameAddr K j 0 ≠ 30 := by omega
  have f0_30' : (30:ℕ) ≠ frameAddr K j 0 := by omega
  have f0_31 : frameAddr K j 0 ≠ 31 := by omega
  have f0_31' : (31:ℕ) ≠ frameAddr K j 0 := by omega
  have f1_1 : frameAddr K j 1 ≠ 1 := by omega
  have f1_1' : (1:ℕ) ≠ frameAddr K j 1 := by omega
  have f1_4 : frameAddr K j 1 ≠ 4 := by omega
  have f1_4' : (4:ℕ) ≠ frameAddr K j 1 := by omega
  have f1_10 : frameAddr K j 1 ≠ 10 := by omega
  have f1_10' : (10:ℕ) ≠ frameAddr K j 1 := by omega
  have f1_11 : frameAddr K j 1 ≠ 11 := by omega
  have f1_11' : (11:ℕ) ≠ frameAddr K j 1 := by omega
  have f1_14 : frameAddr K j 1 ≠ 14 := by omega
  have f1_14' : (14:ℕ) ≠ frameAddr K j 1 := by omega
  have f1_16 : frameAddr K j 1 ≠ 16 := by omega
  have f1_16' : (16:ℕ) ≠ frameAddr K j 1 := by omega
  have f1_23 : frameAddr K j 1 ≠ 23 := by omega
  have f1_23' : (23:ℕ) ≠ frameAddr K j 1 := by omega
  have f1_26 : frameAddr K j 1 ≠ 26 := by omega
  have f1_26' : (26:ℕ) ≠ frameAddr K j 1 := by omega
  have f1_30 : frameAddr K j 1 ≠ 30 := by omega
  have f1_30' : (30:ℕ) ≠ frameAddr K j 1 := by omega
  have f1_31 : frameAddr K j 1 ≠ 31 := by omega
  have f1_31' : (31:ℕ) ≠ frameAddr K j 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [pre1Is, execs, exec, Config.write, h1, h4, h10, h11]
    simp [Function.update_apply, h1, h4, h10, h11, e0, e1', e1, f0_1, f0_1', f0_4, f0_4', f0_10, f0_10', f0_11, f0_11', f0_14, f0_14', f0_16, f0_16', f0_23, f0_23', f0_26, f0_26', f0_30, f0_30', f0_31, f0_31', f1_1, f1_1', f1_4, f1_4', f1_10, f1_10', f1_11, f1_11', f1_14, f1_14', f1_16, f1_16', f1_23, f1_23', f1_26, f1_26', f1_30, f1_30', f1_31, f1_31']
  · simp [pre1Is, execs, exec, Config.write]
  · simp only [pre1Is, execs, exec, Config.write, h1, h4, h10, h11]
    simp [Function.update_apply, h1, h4, h10, h11, e0, e1', e1, f0_1, f0_1', f0_4, f0_4', f0_10, f0_10', f0_11, f0_11', f0_14, f0_14', f0_16, f0_16', f0_23, f0_23', f0_26, f0_26', f0_30, f0_30', f0_31, f0_31', f1_1, f1_1', f1_4, f1_4', f1_10, f1_10', f1_11, f1_11', f1_14, f1_14', f1_16, f1_16', f1_23, f1_23', f1_26, f1_26', f1_30, f1_30', f1_31, f1_31']
    have wlb : ∀ x : ℕ, x ≤ frameAddr K j 1 → wordLen (x : ℤ) ≤ G :=
      fun x hx => (wl_nat_le hx).trans hG
    have fF : frameAddr K j 1 = 2 * K + j := by unfold frameAddr; ring
    have w1 := wlb K (by omega); have w2 := wlb j (by omega)
    have w3 := wlb _ (by omega : frameAddr K j 0 ≤ frameAddr K j 1)
    have w4 := wlb _ le_rfl
    have w5 : wordLen (n : ℤ) ≤ G := (wordLen_mono (by omega)).trans hnG
    have w2' : wordLen (2 : ℤ) = 3 := by decide
    have a := fun d (h : d < 32) => adrLen_le_6 h
    have a1 := a 1 (by norm_num); have a4 := a 4 (by norm_num); have a10 := a 10 (by norm_num)
    have a11 := a 11 (by norm_num); have a14 := a 14 (by norm_num); have a16 := a 16 (by norm_num)
    have a23 := a 23 (by norm_num); have a26 := a 26 (by norm_num); have a30 := a 30 (by norm_num)
    have a31 := a 31 (by norm_num)
    have hG1 : 1 ≤ G := (one_le_wordLen _).trans hG
    omega

def pre2Is : List Instr := [.add 30 10 11, .load 0 30, .const 31 2]
def pre2 : Block :=
  (Block.straight pre2Is).seq ((Block.ite 0 (Block.straight [.div 20 0 31])
    (Block.straight [.const 20 0])).seq (Block.straight [.const 27 0]))

theorem pre2_noRand : pre2.NoRand :=
  (Block.noRand_straight (by simp [pre2Is])).seq (((Block.noRand_straight (by simp)).ite
    (Block.noRand_straight (by simp))).seq (Block.noRand_straight (by simp)))

theorem spec_pre2 (ω : ℕ → Bool) (K j G len : ℕ) (q0 : ℤ) (hK : 32 ≤ K)
    (hG : wordLen ((frameAddr K j 0 : ℕ) : ℤ) ≤ G) (hq : q0.toNat = len) :
    Spec ω pre2 (fun c => c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem (frameAddr K j 0) = q0)
      (fun c c' => c'.mem 20 = ((len / 2 : ℕ) : ℤ) ∧ c'.mem 27 = 0 ∧
        (∀ a, a ≠ 0 → a ≠ 20 → a ≠ 27 → a ≠ 30 → a ≠ 31 → c'.mem a = c.mem a) ∧
        c'.coins = c.coins ∧ c'.cost ≤ c.cost + 100 * (G + wordLen q0)) := by
  have hite := spec_ite (ω := ω) (r := 0) (pre := fun _ => True)
    (spec_straight ω [.div 20 0 31] (by simp [Instr.NonJump]))
    (spec_straight ω [.const 20 0] (by simp [Instr.NonJump]))
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
  refine (spec_seq (spec_straight ω pre2Is (by simp [pre2Is, Instr.NonJump]))
    (spec_seq hite (spec_straight ω [.const 27 0] (by simp [Instr.NonJump]))
      (fun _ _ _ _ _ _ => trivial))
    (fun _ _ _ _ _ _ => trivial)).conseq (fun _ _ _ => trivial) ?_
  intro c c3 _ _ ⟨h10, h11, hq0⟩ ⟨c', _, hc', c'', _, hpost, hc3⟩
  subst hc' hc3
  have e0 : (K : ℤ) + j = (frameAddr K j 0 : ℕ) := by push_cast [frameAddr]; ring
  have f0 : frameAddr K j 0 ≠ 30 := by have := le_frameAddr K j 0; omega
  have f0' : frameAddr K j 0 ≠ 0 := by have := le_frameAddr K j 0; omega
  have M1 : ({ execs pre2Is ω c with pc := 0 } : Config).mem =
      Function.update (Function.update (Function.update c.mem 30 (frameAddr K j 0 : ℤ)) 0 q0) 31 2 := by
    show (execs pre2Is ω c).mem = _
    simp only [pre2Is, execs, exec, Config.write, h10, h11]
    simp [Function.update_apply, e0, f0, hq0]
  have C1 : ({ execs pre2Is ω c with pc := 0 } : Config).coins = c.coins := by
    show (execs pre2Is ω c).coins = _; simp [pre2Is, execs, exec, Config.write]
  have K1 : ({ execs pre2Is ω c with pc := 0 } : Config).cost ≤ c.cost + 60 + 3 * G +
      wordLen q0 := by
    show (execs pre2Is ω c).cost ≤ _
    simp only [pre2Is, execs, exec, Config.write, h10, h11]
    simp [Function.update_apply, e0, f0, hq0]
    have fF : frameAddr K j 0 = K + j := by unfold frameAddr; ring
    have w1 := (wl_nat_le (show K ≤ frameAddr K j 0 by omega)).trans hG
    have w2 := (wl_nat_le (show j ≤ frameAddr K j 0 by omega)).trans hG
    have a := fun d (h : d < 32) => adrLen_le_6 h
    have a0 := a 0 (by norm_num); have a10 := a 10 (by norm_num); have a11 := a 11 (by norm_num)
    have a30 := a 30 (by norm_num); have a31 := a 31 (by norm_num)
    have w2' : wordLen (2 : ℤ) = 3 := by decide
    omega
  generalize ({ execs pre2Is ω c with pc := 0 } : Config) = c1 at M1 C1 K1 hpost
  have r0 : c1.mem 0 = q0 := by rw [M1]; simp
  have r31 : c1.mem 31 = 2 := by rw [M1]; simp
  have a := fun d (h : d < 32) => adrLen_le_6 h
  have a0 := a 0 (by norm_num); have a20 := a 20 (by norm_num); have a31 := a 31 (by norm_num)
  have a27 := a 27 (by norm_num)
  have wq := one_le_wordLen q0
  have w2' : wordLen (2 : ℤ) = 3 := by decide
  have hG1 : 1 ≤ G := (one_le_wordLen _).trans hG
  rcases hpost with ⟨hpos, hc''⟩ | ⟨hneg, c₂, _, hc₂, hc''⟩
  · subst hc''
    try simp only [Config.tick_mem] at hpos
    rw [r0] at hpos
    have hlen : q0 = (len : ℤ) := by rw [← hq]; omega
    refine ⟨?_, ?_, fun x h0 h20 h27 h30 h31 => ?_, ?_, ?_⟩
    · simp [execs, exec, Config.write, r0, r31, hlen]
    · simp [execs, exec, Config.write]
    · simp [execs, exec, Config.write, Function.update_apply, h0, h20, h27, M1, h30, h31]
    · simp [execs, exec, Config.write, C1]
    · simp [execs, exec, Config.write, r0, r31, testCost]
      rw [w2']; nlinarith
  · subst hc₂ hc''
    try simp only [Config.tick_mem] at hneg
    rw [r0] at hneg
    have hlen : len = 0 := by rw [← hq]; omega
    refine ⟨?_, ?_, fun x h0 h20 h27 h30 h31 => ?_, ?_, ?_⟩
    · simp [execs, exec, Config.write, hlen]
    · simp [execs, exec, Config.write]
    · simp [execs, exec, Config.write, Function.update_apply, h0, h20, h27, M1, h30, h31]
    · simp [execs, exec, Config.write, C1]
    · simp [execs, exec, Config.write, r0, testCost]
      nlinarith

theorem spec_pre2' (ω : ℕ → Bool) (K j G len : ℕ) (hK : 32 ≤ K)
    (hG : wordLen ((frameAddr K j 0 : ℕ) : ℤ) ≤ G) :
    Spec ω pre2 (fun c => c.mem 10 = K ∧ c.mem 11 = j ∧ (c.mem (frameAddr K j 0)).toNat = len)
      (fun c c' => c'.mem 20 = ((len / 2 : ℕ) : ℤ) ∧ c'.mem 27 = 0 ∧
        (∀ a, a ≠ 0 → a ≠ 20 → a ≠ 27 → a ≠ 30 → a ≠ 31 → c'.mem a = c.mem a) ∧
        c'.coins = c.coins ∧ c'.cost ≤ c.cost + 100 * (G + wordLen (c.mem (frameAddr K j 0)))) := by
  refine Spec.of_forall fun c₀ _ ⟨h10, h11, hq⟩ => ?_
  refine (spec_pre2 ω K j G len (c₀.mem (frameAddr K j 0)) hK hG hq).conseq ?_ ?_
  · intro c _ hc; subst hc; exact ⟨h10, h11, rfl⟩
  · intro c c' _ _ hc hp; subst hc; exact hp

def simR : SimRegs := ⟨10, 11, 5⟩

theorem simR_OK {K : ℕ} (hK : 32 ≤ K) : simR.OK K := by
  show 10 < K ∧ 11 < K ∧ 5 + 5 ≤ K ∧ 10 ≠ 11 ∧ (10 < 5 ∨ 5 + 5 ≤ 10) ∧ (11 < 5 ∨ 5 + 5 ≤ 11)
  omega

def callPart (Q : Program) : Block :=
  (Block.straight pre1Is).seq (copyLoop.seq ((simBlock simR Q).seq pre2))

theorem callPart_noRand (Q : Program) : (callPart Q).NoRand :=
  (Block.noRand_straight (by simp [pre1Is])).seq (copyLoop_noRand.seq
    ((simBlock_noRand simR Q).seq pre2_noRand))

theorem frameAddr_mono {K j i i' : ℕ} (h : i ≤ i') : frameAddr K j i ≤ frameAddr K j i' := by
  unfold frameAddr; nlinarith

/-- Kept cells of a call part. -/
def CallKept (K j a : ℕ) : Prop :=
  a ≠ 0 ∧ (a < 5 ∨ 10 ≤ a) ∧ a ≠ 14 ∧ a ≠ 16 ∧ a ≠ 17 ∧ a ≠ 18 ∧ a ≠ 19 ∧ a ≠ 20 ∧ a ≠ 23 ∧
    a ≠ 26 ∧ a ≠ 27 ∧ a ≠ 30 ∧ a ≠ 31 ∧ ∀ i, a ≠ frameAddr K j i

theorem arith_callPart (G n T : ℝ) (hG : 1 ≤ G) (hn : 0 ≤ n) (hT : 0 ≤ T) :
    300 * G + n * (300 * G * G + 47 + 3 * G) + 9 + 200 * (2 * G + 18) * T + 100 * (G + (G + T)) ≤
      1000 * G * G * (n + 1) + 5000 * G * T := by
  have A1 : (500 : ℝ) * G + 9 ≤ 1000 * G * G := by nlinarith
  have A2 : n * (300 * G * G + 47 + 3 * G) ≤ 1000 * G * G * n := by
    have : (300 : ℝ) * G * G + 47 + 3 * G ≤ 1000 * G * G := by nlinarith
    nlinarith
  have B1 : (200 : ℝ) * (2 * G + 18) * T + 100 * T ≤ 5000 * G * T := by
    have : (200 : ℝ) * (2 * G + 18) + 100 ≤ 5000 * G := by nlinarith
    nlinarith
  nlinarith

theorem spec_callPart (ω : ℕ → Bool) (Q : Program) (hQ : Deterministic Q) (n K j s0 G : ℕ)
    (ws out : List ℤ) (T : ℝ) (hK : 32 ≤ K) (hj : 3 ≤ j) (hjK : j < K) (hlen : ws.length = n)
    (ho : Outputs Q blankTape ((n : ℤ) :: ws) out) (hc : CostWithin Q blankTape ((n : ℤ) :: ws) T)
    (hG : wordLen (((frameAddr K 0 (s0 + n) + frameAddr K j (n + 2) : ℕ)) : ℤ) ≤ G)
    (hnG : wordLen ((n : ℤ) + 1) ≤ G) (hws : ∀ t (ht : t < n), wordLen (ws[t]'(by omega)) ≤ 3) :
    Spec ω (callPart Q)
      (fun c => c.mem 1 = n ∧ c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 22 = s0 ∧
        c.mem 24 = K ∧ c.mem 25 = 0 ∧
        (∀ t (ht : t < n), c.mem (frameAddr K 0 (s0 + t)) = ws[t]'(by omega)) ∧
        ∀ i, c.mem (frameAddr K j i) = 0)
      (fun c c' => FrameHolds c'.mem K j out ∧ c'.mem 20 = ((out.length / 2 : ℕ) : ℤ) ∧
        c'.mem 27 = 0 ∧ (∀ a, CallKept K j a → c'.mem a = c.mem a) ∧ c'.coins = c.coins ∧
        (c'.cost : ℝ) ≤ c.cost + 1000 * G * G * (n + 1) + 5000 * G * T) := by
  have hF : ∀ i, 32 ≤ frameAddr K j i := fun i => le_trans hK (le_frameAddr _ _ _)
  have hF0 : ∀ i, 32 ≤ frameAddr K 0 i := fun i => le_trans hK (le_frameAddr _ _ _)
  have hdisj0 : ∀ i i', frameAddr K 0 i ≠ frameAddr K j i' := by
    intro i i' h; have := (frameAddr_eq (by omega) hjK h).1; omega
  set W := frameAddr K 0 (s0 + n) + frameAddr K j (n + 2) with hWdef
  have hGF : ∀ i ≤ n + 2, wordLen ((frameAddr K j i : ℕ) : ℤ) ≤ G := fun i hi =>
    (wl_nat_le (show frameAddr K j i ≤ W by have := frameAddr_mono (K := K) (j := j) hi; omega)).trans hG
  have hR := simR_OK hK
  have hcp := spec_copyLoop ω n s0 2 K 0 K j W 3 (by omega) (by omega) (fun t _ => hF0 _)
    (fun t _ => hF _) (fun t _ t' _ => hdisj0 _ _)
    (fun t ht => by
      have := frameAddr_mono (K := K) (j := 0) (show s0 + t ≤ s0 + n by omega)
      have := frameAddr_mono (K := K) (j := j) (show 2 + t ≤ n + 2 by omega)
      omega)
  have hcq := spec_callQ' (j := j) hR ω hQ ho hc
  have hp2 := spec_pre2' ω K j G out.length hK (hGF 0 (by omega))
  have h1s := (spec_straight ω pre1Is (by simp [pre1Is, Instr.NonJump])).conseq
    (pre' := fun c => c.mem 1 = n ∧ c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 22 = s0 ∧
        c.mem 24 = K ∧ c.mem 25 = 0 ∧
        (∀ t (ht : t < n), c.mem (frameAddr K 0 (s0 + t)) = ws[t]'(by omega)) ∧
        ∀ i, c.mem (frameAddr K j i) = 0)
    (fun _ _ _ => trivial) (fun c c' _ _ hp h => And.intro h hp)
  have hcp' := hcp.conseq
    (pre' := fun c => (c.mem 4 = 1 ∧ c.mem 16 = 0 ∧ c.mem 22 = s0 ∧ c.mem 23 = 2 ∧ c.mem 24 = K ∧
        c.mem 25 = 0 ∧ c.mem 10 = K ∧ c.mem 26 = j ∧ c.mem 14 = n ∧
        ∀ t < n, wordLen (c.mem (frameAddr K 0 (s0 + t))) ≤ 3) ∧
      c.mem 11 = j ∧ c.mem (frameAddr K j 0) = (n : ℤ) + 1 ∧ c.mem (frameAddr K j 1) = n ∧
      (∀ i, 2 ≤ i → c.mem (frameAddr K j i) = 0) ∧
      (∀ t (ht : t < n), c.mem (frameAddr K 0 (s0 + t)) = ws[t]'(by omega)))
    (fun _ _ h => h.1) (fun c c' _ _ hp h => And.intro h hp)
  have hcq' := hcq.conseq (fun _ _ h => h) (fun c c' _ _ hp h => And.intro h hp)
  refine (spec_seq h1s (spec_seq hcp' (spec_seq hcq' hp2 ?m3) ?m2) ?m1).conseq
    (fun _ _ h => h) ?post
  case m1 =>
    intro c c1 _ _ ⟨h1, h4, h10, h11, h22, h24, h25, hsrc, hz⟩ ⟨hc1, _⟩
    subst hc1
    obtain ⟨E1, -, -⟩ := pre1Is_exec ω c n K j G h1 h4 h10 h11 hK (hGF 1 (by omega)) hnG
    have keep : ∀ a, 32 ≤ a → a ≠ frameAddr K j 0 → a ≠ frameAddr K j 1 →
        (execs pre1Is ω c).mem a = c.mem a := by
      intro a ha h0 h1'
      rw [E1]; simp only [Function.update_apply]
      split_ifs <;> first | omega | rfl
    have hne : frameAddr K j 0 ≠ frameAddr K j 1 := by
      intro h; have := frameAddr_inj (by omega) h; omega
    have keepR : ∀ a, a < 32 → a ≠ 30 → a ≠ 31 → a ≠ 23 → a ≠ 26 → a ≠ 16 → a ≠ 14 →
        (execs pre1Is ω c).mem a = c.mem a := by
      intro a ha h30 h31 h23 h26 h16 h14
      have := hF 0; have := hF 1
      rw [E1]; simp only [Function.update_apply]
      split_ifs <;> first | omega | rfl
    have hsrc' : ∀ t (ht : t < n), (execs pre1Is ω c).mem (frameAddr K 0 (s0 + t)) = ws[t]'(by omega) :=
      fun t ht => by rw [keep _ (hF0 _) (hdisj0 _ _) (hdisj0 _ _)]; exact hsrc t ht
    have f0 := hF 0
    have f1 := hF 1
    dsimp only
    have hzz : ∀ i, 2 ≤ i → (execs pre1Is ω c).mem (frameAddr K j i) = 0 := by
      intro i hi
      have h2 : frameAddr K j i ≠ frameAddr K j 0 := fun e => by
        have := frameAddr_inj (by omega) e; omega
      have h3 : frameAddr K j i ≠ frameAddr K j 1 := fun e => by
        have := frameAddr_inj (by omega) e; omega
      rw [keep _ (hF _) h2 h3, hz]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t ht => by rw [hsrc' t ht]; exact hws t ht⟩,
      ?_, ?_, ?_, hzz, hsrc'⟩
    all_goals try (rw [E1]; simp [Function.update_apply, h4, h22, h24, h25, h10, h11,
      show frameAddr K j 0 ≠ 4 by omega, show frameAddr K j 1 ≠ 4 by omega,
      show frameAddr K j 0 ≠ 16 by omega, show frameAddr K j 1 ≠ 16 by omega,
      show frameAddr K j 0 ≠ 22 by omega, show frameAddr K j 1 ≠ 22 by omega,
      show frameAddr K j 0 ≠ 23 by omega, show frameAddr K j 1 ≠ 23 by omega,
      show frameAddr K j 0 ≠ 24 by omega, show frameAddr K j 1 ≠ 24 by omega,
      show frameAddr K j 0 ≠ 25 by omega, show frameAddr K j 1 ≠ 25 by omega,
      show frameAddr K j 0 ≠ 10 by omega, show frameAddr K j 1 ≠ 10 by omega,
      show frameAddr K j 0 ≠ 26 by omega, show frameAddr K j 1 ≠ 26 by omega,
      show frameAddr K j 0 ≠ 14 by omega, show frameAddr K j 1 ≠ 14 by omega,
      show frameAddr K j 0 ≠ 11 by omega, show frameAddr K j 1 ≠ 11 by omega,
      show frameAddr K j 0 ≠ 30 by omega, show frameAddr K j 1 ≠ 30 by omega,
      show frameAddr K j 0 ≠ 31 by omega, show frameAddr K j 1 ≠ 31 by omega, hne]; done)
    all_goals (rw [keepR _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]; assumption)
  case m2 =>
    intro c1 c2 _ _ ⟨⟨_, _, _, _, _, _, h10, _, _, _⟩, h11, hF0v, hF1v, hz2, hsrc⟩
      ⟨⟨hdst, hkeep, _, _, _, _⟩, _⟩
    have keep : ∀ a, a ≠ 14 → a ≠ 16 → a ≠ 17 → a ≠ 18 → a ≠ 19 →
        (∀ t < n, a ≠ frameAddr K j (2 + t)) → c2.mem a = c1.mem a := hkeep
    have nd : ∀ i, i < 2 → ∀ t, frameAddr K j i ≠ frameAddr K j (2 + t) := fun i hi t e => by
      have := frameAddr_inj (by omega) e; omega
    refine ⟨?_, ?_, fun i => ?_⟩
    · show c2.mem 10 = K
      rw [keep 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun t _ => by have := hF (2 + t); omega), h10]
    · show c2.mem 11 = j
      rw [keep 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (fun t _ => by have := hF (2 + t); omega), h11]
    · have hk : ∀ i', (∀ t < n, i' ≠ 2 + t) → c2.mem (frameAddr K j i') = c1.mem (frameAddr K j i') :=
        fun i' hi' => keep _ (by have := hF i'; omega) (by have := hF i'; omega)
          (by have := hF i'; omega) (by have := hF i'; omega) (by have := hF i'; omega)
          (fun t ht e => hi' t ht (frameAddr_inj (by omega) e))
      rcases i with _ | _ | t
      · rw [hk 0 (fun t _ => by omega), hF0v]; simp [initMem, hlen]
      · rw [hk 1 (fun t _ => by omega), hF1v]; simp [initMem]
      · by_cases ht : t < n
        · have := hdst t ht
          rw [show frameAddr K j (t + 1 + 1) = frameAddr K j (2 + t) by congr 1; omega, this, hsrc t ht]
          simp [initMem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < ws.length by omega)]
        · rw [hk _ (fun t' ht' => by omega), hz2 _ (by omega)]
          simp [initMem, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show ws.length ≤ t by omega)]
  case m3 =>
    intro c2 c3 _ _ ⟨h10, h11, _⟩ ⟨⟨_, ⟨qm, hag, hout, _⟩, _⟩, _⟩
    have hr := hag.reg hR
    refine ⟨?_, ?_, ?_⟩
    · exact hr.1.trans h10
    · exact hr.2.trans h11
    · rw [hag.1 0]; exact (outputOf_cells hout).1
  case post =>
    intro c c4 _ _ ⟨h1, h4, h10, h11, h22, h24, h25, hsrc, hz⟩
      ⟨c1, _, ⟨hc1, _⟩, c2, _, ⟨⟨hdst, hkeep2, _, _, hco2, hcost2⟩, _⟩, c3, _,
        ⟨⟨hco3, ⟨qm, hag, hout, hwl⟩, hcost3⟩, _⟩, h20, h27, hkeep4, hco4, hcost4⟩
    obtain ⟨E1, E2, E3⟩ := pre1Is_exec ω c n K j G h1 h4 h10 h11 hK (hGF 1 (by omega)) hnG
    have M1 : c1.mem = (execs pre1Is ω c).mem := by rw [hc1]
    rw [E1] at M1
    have C1 : c1.coins = c.coins := by rw [hc1]; exact E2
    have K1 : c1.cost ≤ c.cost + 300 * G := by rw [hc1]; exact E3
    clear hc1 E1 E2 E3
    have hT : 0 ≤ T := by
      obtain ⟨t, _, ht⟩ := hc; exact le_trans (Nat.cast_nonneg _) ht
    have k4 : ∀ a, 32 ≤ a → c4.mem a = c3.mem a := fun a ha =>
      hkeep4 a (by omega) (by omega) (by omega) (by omega) (by omega)
    have hq0 : c3.mem (frameAddr K j 0) = qm 0 := hag.1 0
    refine ⟨fun i hi => ?_, h20, h27, fun a ha => ?_, ?_, ?_⟩
    · rw [k4 _ (hF _), hag.1 (i + 1)]; exact (outputOf_cells hout).2 i hi
    · obtain ⟨h0, h5, h14, h16, h17, h18, h19, h20', h23, h26, h27', h30, h31, hfj⟩ := ha
      rw [hkeep4 a h0 h20' h27' h30 h31]
      rw [hag.2 a h5 hfj]
      rw [hkeep2 a h14 h16 h17 h18 h19 (fun t _ => hfj _)]
      rw [M1]
      have := hfj 0; have := hfj 1
      simp only [Function.update_apply]
      split_ifs <;> first | omega | rfl
    · rw [hco4, hco3, hco2]; exact C1
    · -- cost
      have c1c : (c1.cost : ℝ) ≤ c.cost + 300 * G := by exact_mod_cast K1
      have hWl : wordLen (W : ℤ) ≤ G := hG
      have hnl : wordLen (n : ℤ) ≤ G := (wordLen_mono (by omega)).trans hnG
      have lc : loopCost 14 4 n ≤ 41 + 3 * G := by
        unfold loopCost
        have := adrLen_le_6 (d := 14) (by norm_num); have := adrLen_le_6 (d := 4) (by norm_num)
        omega
      have hG1 : 1 ≤ G := (one_le_wordLen _).trans hnG
      have WW : wordLen (W : ℤ) * wordLen (W : ℤ) ≤ G * G := Nat.mul_le_mul hWl hWl
      have c2c : (c2.cost : ℝ) ≤ c1.cost + n * (300 * G * G + 47 + 3 * G) + 9 := by
        have a14 := adrLen_le_6 (d := 14) (by norm_num)
        have : c2.cost ≤ c1.cost + n * (300 * G * G + 47 + 3 * G) + 9 := by
          refine le_trans hcost2 ?_
          have h3 : 300 * wordLen (W : ℤ) * wordLen (W : ℤ) ≤ 300 * G * G := by
            rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ WW
          have : n * ((300 * wordLen (W : ℤ) * wordLen (W : ℤ) + 2 * 3) + loopCost 14 4 n) ≤
              n * (300 * G * G + 47 + 3 * G) := Nat.mul_le_mul_left _ (by omega)
          omega
        exact_mod_cast this
      have hSW : (simR.W K j : ℝ) ≤ 2 * G + 18 := by
        have : simR.W K j ≤ 2 * G + 18 := by
          show wordLen (K : ℤ) + wordLen (j : ℤ) + adrLen (5 + 5) + adrLen 10 + adrLen 11 ≤ _
          have := (wl_nat_le (show K ≤ W by
            have := le_frameAddr K j (n + 2); omega)).trans hWl
          have := (wl_nat_le (show j ≤ W by
            have : j ≤ frameAddr K j (n + 2) := by unfold frameAddr; omega
            omega)).trans hWl
          have := adrLen_le_6 (d := 5 + 5) (by norm_num)
          have := adrLen_le_6 (d := 10) (by norm_num); have := adrLen_le_6 (d := 11) (by norm_num)
          omega
        exact_mod_cast this
      have hq : (wordLen (qm 0) : ℝ) ≤ G + T := by
        have : ((((n : ℤ) :: ws).length : ℕ) : ℤ) = (n : ℤ) + 1 := by simp [hlen]
        rw [this] at hwl
        have : (wordLen ((n : ℤ) + 1) : ℝ) ≤ G := by exact_mod_cast hnG
        linarith
      have c4c : (c4.cost : ℝ) ≤ c3.cost + 100 * (G + wordLen (qm 0)) := by
        rw [← hq0]; exact_mod_cast hcost4
      have hGr : (1 : ℝ) ≤ G := by exact_mod_cast hG1
      have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have e1 : (200 : ℝ) * simR.W K j * T ≤ 200 * (2 * G + 18) * T := by gcongr
      have := arith_callPart (G : ℝ) n T hGr hnr hT
      linarith

end C33
end SubsetSumPartialMatch.SubsetSum

-- ===== part D =====
/-! C33 part D: one string (call + edge loop). -/

namespace SubsetSumPartialMatch.SubsetSum
namespace C33

theorem idx_le_frameAddr {K j i : ℕ} (hK : 1 ≤ K) : i ≤ frameAddr K j i := by
  unfold frameAddr; nlinarith

theorem wl_tabAddr_le (K G : ℕ) (v : ℤ) (hKG : wordLen (K : ℤ) ≤ G) :
    wordLen ((tabAddr K v : ℕ) : ℤ) ≤ wordLen v + G + 6 := by
  rcases lt_or_ge 0 v with hv | hv
  · rw [tabAddr_pos hv]
    have h1 : wordLen (v + 1) ≤ wordLen v + 2 := (wordLen_add_le v 1).trans (by simp)
    have h2 := wordLen_mul_le_add (v + 1) (K : ℤ)
    have h3 := wordLen_add_le ((v + 1) * K) 1
    have h4 : wordLen (1 : ℤ) = 2 := by decide
    omega
  · rw [tabAddr_nonpos hv]
    have h1 : wordLen (1 - v) ≤ wordLen v + 2 := (wordLen_sub_le 1 v).trans (by simp; omega)
    have h2 := wordLen_mul_le_add (1 - v) (K : ℤ)
    have h3 := wordLen_add_le ((1 - v) * K) 1
    have h3' := wordLen_add_le ((1 - v) * K + 1) 1
    have h4 : wordLen (1 : ℤ) = 2 := by decide
    omega

theorem sum_edgeCost_le (K G E : ℕ) (out : List ℤ) (hKG : wordLen (K : ℤ) ≤ G) (hG1 : 1 ≤ G)
    (hE : 2 * E ≤ out.length) :
    ∑ k ∈ Finset.range E, edgeCost K G out k ≤ 510 * G * G * (3 * E + wordsLen out) := by
  have h1 : ∀ k, edgeCost K G out k ≤ 510 * G * (G + (wordLen (ev out k) + wordLen (ew out k))) := by
    intro k
    unfold edgeCost
    have := wl_tabAddr_le K G (ev out k) hKG
    have := one_le_wordLen (ev out k); have := one_le_wordLen (ew out k)
    nlinarith
  have h2 : ∀ E', ∑ k ∈ Finset.range E', (wordLen (ev out k) + wordLen (ew out k)) =
      ∑ i ∈ Finset.range (2 * E'), wordLen (out.getD i 0) := by
    intro E'
    induction E' with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp [ev, ew]; ring
  have h3 := sum_range_wordLen_getD_le out (2 * E)
  calc ∑ k ∈ Finset.range E, edgeCost K G out k
      ≤ ∑ k ∈ Finset.range E, 510 * G * (G + (wordLen (ev out k) + wordLen (ew out k))) :=
        Finset.sum_le_sum fun k _ => h1 k
    _ = 510 * G * (E * G + ∑ k ∈ Finset.range E, (wordLen (ev out k) + wordLen (ew out k))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
    _ ≤ 510 * G * (E * G + (wordsLen out + 2 * E)) := by
        rw [h2]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ 510 * G * G * (3 * E + wordsLen out) := by
        rw [mul_assoc (510 * G) G]
        apply Nat.mul_le_mul_left
        nlinarith

def postIs : List Instr := [.add 11 11 4, .add 22 22 1]

theorem postIs_exec (ω : ℕ → Bool) (c : Config) (n j s0 G : ℕ) (h1 : c.mem 1 = n)
    (h4 : c.mem 4 = 1) (h11 : c.mem 11 = j) (h22 : c.mem 22 = s0) (hj : wordLen (j : ℤ) ≤ G)
    (hs : wordLen (s0 : ℤ) ≤ G) (hn : wordLen (n : ℤ) ≤ G) :
    (execs postIs ω c).mem = Function.update (Function.update c.mem 11 ((j : ℤ) + 1)) 22
      ((s0 : ℤ) + n) ∧ (execs postIs ω c).coins = c.coins ∧
    (execs postIs ω c).cost ≤ c.cost + 50 + 3 * G := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [postIs, execs, exec, Config.write, h1, h4, h11, h22]
    simp [Function.update_apply, h1, h22]
  · simp [postIs, execs, exec, Config.write]
  · simp only [postIs, execs, exec, Config.write, h1, h4, h11, h22]
    simp [Function.update_apply, h1, h22]
    have a := fun d (h : d < 32) => adrLen_le_6 h
    have a1 := a 1 (by norm_num); have a4 := a 4 (by norm_num); have a11 := a 11 (by norm_num)
    have a22 := a 22 (by norm_num)
    omega

def strA (Q : Program) : Block := (callPart Q).seq ((loopB 20 4 edgeA).seq (Block.straight postIs))
def strB (Q : Program) : Block := (callPart Q).seq ((loopB 20 4 edgeB).seq (Block.straight postIs))

theorem strA_noRand (Q : Program) : (strA Q).NoRand :=
  (callPart_noRand Q).seq ((loopB_noRand edgeA_noRand).seq (Block.noRand_straight (by simp [postIs])))
theorem strB_noRand (Q : Program) : (strB Q).NoRand :=
  (callPart_noRand Q).seq ((loopB_noRand edgeB_noRand).seq (Block.noRand_straight (by simp [postIs])))

def StrKeptA (K j a : ℕ) : Prop :=
  CallKept K j a ∧ a ≠ 11 ∧ a ≠ 22 ∧ a ≠ 28 ∧ a ≠ 29 ∧ ∀ v, a ≠ tabAddr K v

theorem arith_strA (G n E Lo Wo T : ℝ) (hG : 1 ≤ G) (hn : 0 ≤ n) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hELo : E ≤ Lo) (hWo : 0 ≤ Wo) :
    1000 * G * G * (n + 1) + 5000 * G * T + (510 * G * G * (3 * E + Wo) + E * (41 + 3 * G) + 9) +
      (50 + 3 * G) ≤ 3000 * G * G * (n + 1 + Lo + Wo) + 5000 * G * T := by
  have h1 : (1 : ℝ) ≤ G * G := by nlinarith
  have h2' : (41 : ℝ) + 3 * G ≤ 44 * G * G := by nlinarith
  have h2 : E * (41 + 3 * G) ≤ 44 * G * G * E := by
    have := mul_le_mul_of_nonneg_left h2' hE; linarith
  have h3 : (59 : ℝ) + 3 * G ≤ 62 * G * G := by nlinarith
  have h4 : G * G * E ≤ G * G * Lo := by nlinarith
  nlinarith

theorem spec_strA (ω : ℕ → Bool) (Q : Program) (hQ : Deterministic Q) (n K j s0 G M Lo Wo : ℕ)
    (ws out : List ℤ) (T : ℝ) (hK : 32 ≤ K) (hj : 3 ≤ j) (hjK : j < K) (hlen : ws.length = n)
    (ho : Outputs Q blankTape ((n : ℤ) :: ws) out) (hc : CostWithin Q blankTape ((n : ℤ) :: ws) T)
    (hLo : out.length ≤ Lo) (hWo : wordsLen out ≤ Wo) (hM : 0 < M)
    (hG : wordLen (((frameAddr K 0 (s0 + n) + frameAddr K j (n + 2 + Lo) : ℕ)) : ℤ) ≤ G)
    (hnG : wordLen ((n : ℤ) + 1) ≤ G) (hMG : wordLen (M : ℤ) ≤ G)
    (hws : ∀ t (ht : t < n), wordLen (ws[t]'(by omega)) ≤ 3) (base : ℤ → ℤ) :
    Spec ω (strA Q)
      (fun c => c.mem 1 = n ∧ c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 12 = M ∧
        c.mem 22 = s0 ∧ c.mem 24 = K ∧ c.mem 25 = 0 ∧
        (∀ t (ht : t < n), c.mem (frameAddr K 0 (s0 + t)) = ws[t]'(by omega)) ∧
        (∀ i, c.mem (frameAddr K j i) = 0) ∧ ∀ v, c.mem (tabAddr K v) = base v % M)
      (fun c c' => (∀ v, c'.mem (tabAddr K v) = (base v + coefPart out (out.length / 2) v) % M) ∧
        c'.mem 11 = j + 1 ∧ c'.mem 22 = s0 + n ∧ (∀ a, StrKeptA K j a → c'.mem a = c.mem a) ∧
        c'.coins = c.coins ∧
        (c'.cost : ℝ) ≤ c.cost + 3000 * G * G * (n + 1 + Lo + Wo) + 5000 * G * T) := by
  have hW : frameAddr K 0 (s0 + n) + frameAddr K j (n + 2) ≤
      frameAddr K 0 (s0 + n) + frameAddr K j (n + 2 + Lo) := by
    have := frameAddr_mono (K := K) (j := j) (show n + 2 ≤ n + 2 + Lo by omega); omega
  have hcall := spec_callPart ω Q hQ n K j s0 G ws out T hK hj hjK hlen ho hc
    ((wl_nat_le hW).trans hG) hnG hws
  have hcall' := hcall.conseq
    (pre' := fun c => c.mem 1 = n ∧ c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 12 = M ∧
        c.mem 22 = s0 ∧ c.mem 24 = K ∧ c.mem 25 = 0 ∧
        (∀ t (ht : t < n), c.mem (frameAddr K 0 (s0 + t)) = ws[t]'(by omega)) ∧
        (∀ i, c.mem (frameAddr K j i) = 0) ∧ ∀ v, c.mem (tabAddr K v) = base v % M)
    (fun c _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩)
    (fun c c' _ _ hp h => And.intro h hp)
  have hFG : ∀ i ≤ n + 2 + Lo, wordLen ((frameAddr K j i : ℕ) : ℤ) ≤ G := fun i hi =>
    (wl_nat_le (show frameAddr K j i ≤ frameAddr K 0 (s0 + n) + frameAddr K j (n + 2 + Lo) by
      have := frameAddr_mono (K := K) (j := j) hi; omega)).trans hG
  have hloop := spec_edgeLoopA ω out (out.length / 2) K j M G hK hj hjK hM (by omega)
    (fun k hk => hFG _ (by omega)) hMG base
  have hloop' := hloop.conseq (fun _ _ h => h) (fun c c' _ _ hp h => And.intro h hp)
  have hps := spec_straight ω postIs (by simp [postIs, Instr.NonJump])
  have kreg : ∀ a, (a = 1 ∨ a = 4 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 22 ∨ a = 21) →
      CallKept K j a := by
    intro a ha
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega,
      fun i => by have := le_frameAddr K j i; omega⟩
  have ktab : ∀ v, CallKept K j (tabAddr K v) := by
    intro v
    have := le_tabAddr K v
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, fun i => tabAddr_ne_frame hj hjK v⟩
  refine (spec_seq hcall' (spec_seq hloop' hps (fun _ _ _ _ _ _ => trivial)) ?mA).conseq
    (fun _ _ h => h) ?post
  case mA =>
    intro c c1 _ _ ⟨h1, h4, h10, h11, h12, h22, h24, h25, hsrc, hz, htab⟩
      ⟨⟨hFr, h20, h27, hkeep, _, _⟩, _⟩
    refine ⟨?_, ?_, ?_, ?_, h27, h20, hFr, fun v => ?_⟩
    · rw [hkeep 4 (kreg 4 (by omega)), h4]
    · rw [hkeep 10 (kreg 10 (by omega)), h10]
    · rw [hkeep 11 (kreg 11 (by omega)), h11]
    · rw [hkeep 12 (kreg 12 (by omega)), h12]
    · rw [hkeep _ (ktab v), htab v]
  case post =>
    intro c c3 _ _ ⟨h1, h4, h10, h11, h12, h22, h24, h25, hsrc, hz, htab⟩
      ⟨c1, _, ⟨⟨hFr, h20, h27, hkeep1, hco1, hcost1⟩, _⟩, c2, _,
        ⟨⟨htab2, hkeep2, hco2, hcost2⟩, _⟩, hc3⟩
    have hKG : wordLen (K : ℤ) ≤ G := hFG 0 (by omega) |>.trans' (wl_nat_le (le_frameAddr _ _ _))
    have k12 : ∀ a, CallKept K j a → a ≠ 28 → a ≠ 29 → (∀ v, a ≠ tabAddr K v) →
        c2.mem a = c.mem a := by
      intro a ha h28 h29 ht
      obtain ⟨h0, h5, h14, h16, h17, h18, h19, h20', h23, h26, h27', h30, h31, _⟩ := ha
      rw [hkeep2 a h20' h27' h28 h29 h30 h31 ht, hkeep1 a ⟨h0, h5, h14, h16, h17, h18, h19, h20',
        h23, h26, h27', h30, h31, by assumption⟩]
    have r : ∀ a, (a = 1 ∨ a = 4 ∨ a = 11 ∨ a = 22) → c2.mem a = c.mem a := by
      intro a ha
      exact k12 a (kreg a (by omega)) (by omega) (by omega)
        (fun v => by have := le_tabAddr K v; omega)
    have wj : wordLen (j : ℤ) ≤ G :=
      (wl_nat_le (show j ≤ frameAddr K j 0 by unfold frameAddr; omega)).trans (hFG 0 (by omega))
    have ws0 : wordLen (s0 : ℤ) ≤ G :=
      (wl_nat_le (show s0 ≤ frameAddr K 0 (s0 + n) + frameAddr K j (n + 2 + Lo) by
        have : s0 + n ≤ frameAddr K 0 (s0 + n) := idx_le_frameAddr (by omega)
        omega)).trans hG
    have wn : wordLen (n : ℤ) ≤ G := (wordLen_mono (by omega)).trans hnG
    obtain ⟨P1, P2, P3⟩ := postIs_exec ω c2 n j s0 G (by rw [r 1 (by omega), h1])
      (by rw [r 4 (by omega), h4]) (by rw [r 11 (by omega), h11]) (by rw [r 22 (by omega), h22])
      wj ws0 wn
    subst hc3
    refine ⟨fun v => ?_, ?_, ?_, fun a ha => ?_, ?_, ?_⟩
    · show (execs postIs ω c2).mem _ = _
      have := le_tabAddr K v
      rw [P1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), htab2 v]
    · show (execs postIs ω c2).mem 11 = _
      rw [P1]; simp
    · show (execs postIs ω c2).mem 22 = _
      rw [P1]; simp
    · show (execs postIs ω c2).mem a = _
      obtain ⟨hk, h11', h22', h28, h29, ht⟩ := ha
      rw [P1, Function.update_of_ne h22', Function.update_of_ne h11']
      exact k12 a hk h28 h29 ht
    · show (execs postIs ω c2).coins = _
      rw [P2, hco2, hco1]
    · show ((execs postIs ω c2).cost : ℝ) ≤ _
      set E := out.length / 2 with hEdef
      have hsum := sum_edgeCost_le K G E out hKG ((one_le_wordLen _).trans hKG) (by omega)
      have hEG : wordLen (E : ℤ) ≤ G :=
        (wl_nat_le (show E ≤ frameAddr K j (n + 2 + Lo) by
          have : n + 2 + Lo ≤ frameAddr K j (n + 2 + Lo) := idx_le_frameAddr (by omega)
          omega)).trans (hFG _ le_rfl)
      have hlc : loopCost 20 4 E ≤ 41 + 3 * G := by
        unfold loopCost
        have := adrLen_le_6 (d := 20) (by norm_num); have := adrLen_le_6 (d := 4) (by norm_num)
        omega
      have a20 := adrLen_le_6 (d := 20) (by norm_num)
      have c2b : c2.cost ≤ c1.cost + (510 * G * G * (3 * E + Wo) + E * (41 + 3 * G) + 9) := by
        have : 510 * G * G * (3 * E + wordsLen out) ≤ 510 * G * G * (3 * E + Wo) :=
          Nat.mul_le_mul_left _ (by omega)
        have : E * loopCost 20 4 E ≤ E * (41 + 3 * G) := Nat.mul_le_mul_left _ hlc
        omega
      have c3b : (execs postIs ω c2).cost ≤ c2.cost + (50 + 3 * G) := by omega
      have c2r : (c2.cost : ℝ) ≤ c1.cost + (510 * G * G * (3 * E + Wo) + E * (41 + 3 * G) + 9) := by
        exact_mod_cast c2b
      have c3r : ((execs postIs ω c2).cost : ℝ) ≤ c2.cost + (50 + 3 * G) := by exact_mod_cast c3b
      have hT : 0 ≤ T := by
        obtain ⟨t, _, ht⟩ := hc; exact le_trans (Nat.cast_nonneg _) ht
      have hGr : (1 : ℝ) ≤ G := by exact_mod_cast (one_le_wordLen _).trans hKG
      have hELo : (E : ℝ) ≤ Lo := by exact_mod_cast (show E ≤ Lo by omega)
      have := arith_strA (G : ℝ) n E Lo Wo T hGr (Nat.cast_nonneg _) hT (Nat.cast_nonneg _) hELo
        (Nat.cast_nonneg _)
      push_cast at c2r
      linarith

def StrKeptB (K j a : ℕ) : Prop :=
  CallKept K j a ∧ a ≠ 11 ∧ a ≠ 21 ∧ a ≠ 22 ∧ a ≠ 28 ∧ a ≠ 29

theorem spec_strB (ω : ℕ → Bool) (Q : Program) (hQ : Deterministic Q) (n K j s0 G M Lo Wo : ℕ)
    (ws out : List ℤ) (T : ℝ) (hK : 32 ≤ K) (hj : 3 ≤ j) (hjK : j < K) (hlen : ws.length = n)
    (ho : Outputs Q blankTape ((n : ℤ) :: ws) out) (hc : CostWithin Q blankTape ((n : ℤ) :: ws) T)
    (hLo : out.length ≤ Lo) (hWo : wordsLen out ≤ Wo) (hM : 0 < M)
    (hG : wordLen (((frameAddr K 0 (s0 + n) + frameAddr K j (n + 2 + Lo) : ℕ)) : ℤ) ≤ G)
    (hnG : wordLen ((n : ℤ) + 1) ≤ G) (hMG : wordLen (M : ℤ) ≤ G)
    (hws : ∀ t (ht : t < n), wordLen (ws[t]'(by omega)) ≤ 3) (Tb : ℤ → ℤ)
    (hTb : ∀ v, 0 ≤ Tb v ∧ Tb v < M) (Sb : ℤ) :
    Spec ω (strB Q)
      (fun c => c.mem 1 = n ∧ c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 12 = M ∧
        c.mem 22 = s0 ∧ c.mem 24 = K ∧ c.mem 25 = 0 ∧
        (∀ t (ht : t < n), c.mem (frameAddr K 0 (s0 + t)) = ws[t]'(by omega)) ∧
        (∀ i, c.mem (frameAddr K j i) = 0) ∧ (∀ v, c.mem (tabAddr K v) = Tb v) ∧
        c.mem 21 = Sb % M)
      (fun c c' => c'.mem 21 = (Sb + dotPart Tb out (out.length / 2)) % M ∧
        c'.mem 11 = j + 1 ∧ c'.mem 22 = s0 + n ∧ (∀ a, StrKeptB K j a → c'.mem a = c.mem a) ∧
        c'.coins = c.coins ∧
        (c'.cost : ℝ) ≤ c.cost + 3000 * G * G * (n + 1 + Lo + Wo) + 5000 * G * T) := by
  have hW : frameAddr K 0 (s0 + n) + frameAddr K j (n + 2) ≤
      frameAddr K 0 (s0 + n) + frameAddr K j (n + 2 + Lo) := by
    have := frameAddr_mono (K := K) (j := j) (show n + 2 ≤ n + 2 + Lo by omega); omega
  have hcall := spec_callPart ω Q hQ n K j s0 G ws out T hK hj hjK hlen ho hc
    ((wl_nat_le hW).trans hG) hnG hws
  have hcall' := hcall.conseq
    (pre' := fun c => c.mem 1 = n ∧ c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = j ∧ c.mem 12 = M ∧
        c.mem 22 = s0 ∧ c.mem 24 = K ∧ c.mem 25 = 0 ∧
        (∀ t (ht : t < n), c.mem (frameAddr K 0 (s0 + t)) = ws[t]'(by omega)) ∧
        (∀ i, c.mem (frameAddr K j i) = 0) ∧ (∀ v, c.mem (tabAddr K v) = Tb v) ∧
        c.mem 21 = Sb % M)
    (fun c _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩)
    (fun c c' _ _ hp h => And.intro h hp)
  have hFG : ∀ i ≤ n + 2 + Lo, wordLen ((frameAddr K j i : ℕ) : ℤ) ≤ G := fun i hi =>
    (wl_nat_le (show frameAddr K j i ≤ frameAddr K 0 (s0 + n) + frameAddr K j (n + 2 + Lo) by
      have := frameAddr_mono (K := K) (j := j) hi; omega)).trans hG
  have hloop := spec_edgeLoopB ω out (out.length / 2) K j M G hK hj hjK hM (by omega)
    (fun k hk => hFG _ (by omega)) hMG Tb hTb Sb
  have hloop' := hloop.conseq (fun _ _ h => h) (fun c c' _ _ hp h => And.intro h hp)
  have hps := spec_straight ω postIs (by simp [postIs, Instr.NonJump])
  have kreg : ∀ a, (a = 1 ∨ a = 4 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 22 ∨ a = 21) →
      CallKept K j a := by
    intro a ha
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega,
      fun i => by have := le_frameAddr K j i; omega⟩
  have ktab : ∀ v, CallKept K j (tabAddr K v) := by
    intro v
    have := le_tabAddr K v
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, fun i => tabAddr_ne_frame hj hjK v⟩
  refine (spec_seq hcall' (spec_seq hloop' hps (fun _ _ _ _ _ _ => trivial)) ?mA).conseq
    (fun _ _ h => h) ?post
  case mA =>
    intro c c1 _ _ ⟨h1, h4, h10, h11, h12, h22, h24, h25, hsrc, hz, htab, h21⟩
      ⟨⟨hFr, h20, h27, hkeep, _, _⟩, _⟩
    refine ⟨?_, ?_, ?_, ?_, h27, h20, hFr, fun v => ?_, ?_⟩
    · rw [hkeep 4 (kreg 4 (by omega)), h4]
    · rw [hkeep 10 (kreg 10 (by omega)), h10]
    · rw [hkeep 11 (kreg 11 (by omega)), h11]
    · rw [hkeep 12 (kreg 12 (by omega)), h12]
    · rw [hkeep _ (ktab v), htab v]
    · rw [hkeep 21 (kreg 21 (by omega)), h21]
  case post =>
    intro c c3 _ _ ⟨h1, h4, h10, h11, h12, h22, h24, h25, hsrc, hz, htab, h21⟩
      ⟨c1, _, ⟨⟨hFr, h20, h27, hkeep1, hco1, hcost1⟩, _⟩, c2, _,
        ⟨⟨htab2, hkeep2, hco2, hcost2⟩, _⟩, hc3⟩
    have hKG : wordLen (K : ℤ) ≤ G := hFG 0 (by omega) |>.trans' (wl_nat_le (le_frameAddr _ _ _))
    have k12 : ∀ a, CallKept K j a → a ≠ 21 → a ≠ 28 → a ≠ 29 →
        c2.mem a = c.mem a := by
      intro a ha h21' h28 h29
      obtain ⟨h0, h5, h14, h16, h17, h18, h19, h20', h23, h26, h27', h30, h31, _⟩ := ha
      rw [hkeep2 a h20' h21' h27' h28 h29 h30 h31, hkeep1 a ⟨h0, h5, h14, h16, h17, h18, h19, h20',
        h23, h26, h27', h30, h31, by assumption⟩]
    have r : ∀ a, (a = 1 ∨ a = 4 ∨ a = 11 ∨ a = 22) → c2.mem a = c.mem a := by
      intro a ha
      exact k12 a (kreg a (by omega)) (by omega) (by omega) (by omega)
    have wj : wordLen (j : ℤ) ≤ G :=
      (wl_nat_le (show j ≤ frameAddr K j 0 by unfold frameAddr; omega)).trans (hFG 0 (by omega))
    have ws0 : wordLen (s0 : ℤ) ≤ G :=
      (wl_nat_le (show s0 ≤ frameAddr K 0 (s0 + n) + frameAddr K j (n + 2 + Lo) by
        have : s0 + n ≤ frameAddr K 0 (s0 + n) := idx_le_frameAddr (by omega)
        omega)).trans hG
    have wn : wordLen (n : ℤ) ≤ G := (wordLen_mono (by omega)).trans hnG
    obtain ⟨P1, P2, P3⟩ := postIs_exec ω c2 n j s0 G (by rw [r 1 (by omega), h1])
      (by rw [r 4 (by omega), h4]) (by rw [r 11 (by omega), h11]) (by rw [r 22 (by omega), h22])
      wj ws0 wn
    subst hc3
    refine ⟨?_, ?_, ?_, fun a ha => ?_, ?_, ?_⟩
    · show (execs postIs ω c2).mem 21 = _
      rw [P1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), htab2]
    · show (execs postIs ω c2).mem 11 = _
      rw [P1]; simp
    · show (execs postIs ω c2).mem 22 = _
      rw [P1]; simp
    · show (execs postIs ω c2).mem a = _
      obtain ⟨hk, h11', h21', h22', h28, h29⟩ := ha
      rw [P1, Function.update_of_ne h22', Function.update_of_ne h11']
      exact k12 a hk h21' h28 h29
    · show (execs postIs ω c2).coins = _
      rw [P2, hco2, hco1]
    · show ((execs postIs ω c2).cost : ℝ) ≤ _
      set E := out.length / 2 with hEdef
      have hsum := sum_edgeCost_le K G E out hKG ((one_le_wordLen _).trans hKG) (by omega)
      have hEG : wordLen (E : ℤ) ≤ G :=
        (wl_nat_le (show E ≤ frameAddr K j (n + 2 + Lo) by
          have : n + 2 + Lo ≤ frameAddr K j (n + 2 + Lo) := idx_le_frameAddr (by omega)
          omega)).trans (hFG _ le_rfl)
      have hlc : loopCost 20 4 E ≤ 41 + 3 * G := by
        unfold loopCost
        have := adrLen_le_6 (d := 20) (by norm_num); have := adrLen_le_6 (d := 4) (by norm_num)
        omega
      have a20 := adrLen_le_6 (d := 20) (by norm_num)
      have c2b : c2.cost ≤ c1.cost + (510 * G * G * (3 * E + Wo) + E * (41 + 3 * G) + 9) := by
        have : 510 * G * G * (3 * E + wordsLen out) ≤ 510 * G * G * (3 * E + Wo) :=
          Nat.mul_le_mul_left _ (by omega)
        have : E * loopCost 20 4 E ≤ E * (41 + 3 * G) := Nat.mul_le_mul_left _ hlc
        omega
      have c3b : (execs postIs ω c2).cost ≤ c2.cost + (50 + 3 * G) := by omega
      have c2r : (c2.cost : ℝ) ≤ c1.cost + (510 * G * G * (3 * E + Wo) + E * (41 + 3 * G) + 9) := by
        exact_mod_cast c2b
      have c3r : ((execs postIs ω c2).cost : ℝ) ≤ c2.cost + (50 + 3 * G) := by exact_mod_cast c3b
      have hT : 0 ≤ T := by
        obtain ⟨t, _, ht⟩ := hc; exact le_trans (Nat.cast_nonneg _) ht
      have hGr : (1 : ℝ) ≤ G := by exact_mod_cast (one_le_wordLen _).trans hKG
      have hELo : (E : ℝ) ≤ Lo := by exact_mod_cast (show E ≤ Lo by omega)
      have := arith_strA (G : ℝ) n E Lo Wo T hGr (Nat.cast_nonneg _) hT (Nat.cast_nonneg _) hELo
        (Nat.cast_nonneg _)
      push_cast at c2r
      linarith

end C33
end SubsetSumPartialMatch.SubsetSum

-- ===== part E =====
/-! C33 part E: the loops over A and over B. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace C33

/-- Cells kept by an outer loop that used frames `jb, …, jb + cnt - 1`. -/
def OuterKept (K jb cnt x : ℕ) : Prop :=
  x ≠ 0 ∧ (x < 5 ∨ 10 ≤ x) ∧ x ≠ 11 ∧ x ≠ 13 ∧ x ≠ 14 ∧ x ≠ 16 ∧ x ≠ 17 ∧ x ≠ 18 ∧ x ≠ 19 ∧
    x ≠ 20 ∧ x ≠ 21 ∧ x ≠ 22 ∧ x ≠ 23 ∧ x ≠ 26 ∧ x ≠ 27 ∧ x ≠ 28 ∧ x ≠ 29 ∧ x ≠ 30 ∧ x ≠ 31 ∧
    (∀ v, x ≠ tabAddr K v) ∧ ∀ j', jb ≤ j' → j' < jb + cnt → ∀ i, x ≠ frameAddr K j' i

def tabSum (outs : ℕ → List ℤ) (k : ℕ) (v : ℤ) : ℤ :=
  ∑ i ∈ Finset.range k, coefPart (outs i) ((outs i).length / 2) v

def dotSum (Tb : ℤ → ℤ) (outs : ℕ → List ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, dotPart Tb (outs i) ((outs i).length / 2)

theorem spec_outerA (ω : ℕ → Bool) (Q : Program) (hQ : Deterministic Q)
    (a n K M G Lo Wo jb sb Tn : ℕ) (wss outs : ℕ → List ℤ) (hK : 32 ≤ K) (hjb : 3 ≤ jb)
    (hjK : jb + a < K) (hM : 0 < M)
    (hlen : ∀ k < a, (wss k).length = n)
    (ho : ∀ k < a, Outputs Q blankTape ((n : ℤ) :: wss k) (outs k))
    (hc : ∀ k < a, CostWithin Q blankTape ((n : ℤ) :: wss k) Tn)
    (hLo : ∀ k < a, (outs k).length ≤ Lo) (hWo : ∀ k < a, wordsLen (outs k) ≤ Wo)
    (hG : wordLen (((frameAddr K 0 (sb + a * n) + frameAddr K (jb + a) (n + 2 + Lo) : ℕ)) : ℤ) ≤ G)
    (hnG : wordLen ((n : ℤ) + 1) ≤ G) (hMG : wordLen (M : ℤ) ≤ G)
    (hws : ∀ k < a, ∀ t (ht : t < (wss k).length), wordLen ((wss k)[t]) ≤ 3) :
    Spec ω (loopB 13 4 (strA Q))
      (fun c => c.mem 1 = n ∧ c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = jb ∧ c.mem 12 = M ∧
        c.mem 22 = sb ∧ c.mem 24 = K ∧ c.mem 25 = 0 ∧ c.mem 13 = a ∧
        (∀ k < a, ∀ t (ht : t < (wss k).length),
          c.mem (frameAddr K 0 (sb + k * n + t)) = (wss k)[t]) ∧
        (∀ j', jb ≤ j' → j' < jb + a → ∀ i, c.mem (frameAddr K j' i) = 0) ∧
        ∀ v, c.mem (tabAddr K v) = 0)
      (fun c c' => (∀ v, c'.mem (tabAddr K v) = tabSum outs a v % M) ∧
        c'.mem 11 = jb + a ∧ c'.mem 22 = sb + a * n ∧ c'.mem 13 = 0 ∧
        (∀ x, OuterKept K jb a x → c'.mem x = c.mem x) ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + a * ((3000 * G * G * (n + 1 + Lo + Wo) + 5000 * G * Tn) +
          loopCost 13 4 a) + (adrLen 13 + 3)) := by
  have hF : ∀ j' i, 32 ≤ frameAddr K j' i := fun j' i => le_trans hK (le_frameAddr _ _ _)
  have ne0 : ∀ j', 1 ≤ j' → j' < K → ∀ i i', frameAddr K 0 i ≠ frameAddr K j' i' := by
    intro j' h1 h2 i i' e; have := (frameAddr_eq (by omega) h2 e).1; omega
  have netab0 : ∀ v i, frameAddr K 0 i ≠ tabAddr K v := by
    intro v i e; unfold tabAddr at e; split_ifs at e
    · exact ne0 1 le_rfl (by omega) _ _ e
    · exact ne0 2 (by omega) (by omega) _ _ e
  have netab : ∀ v j' i, 3 ≤ j' → j' < K → frameAddr K j' i ≠ tabAddr K v := fun v j' i h1 h2 e =>
    tabAddr_ne_frame h1 h2 v e.symm
  let I : Config → ℕ → Config → Prop := fun c₀ k c =>
    (∀ k' < a, ∀ t (ht : t < (wss k').length),
      c₀.mem (frameAddr K 0 (sb + k' * n + t)) = (wss k')[t]) ∧
    (∀ j', jb ≤ j' → j' < jb + a → ∀ i, c₀.mem (frameAddr K j' i) = 0) ∧
    c.mem 1 = n ∧ c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = jb + k ∧ c.mem 12 = M ∧
    c.mem 22 = sb + k * n ∧ c.mem 24 = K ∧ c.mem 25 = 0 ∧
    (∀ v, c.mem (tabAddr K v) = tabSum outs k v % M) ∧
    (∀ x, OuterKept K jb k x → c.mem x = c₀.mem x) ∧ c.coins = c₀.coins
  have hL := spec_loopB (ω := ω) (rn := 13) (r1 := 4) (B := strA Q) (by norm_num) a I
    (3000 * G * G * (n + 1 + Lo + Wo) + 5000 * G * Tn)
    (by
      intro c₀ k c c' ⟨s1, s2, r1, r4, r10, r11, r12, r22, r24, r25, ht, hk, hco⟩ hm hco'
      refine ⟨s1, s2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v => ?_, fun x hx => ?_, by rw [hco', hco]⟩
      · rw [hm 1 (by norm_num), r1]
      · rw [hm 4 (by norm_num), r4]
      · rw [hm 10 (by norm_num), r10]
      · rw [hm 11 (by norm_num), r11]
      · rw [hm 12 (by norm_num), r12]
      · rw [hm 22 (by norm_num), r22]
      · rw [hm 24 (by norm_num), r24]
      · rw [hm 25 (by norm_num), r25]
      · rw [hm _ (by have := le_tabAddr K v; omega), ht v]
      · rw [hm x hx.2.2.2.1, hk x hx])
    (by
      intro c₀ k hka
      have hW : frameAddr K 0 (sb + k * n + n) + frameAddr K (jb + k) (n + 2 + Lo) ≤
          frameAddr K 0 (sb + a * n) + frameAddr K (jb + a) (n + 2 + Lo) := by
        have h1 : sb + k * n + n ≤ sb + a * n := by
          have : (k + 1) * n ≤ a * n := Nat.mul_le_mul_right _ hka
          rw [add_mul] at this; omega
        have := frameAddr_mono (K := K) (j := 0) h1
        unfold frameAddr at *; omega
      refine (spec_strA ω Q hQ n K (jb + k) (sb + k * n) G M Lo Wo (wss k) (outs k) Tn hK
        (by omega) (by omega) (hlen k hka) (ho k hka) (hc k hka) (hLo k hka) (hWo k hka) hM
        ((wl_nat_le hW).trans hG) hnG hMG
        (fun t ht => hws k hka t (by rw [hlen k hka]; exact ht)) (tabSum outs k)).conseq ?_ ?_
      · intro c _ ⟨⟨s1, s2, r1, r4, r10, r11, r12, r22, r24, r25, ht, hk, hco⟩, _, _⟩
        refine ⟨r1, r4, r10, r11, r12, r22, r24, r25, fun t ht' => ?_, fun i => ?_, ht⟩
        · have hx : OuterKept K jb k (frameAddr K 0 (sb + k * n + t)) := by
            have := hF 0 (sb + k * n + t)
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, fun v => netab0 v _, fun j' h1 h2 i =>
                ne0 j' (by omega) (by omega) _ _⟩
          rw [hk _ hx]; exact s1 k hka t (by rw [hlen k hka]; exact ht')
        · have hx : OuterKept K jb k (frameAddr K (jb + k) i) := by
            have := hF (jb + k) i
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, fun v => netab v _ _ (by omega) (by omega),
              fun j' h1 h2 i' e => ?_⟩
            have := (frameAddr_eq (by omega) (by omega) e).1; omega
          rw [hk _ hx]; exact s2 _ (by omega) (by omega) i
      · intro c c' _ _ ⟨⟨s1, s2, r1, r4, r10, r11, r12, r22, r24, r25, ht, hk, hco⟩, h13, _⟩
          ⟨ht', h11', h22', hkeep, hco', hcost⟩
        have kr : ∀ x, (x = 1 ∨ x = 4 ∨ x = 10 ∨ x = 12 ∨ x = 13 ∨ x = 24 ∨ x = 25) →
            StrKeptA K (jb + k) x := by
          intro x hx
          exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega,
            fun i => by have := hF (jb + k) i; omega⟩, by omega, by omega, by omega, by omega,
            fun v => by have := le_tabAddr K v; omega⟩
        refine ⟨⟨s1, s2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v => ?_, fun x hx => ?_,
          by rw [hco', hco]⟩, ?_, ?_, by rw [hco'], ?_⟩
        · rw [hkeep 1 (kr 1 (by omega)), r1]
        · rw [hkeep 4 (kr 4 (by omega)), r4]
        · rw [hkeep 10 (kr 10 (by omega)), r10]
        · rw [h11']; push_cast; ring
        · rw [hkeep 12 (kr 12 (by omega)), r12]
        · rw [h22']; push_cast; ring
        · rw [hkeep 24 (kr 24 (by omega)), r24]
        · rw [hkeep 25 (kr 25 (by omega)), r25]
        · rw [ht' v]; simp only [tabSum, Finset.sum_range_succ]
        · obtain ⟨x0, x5, x11, x13, x14, x16, x17, x18, x19, x20, x21, x22, x23, x26, x27, x28,
            x29, x30, x31, xt, xf⟩ := hx
          rw [hkeep x ⟨⟨x0, x5, x14, x16, x17, x18, x19, x20, x23, x26, x27, x30, x31,
            xf (jb + k) (by omega) (by omega)⟩, x11, x22, x28, x29, xt⟩]
          exact hk x ⟨x0, x5, x11, x13, x14, x16, x17, x18, x19, x20, x21, x22, x23, x26, x27, x28,
            x29, x30, x31, xt, fun j' h1 h2 => xf j' h1 (by omega)⟩
        · rw [hkeep 13 (kr 13 (by omega))]
        · rw [hkeep 4 (kr 4 (by omega)), r4]
        · have : c'.cost ≤ c.cost + 3000 * G * G * (n + 1 + Lo + Wo) + 5000 * G * Tn := by
            exact_mod_cast hcost
          omega)
  refine hL.conseq ?_ ?_
  · intro c _ ⟨r1, r4, r10, r11, r12, r22, r24, r25, r13, hsrc, hz, ht⟩
    refine ⟨⟨hsrc, hz, r1, r4, r10, by rw [r11]; simp, r12, by rw [r22]; simp, r24, r25,
      fun v => by rw [ht v]; simp [tabSum], fun x _ => rfl, rfl⟩, r13, r4⟩
  · intro c c' _ _ _ ⟨⟨_, _, _, _, _, r11, _, r22, _, _, ht, hk, hco⟩, h13, _, _, hcost⟩
    exact ⟨ht, r11, r22, h13, hk, hco, hcost⟩

theorem spec_outerB (ω : ℕ → Bool) (Q : Program) (hQ : Deterministic Q)
    (a n K M G Lo Wo jb sb Tn : ℕ) (wss outs : ℕ → List ℤ) (hK : 32 ≤ K) (hjb : 3 ≤ jb)
    (hjK : jb + a < K) (hM : 0 < M)
    (hlen : ∀ k < a, (wss k).length = n)
    (ho : ∀ k < a, Outputs Q blankTape ((n : ℤ) :: wss k) (outs k))
    (hc : ∀ k < a, CostWithin Q blankTape ((n : ℤ) :: wss k) Tn)
    (hLo : ∀ k < a, (outs k).length ≤ Lo) (hWo : ∀ k < a, wordsLen (outs k) ≤ Wo)
    (hG : wordLen (((frameAddr K 0 (sb + a * n) + frameAddr K (jb + a) (n + 2 + Lo) : ℕ)) : ℤ) ≤ G)
    (hnG : wordLen ((n : ℤ) + 1) ≤ G) (hMG : wordLen (M : ℤ) ≤ G)
    (hws : ∀ k < a, ∀ t (ht : t < (wss k).length), wordLen ((wss k)[t]) ≤ 3) (Tb : ℤ → ℤ)
    (hTb : ∀ v, 0 ≤ Tb v ∧ Tb v < M) :
    Spec ω (loopB 13 4 (strB Q))
      (fun c => c.mem 1 = n ∧ c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = jb ∧ c.mem 12 = M ∧
        c.mem 22 = sb ∧ c.mem 24 = K ∧ c.mem 25 = 0 ∧ c.mem 13 = a ∧
        (∀ k < a, ∀ t (ht : t < (wss k).length),
          c.mem (frameAddr K 0 (sb + k * n + t)) = (wss k)[t]) ∧
        (∀ j', jb ≤ j' → j' < jb + a → ∀ i, c.mem (frameAddr K j' i) = 0) ∧
        (∀ v, c.mem (tabAddr K v) = Tb v) ∧ c.mem 21 = 0)
      (fun c c' => c'.mem 21 = dotSum Tb outs a % M ∧ c'.mem 13 = 0 ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + a * ((3000 * G * G * (n + 1 + Lo + Wo) + 5000 * G * Tn) +
          loopCost 13 4 a) + (adrLen 13 + 3)) := by
  have hF : ∀ j' i, 32 ≤ frameAddr K j' i := fun j' i => le_trans hK (le_frameAddr _ _ _)
  have ne0 : ∀ j', 1 ≤ j' → j' < K → ∀ i i', frameAddr K 0 i ≠ frameAddr K j' i' := by
    intro j' h1 h2 i i' e; have := (frameAddr_eq (by omega) h2 e).1; omega
  have netab0 : ∀ v i, frameAddr K 0 i ≠ tabAddr K v := by
    intro v i e; unfold tabAddr at e; split_ifs at e
    · exact ne0 1 le_rfl (by omega) _ _ e
    · exact ne0 2 (by omega) (by omega) _ _ e
  have netab : ∀ v j' i, 3 ≤ j' → j' < K → frameAddr K j' i ≠ tabAddr K v := fun v j' i h1 h2 e =>
    tabAddr_ne_frame h1 h2 v e.symm
  let I : Config → ℕ → Config → Prop := fun c₀ k c =>
    (∀ k' < a, ∀ t (ht : t < (wss k').length),
      c₀.mem (frameAddr K 0 (sb + k' * n + t)) = (wss k')[t]) ∧
    (∀ j', jb ≤ j' → j' < jb + a → ∀ i, c₀.mem (frameAddr K j' i) = 0) ∧
    c.mem 1 = n ∧ c.mem 4 = 1 ∧ c.mem 10 = K ∧ c.mem 11 = jb + k ∧ c.mem 12 = M ∧
    c.mem 22 = sb + k * n ∧ c.mem 24 = K ∧ c.mem 25 = 0 ∧
    (∀ v, c.mem (tabAddr K v) = Tb v) ∧ c.mem 21 = dotSum Tb outs k % M ∧
    (∀ x, OuterKept K jb k x → c.mem x = c₀.mem x) ∧ c.coins = c₀.coins
  have hL := spec_loopB (ω := ω) (rn := 13) (r1 := 4) (B := strB Q) (by norm_num) a I
    (3000 * G * G * (n + 1 + Lo + Wo) + 5000 * G * Tn)
    (by
      intro c₀ k c c' ⟨s1, s2, r1, r4, r10, r11, r12, r22, r24, r25, ht, h21, hk, hco⟩ hm hco'
      refine ⟨s1, s2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v => ?_, ?_, fun x hx => ?_,
        by rw [hco', hco]⟩
      · rw [hm 1 (by norm_num), r1]
      · rw [hm 4 (by norm_num), r4]
      · rw [hm 10 (by norm_num), r10]
      · rw [hm 11 (by norm_num), r11]
      · rw [hm 12 (by norm_num), r12]
      · rw [hm 22 (by norm_num), r22]
      · rw [hm 24 (by norm_num), r24]
      · rw [hm 25 (by norm_num), r25]
      · rw [hm _ (by have := le_tabAddr K v; omega), ht v]
      · rw [hm 21 (by norm_num), h21]
      · rw [hm x hx.2.2.2.1, hk x hx])
    (by
      intro c₀ k hka
      have hW : frameAddr K 0 (sb + k * n + n) + frameAddr K (jb + k) (n + 2 + Lo) ≤
          frameAddr K 0 (sb + a * n) + frameAddr K (jb + a) (n + 2 + Lo) := by
        have h1 : sb + k * n + n ≤ sb + a * n := by
          have : (k + 1) * n ≤ a * n := Nat.mul_le_mul_right _ hka
          rw [add_mul] at this; omega
        have := frameAddr_mono (K := K) (j := 0) h1
        unfold frameAddr at *; omega
      refine (spec_strB ω Q hQ n K (jb + k) (sb + k * n) G M Lo Wo (wss k) (outs k) Tn hK
        (by omega) (by omega) (hlen k hka) (ho k hka) (hc k hka) (hLo k hka) (hWo k hka) hM
        ((wl_nat_le hW).trans hG) hnG hMG
        (fun t ht => hws k hka t (by rw [hlen k hka]; exact ht)) Tb hTb (dotSum Tb outs k)).conseq ?_ ?_
      · intro c _ ⟨⟨s1, s2, r1, r4, r10, r11, r12, r22, r24, r25, ht, h21, hk, hco⟩, _, _⟩
        refine ⟨r1, r4, r10, r11, r12, r22, r24, r25, fun t ht' => ?_, fun i => ?_, ht, h21⟩
        · have hx : OuterKept K jb k (frameAddr K 0 (sb + k * n + t)) := by
            have := hF 0 (sb + k * n + t)
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, fun v => netab0 v _, fun j' h1 h2 i =>
                ne0 j' (by omega) (by omega) _ _⟩
          rw [hk _ hx]; exact s1 k hka t (by rw [hlen k hka]; exact ht')
        · have hx : OuterKept K jb k (frameAddr K (jb + k) i) := by
            have := hF (jb + k) i
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, fun v => netab v _ _ (by omega) (by omega),
              fun j' h1 h2 i' e => ?_⟩
            have := (frameAddr_eq (by omega) (by omega) e).1; omega
          rw [hk _ hx]; exact s2 _ (by omega) (by omega) i
      · intro c c' _ _ ⟨⟨s1, s2, r1, r4, r10, r11, r12, r22, r24, r25, ht, h21, hk, hco⟩, h13, _⟩
          ⟨h21', h11', h22', hkeep, hco', hcost⟩
        have kr : ∀ x, (x = 1 ∨ x = 4 ∨ x = 10 ∨ x = 12 ∨ x = 13 ∨ x = 24 ∨ x = 25) →
            StrKeptB K (jb + k) x := by
          intro x hx
          exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega,
            fun i => by have := hF (jb + k) i; omega⟩, by omega, by omega, by omega, by omega,
            by omega⟩
        refine ⟨⟨s1, s2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun v => ?_, ?_, fun x hx => ?_,
          by rw [hco', hco]⟩, ?_, ?_, by rw [hco'], ?_⟩
        · rw [hkeep 1 (kr 1 (by omega)), r1]
        · rw [hkeep 4 (kr 4 (by omega)), r4]
        · rw [hkeep 10 (kr 10 (by omega)), r10]
        · rw [h11']; push_cast; ring
        · rw [hkeep 12 (kr 12 (by omega)), r12]
        · rw [h22']; push_cast; ring
        · rw [hkeep 24 (kr 24 (by omega)), r24]
        · rw [hkeep 25 (kr 25 (by omega)), r25]
        · have := le_tabAddr K v
          have hx : StrKeptB K (jb + k) (tabAddr K v) :=
            ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by omega, by omega,
              fun i => tabAddr_ne_frame (by omega) (by omega) v⟩, by omega, by omega, by omega,
              by omega, by omega⟩
          rw [hkeep _ hx, ht v]
        · rw [h21']; simp only [dotSum, Finset.sum_range_succ]
        · obtain ⟨x0, x5, x11, x13, x14, x16, x17, x18, x19, x20, x21, x22, x23, x26, x27, x28,
            x29, x30, x31, xt, xf⟩ := hx
          rw [hkeep x ⟨⟨x0, x5, x14, x16, x17, x18, x19, x20, x23, x26, x27, x30, x31,
            xf (jb + k) (by omega) (by omega)⟩, x11, x21, x22, x28, x29⟩]
          exact hk x ⟨x0, x5, x11, x13, x14, x16, x17, x18, x19, x20, x21, x22, x23, x26, x27, x28,
            x29, x30, x31, xt, fun j' h1 h2 => xf j' h1 (by omega)⟩
        · rw [hkeep 13 (kr 13 (by omega))]
        · rw [hkeep 4 (kr 4 (by omega)), r4]
        · have : c'.cost ≤ c.cost + 3000 * G * G * (n + 1 + Lo + Wo) + 5000 * G * Tn := by
            exact_mod_cast hcost
          omega)
  refine hL.conseq ?_ ?_
  · intro c _ ⟨r1, r4, r10, r11, r12, r22, r24, r25, r13, hsrc, hz, ht, h21⟩
    refine ⟨⟨hsrc, hz, r1, r4, r10, by rw [r11]; simp, r12, by rw [r22]; simp, r24, r25,
      ht, by rw [h21]; simp [dotSum], fun x _ => rfl, rfl⟩, r13, r4⟩
  · intro c c' _ _ _ ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h21, _, hco⟩, h13, _, _, hcost⟩
    exact ⟨h21, h13, hco, hcost⟩

end C33
end SubsetSumPartialMatch.SubsetSum

-- ===== part F =====
/-! C33 part F: normalization of the input. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace C33

theorem execs_append (l₁ l₂ : List Instr) (ω : ℕ → Bool) (c : Config) :
    execs (l₁ ++ l₂) ω c = execs l₂ ω (execs l₁ ω c) := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons i is ih => simp [ih]

def saveStep (k : ℕ) : List Instr := [.add 0 0 4, .store 0 k]

def saveIs (m : ℕ) : List Instr := (List.range' 5 m).flatMap saveStep

theorem saveIs_succ (m : ℕ) : saveIs (m + 1) = saveIs m ++ saveStep (5 + m) := by
  simp [saveIs, List.range'_concat]

theorem save_exec (ω : ℕ → Bool) (m : ℕ) (hm : m ≤ 27) (c : Config) (A0 Wv : ℕ)
    (h0 : c.mem 0 = A0) (h4 : c.mem 4 = 1) (hA : 32 ≤ A0)
    (hWv : ∀ i < 27, wordLen (c.mem (5 + i)) ≤ Wv) :
    (execs (saveIs m) ω c).mem 0 = A0 + m ∧
    (∀ i < m, (execs (saveIs m) ω c).mem (A0 + 1 + i) = c.mem (5 + i)) ∧
    (∀ x, x ≠ 0 → (x ≤ A0 ∨ A0 + m < x) → (execs (saveIs m) ω c).mem x = c.mem x) ∧
    (execs (saveIs m) ω c).coins = c.coins ∧
    (execs (saveIs m) ω c).cost ≤ c.cost + m * (40 + 2 * wordLen ((A0 + 27 : ℕ) : ℤ) + Wv) := by
  induction m with
  | zero => simp [saveIs, h0]
  | succ m ih =>
    obtain ⟨E0, E1, E2, E3, E4⟩ := ih (by omega)
    rw [saveIs_succ, execs_append]
    set c' := execs (saveIs m) ω c
    have r4 : c'.mem 4 = 1 := by rw [E2 4 (by norm_num) (by omega), h4]
    have rk : c'.mem (5 + m) = c.mem (5 + m) := E2 _ (by omega) (by omega)
    have e1 : ((A0 : ℤ) + m + 1).natAbs = A0 + 1 + m := by omega
    have n0 : A0 + 1 + m ≠ 0 := by omega
    refine ⟨?_, fun i hi => ?_, fun x hx0 hx => ?_, ?_, ?_⟩
    · simp [saveStep, execs, exec, Config.write, E0, r4, Function.update_apply, n0]; omega
    · simp only [saveStep, execs, exec, Config.write, E0, r4]
      by_cases him : i = m
      · subst him; simp [Function.update_apply, e1, rk, n0]
      · have : A0 + 1 + i ≠ A0 + 1 + m := by omega
        simp [Function.update_apply, e1, this, show A0 + 1 + i ≠ 0 by omega]
        rw [if_neg him]; exact E1 i (by omega)
    · simp only [saveStep, execs, exec, Config.write, E0, r4]
      have : x ≠ A0 + 1 + m := by omega
      simp [Function.update_apply, e1, this, hx0]
      exact E2 x hx0 (by omega)
    · simp [saveStep, execs, exec, Config.write, E3]
    · simp only [saveStep, execs, exec, Config.write, E0, r4]
      simp [Function.update_apply, e1, n0, rk]
      have w1 : wordLen ((A0 : ℤ) + m) ≤ wordLen ((A0 + 27 : ℕ) : ℤ) := wordLen_mono (by omega)
      have w2 : wordLen ((A0 : ℤ) + m + 1) ≤ wordLen ((A0 + 27 : ℕ) : ℤ) := wordLen_mono (by omega)
      have w3 := hWv m (by omega)
      have a0 := adrLen_le_6 (d := 0) (by norm_num); have a4 := adrLen_le_6 (d := 4) (by norm_num)
      have a5 := adrLen_le_6 (d := 5 + m) (by omega)
      have : (m + 1) * (40 + 2 * wordLen ((A0 + 27 : ℕ) : ℤ) + Wv) =
        m * (40 + 2 * wordLen ((A0 + 27 : ℕ) : ℤ) + Wv) + (40 + 2 * wordLen ((A0 + 27 : ℕ) : ℤ) + Wv) := by ring
      push_cast at w1 w2 this E4 ⊢
      omega

def normPre : List Instr :=
  [.add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0, .store 0 4, .const 4 1]

def normPost : List Instr := [.const 31 5, .add 10 0 31, .mul 12 2 3, .add 12 12 4, .const 31 28,
  .sub 22 0 31, .const 23 4, .const 24 1, .const 25 0, .const 26 0, .const 14 28, .const 16 0]

theorem normPre_exec (ω : ℕ → Bool) (c : Config) (L0 : ℕ) (h0 : c.mem 0 = L0) (hL : 1 ≤ L0) :
    (execs normPre ω c).mem = Function.update (Function.update (Function.update c.mem 0
      ((32 * L0 : ℕ) : ℤ)) (32 * L0) (c.mem 4)) 4 1 ∧
    (execs normPre ω c).coins = c.coins ∧
    (execs normPre ω c).cost ≤ c.cost + 200 * wordLen ((32 * L0 + 32 : ℕ) : ℤ) +
      wordLen (c.mem 4) := by
  have e : ((L0 : ℤ) + L0 + (L0 + L0) + (L0 + L0 + (L0 + L0)) + (L0 + L0 + (L0 + L0) +
      (L0 + L0 + (L0 + L0))) + (L0 + L0 + (L0 + L0) + (L0 + L0 + (L0 + L0)) + (L0 + L0 + (L0 + L0) +
      (L0 + L0 + (L0 + L0))))) = ((32 * L0 : ℕ) : ℤ) := by push_cast; ring
  have n4 : 32 * L0 ≠ 4 := by omega
  have n0 : 32 * L0 ≠ 0 := by omega
  have na : (32 * (L0 : ℤ)).natAbs = 32 * L0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [normPre, execs, exec, Config.write, h0]
    simp [Function.update_apply, e, n4, n0, na]
  · simp [normPre, execs, exec, Config.write]
  · simp only [normPre, execs, exec, Config.write, h0]
    simp [Function.update_apply, e, n4, n0, na]
    have b : ∀ x : ℕ, x ≤ 32 * L0 + 32 → wordLen (x : ℤ) ≤ wordLen ((32 * L0 + 32 : ℕ) : ℤ) :=
      fun x hx => wl_nat_le hx
    have w1 := b L0 (by omega); have w2 := b (2 * L0) (by omega); have w3 := b (4 * L0) (by omega)
    have w4 := b (8 * L0) (by omega); have w5 := b (16 * L0) (by omega)
    have w6 := b (32 * L0) (by omega)
    push_cast at w1 w2 w3 w4 w5 w6
    have a0 := adrLen_le_6 (d := 0) (by norm_num); have a4 := adrLen_le_6 (d := 4) (by norm_num)
    have : ((2 : ℤ) * L0) = L0 + L0 := by ring
    have : ((4 : ℤ) * L0) = L0 + L0 + (L0 + L0) := by ring
    have : ((8 : ℤ) * L0) = L0 + L0 + (L0 + L0) + (L0 + L0 + (L0 + L0)) := by ring
    have : ((16 : ℤ) * L0) = L0 + L0 + (L0 + L0) + (L0 + L0 + (L0 + L0)) + (L0 + L0 + (L0 + L0) +
      (L0 + L0 + (L0 + L0))) := by ring
    simp_all only
    have := one_le_wordLen ((32 * (L0 : ℤ) + 32))
    omega

theorem normPost_exec (ω : ℕ → Bool) (c : Config) (A a b : ℕ) (h0 : c.mem 0 = A) (h2 : c.mem 2 = a)
    (h3 : c.mem 3 = b) (h4 : c.mem 4 = 1) (hA : 28 ≤ A) :
    (execs normPost ω c).mem = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update c.mem 31 5) 10 ((A : ℤ) + 5)) 12 ((a : ℤ) * b + 1)) 31 28)
      22 ((A : ℤ) - 28)) 23 4) 24 1) 25 0) 26 0) 14 28) 16 0 ∧
    (execs normPost ω c).coins = c.coins ∧
    (execs normPost ω c).cost ≤ c.cost + 300 * wordLen ((A + 5 : ℕ) : ℤ) +
      wordLen (a : ℤ) * wordLen (b : ℤ) + 2 * (wordLen (a : ℤ) + wordLen (b : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [normPost, execs, exec, Config.write, h0, h2, h3, h4]
    simp [Function.update_apply, h0, h2, h3, h4]
  · simp [normPost, execs, exec, Config.write]
  · simp only [normPost, execs, exec, Config.write, h0, h2, h3, h4]
    simp [Function.update_apply, h0, h2, h3, h4]
    have w1 : wordLen ((A : ℤ)) ≤ wordLen ((A + 5 : ℕ) : ℤ) := wl_nat_le (by omega)
    have w2 : wordLen ((A : ℤ) + 5) ≤ wordLen ((A + 5 : ℕ) : ℤ) := by push_cast; exact le_rfl
    have w3 : wordLen ((A : ℤ) - 28) ≤ wordLen ((A + 5 : ℕ) : ℤ) := wordLen_mono (by omega)
    have w4 := wordLen_mul_le_add (a : ℤ) (b : ℤ)
    have w5 : wordLen (5 : ℤ) = 4 := by decide
    have w6 : wordLen (28 : ℤ) = 6 := by decide
    have ad := fun d (h : d < 32) => adrLen_le_6 h
    have a0 := ad 0 (by norm_num); have a2 := ad 2 (by norm_num); have a3 := ad 3 (by norm_num)
    have a4 := ad 4 (by norm_num); have a10 := ad 10 (by norm_num); have a12 := ad 12 (by norm_num)
    have a14 := ad 14 (by norm_num); have a16 := ad 16 (by norm_num); have a22 := ad 22 (by norm_num)
    have a23 := ad 23 (by norm_num); have a24 := ad 24 (by norm_num); have a25 := ad 25 (by norm_num)
    have a26 := ad 26 (by norm_num); have a31 := ad 31 (by norm_num)
    have w7 : wordLen (4 : ℤ) = 4 := by decide
    have := one_le_wordLen ((A + 5 : ℕ) : ℤ)
    push_cast at w1 w2 w3 this ⊢
    omega

def normIs : List Instr := normPre ++ saveIs 27 ++ normPost

theorem normIs_nonJump : ∀ i ∈ normIs, i.NonJump := by
  intro i hi
  simp only [normIs, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · simp only [normPre, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with h | h | h | h | h | h | h <;> subst h <;> trivial
  · simp only [saveIs, List.mem_flatMap, saveStep, List.mem_cons, List.mem_nil_iff, or_false] at hi
    obtain ⟨k, -, h | h⟩ := hi <;> subst h <;> trivial
  · simp only [normPost, List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> trivial

theorem normIs_exec (ω : ℕ → Bool) (c : Config) (L0 a b : ℕ) (h0 : c.mem 0 = L0) (hL : 2 ≤ L0)
    (h2 : c.mem 2 = a) (h3 : c.mem 3 = b) (hw : ∀ i < 28, wordLen (c.mem (4 + i)) ≤ 3) :
    let c' := execs normIs ω c
    c'.mem 0 = ((32 * L0 + 27 : ℕ) : ℤ) ∧ c'.mem 4 = 1 ∧ c'.mem 10 = ((32 * L0 + 32 : ℕ) : ℤ) ∧
    c'.mem 12 = (a : ℤ) * b + 1 ∧ c'.mem 22 = ((32 * L0 - 1 : ℕ) : ℤ) ∧ c'.mem 23 = 4 ∧
    c'.mem 24 = 1 ∧ c'.mem 25 = 0 ∧ c'.mem 26 = 0 ∧ c'.mem 14 = 28 ∧ c'.mem 16 = 0 ∧
    c'.mem 1 = c.mem 1 ∧ c'.mem 2 = a ∧ c'.mem 3 = b ∧
    (∀ i < 28, c'.mem (32 * L0 + i) = c.mem (4 + i)) ∧
    (∀ x, 32 ≤ x → (x < 32 * L0 ∨ 32 * L0 + 28 ≤ x) → c'.mem x = c.mem x) ∧
    c'.coins = c.coins ∧
    c'.cost ≤ c.cost + 3000 * wordLen ((32 * L0 + 32 : ℕ) : ℤ) + wordLen (a : ℤ) * wordLen (b : ℤ) +
      2 * (wordLen (a : ℤ) + wordLen (b : ℤ)) := by
  intro c'
  obtain ⟨P1, P2, P3⟩ := normPre_exec ω c L0 h0 (by omega)
  set c1 := execs normPre ω c
  have r0 : c1.mem 0 = ((32 * L0 : ℕ) : ℤ) := by
    rw [P1]; simp [Function.update_apply, show (0:ℕ) ≠ 32 * L0 by omega]
  have r4 : c1.mem 4 = 1 := by rw [P1]; simp
  have rr : ∀ x, x ≠ 0 → x ≠ 4 → x ≠ 32 * L0 → c1.mem x = c.mem x := by
    intro x h0' h4' h32; rw [P1]; simp [Function.update_apply, h0', h4', h32]
  obtain ⟨S0, S1, S2, S3, S4⟩ := save_exec ω 27 le_rfl c1 (32 * L0) 3 r0 r4 (by omega)
    (fun i hi => by
      rw [rr _ (by omega) (by omega) (by omega)]
      have := hw (i + 1) (by omega); rwa [show 4 + (i + 1) = 5 + i by omega] at this)
  set c2 := execs (saveIs 27) ω c1
  have q2 : c2.mem 2 = a := by rw [S2 2 (by omega) (by omega), rr 2 (by omega) (by omega) (by omega), h2]
  have q3 : c2.mem 3 = b := by rw [S2 3 (by omega) (by omega), rr 3 (by omega) (by omega) (by omega), h3]
  have q4 : c2.mem 4 = 1 := by rw [S2 4 (by omega) (by omega), r4]
  obtain ⟨Q1, Q2, Q3⟩ := normPost_exec ω c2 (32 * L0 + 27) a b (by rw [S0]; push_cast; ring) q2 q3 q4
    (by omega)
  have hc' : c' = execs normPost ω c2 := by
    show execs normIs ω c = _
    simp only [normIs, execs_append]; rfl
  rw [hc']
  have keepQ : ∀ x, x ≠ 31 → x ≠ 10 → x ≠ 12 → x ≠ 22 → x ≠ 23 → x ≠ 24 → x ≠ 25 → x ≠ 26 →
      x ≠ 14 → x ≠ 16 → (execs normPost ω c2).mem x = c2.mem x := by
    intro x h31 h10 h12 h22 h23 h24 h25 h26 h14 h16
    rw [Q1]; simp [Function.update_apply, h31, h10, h12, h22, h23, h24, h25, h26, h14, h16]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_,
    fun x hx1 hx2 => ?_, ?_, ?_⟩
  · rw [keepQ 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), S0]; push_cast; ring
  · rw [keepQ 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), q4]
  · rw [Q1]; simp; push_cast; ring
  · rw [Q1]; simp
  · rw [Q1]; simp; push_cast; omega
  · rw [Q1]; simp
  · rw [Q1]; simp
  · rw [Q1]; simp
  · rw [Q1]; simp
  · rw [Q1]; simp
  · rw [Q1]; simp
  · rw [keepQ 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), S2 1 (by omega) (by omega),
      rr 1 (by omega) (by omega) (by omega)]
  · rw [keepQ 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), q2]
  · rw [keepQ 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), q3]
  · rw [keepQ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      rw [S2 _ (by omega) (by omega), P1]; simp [show 32 * L0 ≠ 4 by omega]
    · have := S1 (i - 1) (by omega)
      rw [show 32 * L0 + 1 + (i - 1) = 32 * L0 + i by omega] at this
      rw [this, rr _ (by omega) (by omega) (by omega), show 5 + (i - 1) = 4 + i by omega]
  · rw [keepQ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), S2 _ (by omega) (by omega), rr _ (by omega) (by omega)
      (by omega)]
  · rw [Q2, S3, P2]
  · have hw4 := hw 0 (by norm_num)
    simp only [add_zero] at hw4
    have hD : wordLen ((32 * L0 + 27 + 5 : ℕ) : ℤ) = wordLen ((32 * L0 + 32 : ℕ) : ℤ) := by
      rw [show 32 * L0 + 27 + 5 = 32 * L0 + 32 by omega]
    have hD2 : wordLen ((32 * L0 + 27 : ℕ) : ℤ) ≤ wordLen ((32 * L0 + 32 : ℕ) : ℤ) :=
      wl_nat_le (by omega)
    rw [hD] at Q3
    have := one_le_wordLen ((32 * L0 + 32 : ℕ) : ℤ)
    omega

def s2Is : List Instr :=
  [.const 31 27, .sub 14 0 31, .const 31 32, .div 14 14 31, .const 22 31, .const 23 32, .const 16 0]

theorem s2Is_exec (ω : ℕ → Bool) (c : Config) (L0 : ℕ) (h0 : c.mem 0 = ((32 * L0 + 27 : ℕ) : ℤ)) :
    (execs s2Is ω c).mem = Function.update (Function.update (Function.update (Function.update
      (Function.update c.mem 31 32) 14 (L0 : ℤ)) 22 31) 23 32) 16 0 ∧
    (execs s2Is ω c).coins = c.coins ∧
    (execs s2Is ω c).cost ≤ c.cost + 200 * wordLen ((32 * L0 + 32 : ℕ) : ℤ) := by
  have e1 : ((32 * L0 + 27 : ℕ) : ℤ) - 27 = 32 * L0 := by push_cast; ring
  have e2 : (32 * (L0 : ℤ)) / 32 = L0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [s2Is, execs, exec, Config.write, h0]
    simp [Function.update_apply, e1, e2]
    funext x; simp only [Function.update_apply]; split_ifs <;> simp_all
  · simp [s2Is, execs, exec, Config.write]
  · simp only [s2Is, execs, exec, Config.write, h0]
    simp [Function.update_apply, e1, e2, h0]
    have D := one_le_wordLen ((32 * L0 + 32 : ℕ) : ℤ)
    have w1 : wordLen ((32 * L0 + 27 : ℕ) : ℤ) ≤ wordLen ((32 * L0 + 32 : ℕ) : ℤ) := wl_nat_le (by omega)
    have w2 : wordLen (32 * (L0 : ℤ)) ≤ wordLen ((32 * L0 + 32 : ℕ) : ℤ) := wordLen_mono (by omega)
    have w3 : wordLen (27 : ℤ) = 6 := by decide
    have w4 : wordLen (32 : ℤ) = 7 := by decide
    have w5 : wordLen (31 : ℤ) = 6 := by decide
    have ad := fun d (h : d < 32) => adrLen_le_6 h
    have a0 := ad 0 (by norm_num); have a14 := ad 14 (by norm_num); have a16 := ad 16 (by norm_num)
    have a22 := ad 22 (by norm_num); have a23 := ad 23 (by norm_num); have a31 := ad 31 (by norm_num)
    have p : wordLen (32 * (L0 : ℤ)) * 7 ≤ 7 * wordLen ((32 * L0 + 32 : ℕ) : ℤ) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ w2
    push_cast at w1 D p ⊢
    simp only [w3, w4, w5]
    omega

def s3Is : List Instr :=
  [.const 24 0, .add 24 24 10, .const 25 0, .const 11 3, .const 22 4, .const 13 0, .add 13 13 2]

theorem s3Is_exec (ω : ℕ → Bool) (c : Config) (K a : ℕ) (h10 : c.mem 10 = K) (h2 : c.mem 2 = a) :
    (execs s3Is ω c).mem = Function.update (Function.update (Function.update (Function.update
      (Function.update c.mem 24 (K : ℤ)) 25 0) 11 3) 22 4) 13 (a : ℤ) ∧
    (execs s3Is ω c).coins = c.coins ∧
    (execs s3Is ω c).cost ≤ c.cost + 200 + wordLen (K : ℤ) + wordLen (a : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [s3Is, execs, exec, Config.write, h10, h2]
    simp [Function.update_apply, h10, h2]
  · simp [s3Is, execs, exec, Config.write]
  · simp only [s3Is, execs, exec, Config.write, h10, h2]
    simp [Function.update_apply, h10, h2]
    have ad := fun d (h : d < 32) => adrLen_le_6 h
    have a2 := ad 2 (by norm_num); have a10 := ad 10 (by norm_num); have a11 := ad 11 (by norm_num)
    have a13 := ad 13 (by norm_num); have a22 := ad 22 (by norm_num); have a24 := ad 24 (by norm_num)
    have a25 := ad 25 (by norm_num)
    have w3 : wordLen (3 : ℤ) = 3 := by decide
    have w4 : wordLen (4 : ℤ) = 4 := by decide
    omega

def s4Is : List Instr := [.const 21 0, .const 13 0, .add 13 13 3]

theorem s4Is_exec (ω : ℕ → Bool) (c : Config) (b : ℕ) (h3 : c.mem 3 = b) :
    (execs s4Is ω c).mem = Function.update (Function.update c.mem 21 0) 13 (b : ℤ) ∧
    (execs s4Is ω c).coins = c.coins ∧
    (execs s4Is ω c).cost ≤ c.cost + 100 + wordLen (b : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [s4Is, execs, exec, Config.write, h3]
    simp [Function.update_apply, h3]
  · simp [s4Is, execs, exec, Config.write]
  · simp only [s4Is, execs, exec, Config.write, h3]
    simp [Function.update_apply, h3]
    have ad := fun d (h : d < 32) => adrLen_le_6 h
    have a3 := ad 3 (by norm_num); have a13 := ad 13 (by norm_num); have a21 := ad 21 (by norm_num)
    omega

def prep : Block := (Block.straight normIs).seq (copyLoop.seq ((Block.straight s2Is).seq
  (copyLoop.seq (Block.straight s3Is))))

theorem prep_noRand : prep.NoRand :=
  (Block.noRand_straight (by simp [normIs, normPre, normPost, saveIs, saveStep])).seq
    (copyLoop_noRand.seq ((Block.noRand_straight (by simp [s2Is])).seq
      (copyLoop_noRand.seq (Block.noRand_straight (by simp [s3Is])))))

theorem wl_frameAddr_le (K j i : ℕ) (hK : 1 ≤ K) (hj : j ≤ K) (hi : i + 1 ≤ K) :
    wordLen ((frameAddr K j i : ℕ) : ℤ) ≤ 3 * wordLen (K : ℤ) := by
  have h1 : frameAddr K j i ≤ (K + 1) * K := by
    unfold frameAddr; nlinarith
  have h2 : wordLen (((K + 1) * K : ℕ) : ℤ) ≤ wordLen ((K + 1 : ℕ) : ℤ) + wordLen (K : ℤ) := by
    push_cast; exact wordLen_mul_le_add _ _
  have h3 : wordLen ((K + 1 : ℕ) : ℤ) ≤ wordLen (K : ℤ) + 2 := by
    push_cast; exact (wordLen_add_le _ _).trans (by simp)
  have h4 : 2 ≤ wordLen (K : ℤ) := by
    have := wl_nat_le hK; simp only [Nat.cast_one] at this
    have h : wordLen (1 : ℤ) = 2 := by decide
    omega
  have := wl_nat_le h1
  omega


/-- Copy step cost bound. -/
theorem copy_step_le (K D cnt : ℕ) (hD : D = wordLen (K : ℤ)) (hc : cnt ≤ K) :
    300 * wordLen ((K * K : ℕ) : ℤ) * wordLen ((K * K : ℕ) : ℤ) + 2 * 3 + loopCost 14 4 cnt ≤
      1200 * D * D + 47 + 3 * D := by
  have hKK : wordLen ((K * K : ℕ) : ℤ) ≤ 2 * D := by
    have := wordLen_mul_le_add (K : ℤ) (K : ℤ); push_cast; omega
  have h2 := Nat.mul_le_mul hKK hKK
  have hlc : loopCost 14 4 cnt ≤ 41 + 3 * D := by
    unfold loopCost
    have := adrLen_le_6 (d := 14) (by norm_num); have := adrLen_le_6 (d := 4) (by norm_num)
    have : wordLen (cnt : ℤ) ≤ D := hD ▸ wl_nat_le hc
    omega
  generalize wordLen ((K * K : ℕ) : ℤ) = w at *
  nlinarith

def PWAB (a b : ℕ) : ℕ := wordLen (a : ℤ) * wordLen (b : ℤ) + 2 * (wordLen (a : ℤ) + wordLen (b : ℤ))

def PX (D : ℕ) : ℕ := 1200 * D * D + 47 + 3 * D

/-- Facts common to all prep stages. -/
def PCommon (L0 n a b K : ℕ) (c0 c : Config) : Prop :=
  c.mem 1 = n ∧ c.mem 2 = a ∧ c.mem 3 = b ∧ c.mem 4 = 1 ∧
    c.mem 10 = (K : ℤ) ∧ c.mem 12 = (a : ℤ) * b + 1 ∧
    (∀ j', 1 ≤ j' → j' < K → ∀ i, c.mem (frameAddr K j' i) = 0) ∧ c.coins = c0.coins

def PF1 (L0 n a b K D : ℕ) (c0 c : Config) : Prop :=
  PCommon L0 n a b K c0 c ∧
    c.mem 0 = ((32 * L0 + 27 : ℕ) : ℤ) ∧ c.mem 22 = ((32 * L0 - 1 : ℕ) : ℤ) ∧
    c.mem 23 = 4 ∧ c.mem 24 = 1 ∧ c.mem 25 = 0 ∧ c.mem 26 = 0 ∧ c.mem 14 = 28 ∧ c.mem 16 = 0 ∧
    (∀ i < 28, c.mem (32 * L0 + i) = c0.mem (4 + i)) ∧
    (∀ t < L0, c.mem (32 + t) = c0.mem (32 + t)) ∧
    c.cost ≤ c0.cost + 3000 * D + PWAB a b

def PF2 (L0 n a b K D : ℕ) (c0 c : Config) : Prop :=
  PCommon L0 n a b K c0 c ∧
    c.mem 0 = ((32 * L0 + 27 : ℕ) : ℤ) ∧ c.mem 24 = 1 ∧ c.mem 25 = 0 ∧ c.mem 26 = 0 ∧
    (∀ t < 28, c.mem (frameAddr K 0 (4 + t)) = c0.mem (4 + t)) ∧
    (∀ t < L0, c.mem (32 + t) = c0.mem (32 + t)) ∧
    c.cost ≤ c0.cost + 3000 * D + PWAB a b + (28 * PX D + 9)

def PF3 (L0 n a b K D : ℕ) (c0 c : Config) : Prop :=
  PCommon L0 n a b K c0 c ∧
    c.mem 14 = L0 ∧ c.mem 16 = 0 ∧ c.mem 22 = 31 ∧ c.mem 23 = 32 ∧
    c.mem 24 = 1 ∧ c.mem 25 = 0 ∧ c.mem 26 = 0 ∧
    (∀ t < 28, c.mem (frameAddr K 0 (4 + t)) = c0.mem (4 + t)) ∧
    (∀ t < L0, c.mem (32 + t) = c0.mem (32 + t)) ∧
    c.cost ≤ c0.cost + 3000 * D + PWAB a b + (28 * PX D + 9) + 200 * D

def PF4 (L0 n a b K D : ℕ) (c0 c : Config) : Prop :=
  PCommon L0 n a b K c0 c ∧
    (∀ t < 28, c.mem (frameAddr K 0 (4 + t)) = c0.mem (4 + t)) ∧
    (∀ t < L0, c.mem (frameAddr K 0 (32 + t)) = c0.mem (32 + t)) ∧
    c.cost ≤ c0.cost + 3000 * D + PWAB a b + (28 * PX D + 9) + 200 * D + (L0 * PX D + 9)

theorem frame_ne_frame0 {K j' i i' : ℕ} (h1 : 1 ≤ j') (h2 : j' < K) :
    frameAddr K j' i ≠ frameAddr K 0 i' := by
  intro h; have := (frameAddr_eq h2 (by omega) h).1; omega

theorem prep_st1 (ω : ℕ → Bool) (L0 n a b K D : ℕ) (hL : 2 ≤ L0) (hK : K = 32 * L0 + 32)
    (hD : D = wordLen (K : ℤ)) (c0 : Config) (h0 : c0.mem 0 = L0) (h1 : c0.mem 1 = n)
    (h2 : c0.mem 2 = a) (h3 : c0.mem 3 = b) (hw : ∀ i, 4 ≤ i → wordLen (c0.mem i) ≤ 3)
    (hz : ∀ i, L0 < i → c0.mem i = 0) :
    Spec ω (Block.straight normIs) (fun c => c = c0) (fun _ c' => PF1 L0 n a b K D c0 c') := by
  refine (spec_straight ω normIs normIs_nonJump).conseq (fun _ _ _ => trivial) ?_
  intro c c' _ _ hc hc'
  subst hc hc'
  obtain ⟨E0, E4, E10, E12, E22, E23, E24, E25, E26, E14, E16, E1, E2, E3, E5, E6, E7, E8⟩ :=
    normIs_exec ω c L0 a b h0 hL h2 h3 (fun i hi => hw (4 + i) (by omega))
  generalize execs normIs ω c = e at *
  refine ⟨⟨E1.trans h1, E2, E3, E4, by rw [E10, hK], E12, fun j' hj1 hj2 i => ?_, E7⟩,
    E0, E22, E23, E24, E25, E26, E14, E16, E5, fun t ht => E6 _ (by omega) (by omega), ?_⟩
  · have := le_frameAddr K j' i
    rw [E6 _ (by omega) (by omega), hz _ (by omega)]
  · rw [hD, ← hK] at *; unfold PWAB; exact (show e.cost ≤ _ by omega)

theorem prep_st2 (ω : ℕ → Bool) (L0 n a b K D : ℕ) (hL : 2 ≤ L0) (hK : K = 32 * L0 + 32)
    (hD : D = wordLen (K : ℤ)) (c0 : Config) (hw : ∀ i, 4 ≤ i → wordLen (c0.mem i) ≤ 3) :
    Spec ω copyLoop (PF1 L0 n a b K D c0) (fun _ c' => PF2 L0 n a b K D c0 c') := by
  have hfa1 : ∀ i, frameAddr 1 0 i = i + 1 := fun i => by unfold frameAddr; ring
  have hF0 : ∀ i, K ≤ frameAddr K 0 i := fun i => le_frameAddr _ _ _
  have hW : ∀ t < 28, frameAddr 1 0 (32 * L0 - 1 + t) + frameAddr K 0 (4 + t) ≤ K * K := by
    intro t ht
    rw [hfa1]
    have : frameAddr K 0 (4 + t) ≤ 33 * K := by unfold frameAddr; nlinarith
    have : 34 * K ≤ K * K := Nat.mul_le_mul_right _ (by omega)
    omega
  refine (spec_copyLoop ω 28 (32 * L0 - 1) 4 1 0 K 0 (K * K) 3 le_rfl (by omega)
    (fun t _ => by rw [hfa1]; omega) (fun t _ => le_trans (by omega) (hF0 _))
    (fun t _ t' _ => by rw [hfa1]; have := hF0 (4 + t'); omega) hW).conseq ?_ ?_
  · intro c _ ⟨⟨_, _, _, r4, r10, _, _, _⟩, _, r22, r23, r24, r25, r26, r14, r16, hs, _, _⟩
    refine ⟨r4, r16, r22, by rw [r23]; rfl, by rw [r24]; rfl, by rw [r25]; rfl, r10,
      by rw [r26]; rfl, by rw [r14]; rfl, fun t ht => ?_⟩
    rw [hfa1, show 32 * L0 - 1 + t + 1 = 32 * L0 + t by omega, hs t ht]
    exact hw _ (by omega)
  · intro c c' _ _ ⟨⟨r1, r2, r3, r4, r10, r12, hz, hco⟩, r0, _, _, r24, r25, r26, _, _, hs, hsrc,
      hcost⟩ ⟨hdst, hkeep, _, _, hco', hcost'⟩
    have kr : ∀ x, x < K → x ≠ 14 → x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → c'.mem x = c.mem x :=
      fun x hx a1 a2 a3 a4 a5 => hkeep x a1 a2 a3 a4 a5 (fun t _ => by have := hF0 (4 + t); omega)
    refine ⟨⟨by rw [kr 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r1],
      by rw [kr 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r2],
      by rw [kr 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r3],
      by rw [kr 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r4],
      by rw [kr 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r10],
      by rw [kr 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r12],
      fun j' hj1 hj2 i => ?_, by rw [hco', hco]⟩,
      by rw [kr 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r0],
      by rw [kr 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r24],
      by rw [kr 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r25],
      by rw [kr 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r26],
      fun t ht => ?_, fun t ht => ?_, ?_⟩
    · have := le_frameAddr K j' i
      rw [hkeep _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t _ => frame_ne_frame0 hj1 hj2), hz j' hj1 hj2 i]
    · rw [hdst t ht, hfa1, show 32 * L0 - 1 + t + 1 = 32 * L0 + t by omega, hs t ht]
    · rw [kr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hsrc t ht]
    · have hs := copy_step_le K D 28 hD (by omega)
      have a14 := adrLen_le_6 (d := 14) (by norm_num)
      have hm : 28 * (300 * wordLen ((K * K : ℕ) : ℤ) * wordLen ((K * K : ℕ) : ℤ) + 2 * 3 +
          loopCost 14 4 28) ≤ 28 * PX D := Nat.mul_le_mul_left _ hs
      generalize 28 * (300 * wordLen ((K * K : ℕ) : ℤ) * wordLen ((K * K : ℕ) : ℤ) + 2 * 3 +
          loopCost 14 4 28) = u at hm hcost'
      omega


theorem s2Is_nonJump : ∀ i ∈ s2Is, i.NonJump := by
  intro i hi; simp only [s2Is, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem s3Is_nonJump : ∀ i ∈ s3Is, i.NonJump := by
  intro i hi; simp only [s3Is, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem prep_st3 (ω : ℕ → Bool) (L0 n a b K D : ℕ) (hL : 2 ≤ L0) (hK : K = 32 * L0 + 32)
    (hD : D = wordLen (K : ℤ)) (c0 : Config) :
    Spec ω (Block.straight s2Is) (PF2 L0 n a b K D c0) (fun _ c' => PF3 L0 n a b K D c0 c') := by
  refine (spec_straight ω s2Is s2Is_nonJump).conseq (fun _ _ _ => trivial) ?_
  intro c c' _ _ ⟨⟨r1, r2, r3, r4, r10, r12, hz, hco⟩, r0, r24, r25, r26, hd1, hsrc, hcost⟩ hc'
  subst hc'
  obtain ⟨M, C, T⟩ := s2Is_exec ω c L0 r0
  generalize execs s2Is ω c = e at *
  have kept : ∀ x, x ≠ 31 → x ≠ 14 → x ≠ 22 → x ≠ 23 → x ≠ 16 → e.mem x = c.mem x := by
    intro x a1 a2 a3 a4 a5; rw [M]; simp [Function.update_apply, a1, a2, a3, a4, a5]
  have kb : ∀ x, 32 ≤ x → e.mem x = c.mem x := fun x hx =>
    kept x (by omega) (by omega) (by omega) (by omega) (by omega)
  have hF0 : ∀ j i, K ≤ frameAddr K j i := fun j i => le_frameAddr _ _ _
  refine ⟨⟨by rw [kept 1 (by omega) (by omega) (by omega) (by omega) (by omega), r1],
    by rw [kept 2 (by omega) (by omega) (by omega) (by omega) (by omega), r2],
    by rw [kept 3 (by omega) (by omega) (by omega) (by omega) (by omega), r3],
    by rw [kept 4 (by omega) (by omega) (by omega) (by omega) (by omega), r4],
    by rw [kept 10 (by omega) (by omega) (by omega) (by omega) (by omega), r10],
    by rw [kept 12 (by omega) (by omega) (by omega) (by omega) (by omega), r12],
    fun j' hj1 hj2 i => by have := hF0 j' i; rw [kb _ (by omega), hz j' hj1 hj2 i], C.trans hco⟩,
    by rw [M]; simp, by rw [M]; simp, by rw [M]; simp, by rw [M]; simp,
    by rw [kept 24 (by omega) (by omega) (by omega) (by omega) (by omega), r24],
    by rw [kept 25 (by omega) (by omega) (by omega) (by omega) (by omega), r25],
    by rw [kept 26 (by omega) (by omega) (by omega) (by omega) (by omega), r26],
    fun t ht => by have := hF0 0 (4 + t); rw [kb _ (by omega), hd1 t ht],
    fun t ht => by rw [kb _ (by omega), hsrc t ht], ?_⟩
  rw [hD, hK] at *
  exact (show e.cost ≤ _ by omega)

theorem prep_st4 (ω : ℕ → Bool) (L0 n a b K D : ℕ) (hL : 2 ≤ L0) (hK : K = 32 * L0 + 32)
    (hD : D = wordLen (K : ℤ)) (c0 : Config) (hw : ∀ i, 4 ≤ i → wordLen (c0.mem i) ≤ 3) :
    Spec ω copyLoop (PF3 L0 n a b K D c0) (fun _ c' => PF4 L0 n a b K D c0 c') := by
  have hfa1 : ∀ i, frameAddr 1 0 i = i + 1 := fun i => by unfold frameAddr; ring
  have hF0 : ∀ i, K ≤ frameAddr K 0 i := fun i => le_frameAddr _ _ _
  have hW : ∀ t < L0, frameAddr 1 0 (31 + t) + frameAddr K 0 (32 + t) ≤ K * K := by
    intro t ht
    rw [hfa1]
    have : frameAddr K 0 (32 + t) ≤ (33 + L0) * K := by
      unfold frameAddr; have := Nat.mul_le_mul_right K (show 32 + t + 1 ≤ 33 + L0 by omega)
      omega
    have : (34 + L0) * K ≤ K * K := Nat.mul_le_mul_right _ (by omega)
    have : (34 + L0) * K = (33 + L0) * K + K := by ring
    omega
  refine (spec_copyLoop ω L0 31 32 1 0 K 0 (K * K) 3 le_rfl (by omega)
    (fun t _ => by rw [hfa1]; omega) (fun t _ => le_trans (by omega) (hF0 _))
    (fun t _ t' _ => by rw [hfa1]; have := hF0 (32 + t'); omega) hW).conseq ?_ ?_
  · intro c _ ⟨⟨_, _, _, r4, r10, _, _, _⟩, r14, r16, r22, r23, r24, r25, r26, _, hsrc, _⟩
    refine ⟨r4, r16, by rw [r22]; rfl, by rw [r23]; rfl, by rw [r24]; rfl, by rw [r25]; rfl, r10,
      by rw [r26]; rfl, r14, fun t ht => ?_⟩
    rw [hfa1, show 31 + t + 1 = 32 + t by omega, hsrc t ht]
    exact hw _ (by omega)
  · intro c c' _ _ ⟨⟨r1, r2, r3, r4, r10, r12, hz, hco⟩, _, _, _, _, _, _, _, hd1, hsrc,
      hcost⟩ ⟨hdst, hkeep, _, _, hco', hcost'⟩
    have kr : ∀ x, x < K → x ≠ 14 → x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → c'.mem x = c.mem x :=
      fun x hx a1 a2 a3 a4 a5 => hkeep x a1 a2 a3 a4 a5 (fun t _ => by have := hF0 (32 + t); omega)
    refine ⟨⟨by rw [kr 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r1],
      by rw [kr 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r2],
      by rw [kr 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r3],
      by rw [kr 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r4],
      by rw [kr 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r10],
      by rw [kr 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), r12],
      fun j' hj1 hj2 i => ?_, by rw [hco', hco]⟩, fun t ht => ?_, fun t ht => ?_, ?_⟩
    · have := le_frameAddr K j' i
      rw [hkeep _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t _ => frame_ne_frame0 hj1 hj2), hz j' hj1 hj2 i]
    · have := hF0 (4 + t)
      rw [hkeep _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t' _ h => by have := (frameAddr_eq (by omega) (by omega) h).2; omega), hd1 t ht]
    · rw [hdst t ht, hfa1, show 31 + t + 1 = 32 + t by omega, hsrc t ht]
    · have hs := copy_step_le K D L0 hD (by omega)
      have a14 := adrLen_le_6 (d := 14) (by norm_num)
      have hm : L0 * (300 * wordLen ((K * K : ℕ) : ℤ) * wordLen ((K * K : ℕ) : ℤ) + 2 * 3 +
          loopCost 14 4 L0) ≤ L0 * PX D := Nat.mul_le_mul_left _ hs
      generalize L0 * (300 * wordLen ((K * K : ℕ) : ℤ) * wordLen ((K * K : ℕ) : ℤ) + 2 * 3 +
          loopCost 14 4 L0) = u at hm hcost'
      generalize L0 * PX D = v at hm hcost ⊢
      omega

/-- Postcondition of the preprocessing block. -/
def PrepPost (L0 n a b : ℕ) (c c' : Config) : Prop :=
  c'.mem 1 = n ∧ c'.mem 2 = a ∧ c'.mem 3 = b ∧ c'.mem 4 = 1 ∧
    c'.mem 10 = ((32 * L0 + 32 : ℕ) : ℤ) ∧ c'.mem 11 = 3 ∧ c'.mem 12 = (a : ℤ) * b + 1 ∧
    c'.mem 13 = a ∧ c'.mem 22 = 4 ∧ c'.mem 24 = ((32 * L0 + 32 : ℕ) : ℤ) ∧ c'.mem 25 = 0 ∧
    (∀ i, 4 ≤ i → i < 32 + L0 → c'.mem (frameAddr (32 * L0 + 32) 0 i) = c.mem i) ∧
    (∀ j', 1 ≤ j' → j' < 32 * L0 + 32 → ∀ i, c'.mem (frameAddr (32 * L0 + 32) j' i) = 0) ∧
    c'.coins = c.coins ∧
    c'.cost ≤ c.cost + 5000 * wordLen ((32 * L0 + 32 : ℕ) : ℤ) *
      wordLen ((32 * L0 + 32 : ℕ) : ℤ) * (L0 + 30) + PWAB a b

theorem prep_cost_arith (D L0 x : ℕ) (hD : 2 ≤ D) (hx : x ≤ D) :
    3000 * D + (28 * PX D + 9) + 200 * D + (L0 * PX D + 9) + (200 + D + x) ≤
      5000 * D * D * (L0 + 30) := by
  unfold PX
  have h1 : 47 + 3 * D ≤ 50 * D * D := by nlinarith
  have h2 : L0 * (1200 * D * D + 47 + 3 * D) ≤ L0 * (1250 * D * D) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have h3 : 4 ≤ D * D := by nlinarith
  nlinarith

theorem prep_st5 (ω : ℕ → Bool) (L0 n a b K D : ℕ) (hL : 2 ≤ L0) (ha : a ≤ L0)
    (hK : K = 32 * L0 + 32) (hD : D = wordLen (K : ℤ)) (c0 : Config) :
    Spec ω (Block.straight s3Is) (PF4 L0 n a b K D c0) (fun _ c' => PrepPost L0 n a b c0 c') := by
  refine (spec_straight ω s3Is s3Is_nonJump).conseq (fun _ _ _ => trivial) ?_
  intro c c' _ _ ⟨⟨r1, r2, r3, r4, r10, r12, hz, hco⟩, hd1, hd2, hcost⟩ hc'
  subst hc'
  obtain ⟨M, C, T⟩ := s3Is_exec ω c K a r10 r2
  generalize execs s3Is ω c = e at *
  have kept : ∀ x, x ≠ 24 → x ≠ 25 → x ≠ 11 → x ≠ 22 → x ≠ 13 → e.mem x = c.mem x := by
    intro x a1 a2 a3 a4 a5; rw [M]; simp [Function.update_apply, a1, a2, a3, a4, a5]
  have hF0 : ∀ j i, K ≤ frameAddr K j i := fun j i => le_frameAddr _ _ _
  have kb : ∀ x, K ≤ x → e.mem x = c.mem x := fun x hx =>
    kept x (by omega) (by omega) (by omega) (by omega) (by omega)
  have hD2 : 2 ≤ D := by
    have := wl_nat_le (show 1 ≤ K by omega)
    have h : wordLen ((1 : ℕ) : ℤ) = 2 := by decide
    omega
  have hwa : wordLen (a : ℤ) ≤ D := hD ▸ wl_nat_le (by omega)
  subst hK
  refine ⟨by rw [kept 1 (by omega) (by omega) (by omega) (by omega) (by omega), r1],
    by rw [kept 2 (by omega) (by omega) (by omega) (by omega) (by omega), r2],
    by rw [kept 3 (by omega) (by omega) (by omega) (by omega) (by omega), r3],
    by rw [kept 4 (by omega) (by omega) (by omega) (by omega) (by omega), r4],
    by rw [kept 10 (by omega) (by omega) (by omega) (by omega) (by omega), r10],
    by rw [M]; simp, by rw [kept 12 (by omega) (by omega) (by omega) (by omega) (by omega), r12],
    by rw [M]; simp, by rw [M]; simp, by rw [M]; simp, by rw [M]; simp,
    fun i hi1 hi2 => ?_, fun j' hj1 hj2 i => by rw [kb _ (hF0 j' i), hz j' hj1 hj2 i],
    C.trans hco, ?_⟩
  · rw [kb _ (hF0 0 i)]
    rcases Nat.lt_or_ge i 32 with h | h
    · have := hd1 (i - 4) (by omega); rwa [show 4 + (i - 4) = i by omega] at this
    · have := hd2 (i - 32) (by omega); rwa [show 32 + (i - 32) = i by omega] at this
  · have ar := prep_cost_arith D L0 (wordLen (a : ℤ)) hD2 hwa
    show e.cost ≤ _
    rw [← hD]
    generalize PWAB a b = w at *
    generalize 5000 * D * D * (L0 + 30) = z at *
    generalize PX D = p at *
    omega

theorem spec_prep (ω : ℕ → Bool) (L0 n a b : ℕ) (hL : 2 ≤ L0) (ha : a ≤ L0) :
    Spec ω prep (fun c => c.mem 0 = L0 ∧ c.mem 1 = n ∧ c.mem 2 = a ∧ c.mem 3 = b ∧
        (∀ i, 4 ≤ i → wordLen (c.mem i) ≤ 3) ∧ ∀ i, L0 < i → c.mem i = 0)
      (PrepPost L0 n a b) := by
  refine Spec.of_forall fun c0 _ ⟨h0, h1, h2, h3, hw, hz⟩ => ?_
  have hK : 32 * L0 + 32 = 32 * L0 + 32 := rfl
  have hD : wordLen ((32 * L0 + 32 : ℕ) : ℤ) = wordLen ((32 * L0 + 32 : ℕ) : ℤ) := rfl
  refine (spec_seq (prep_st1 ω L0 n a b _ _ hL hK hD c0 h0 h1 h2 h3 hw hz)
    (spec_seq (prep_st2 ω L0 n a b _ _ hL hK hD c0 hw)
      (spec_seq (prep_st3 ω L0 n a b _ _ hL hK hD c0)
        (spec_seq (prep_st4 ω L0 n a b _ _ hL hK hD c0 hw)
          (prep_st5 ω L0 n a b _ _ hL ha hK hD c0)
          (fun _ _ _ _ _ h => h))
        (fun _ _ _ _ _ h => h))
      (fun _ _ _ _ _ h => h))
    (fun _ _ _ _ _ h => h)).conseq (fun _ _ h => h) ?_
  intro c c'' _ _ hc ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩
  subst hc; exact h

end C33
end SubsetSumPartialMatch.SubsetSum

-- ===== part G =====
/-! C33 part G: the main block (prep, loop over A, loop over B). -/

namespace SubsetSumPartialMatch.SubsetSum
namespace C33

theorem outerKept_reg {K jb cnt x : ℕ} (hK : 32 ≤ K) (hx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨
    x = 10 ∨ x = 12 ∨ x = 24 ∨ x = 25) : OuterKept K jb cnt x := by
  have hx' : x < 32 := by omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, fun v h => ?_, fun j' _ _ i h => ?_⟩
  · have := le_tabAddr K v; omega
  · have := le_frameAddr K j' i; omega

theorem frame0_ne_tab {K : ℕ} (hK : 3 ≤ K) (v : ℤ) (i : ℕ) : frameAddr K 0 i ≠ tabAddr K v := by
  intro e; unfold tabAddr at e; split_ifs at e
  · have := (frameAddr_eq (by omega) (by omega) e).1; omega
  · have := (frameAddr_eq (by omega) (by omega) e).1; omega

theorem outerKept_frame {K jb cnt j i : ℕ} (hK : 32 ≤ K) (hjK : j < K) (hjc : jb + cnt ≤ K) (hjb : 1 ≤ jb)
    (hj : j = 0 ∨ (3 ≤ j ∧ (j < jb ∨ jb + cnt ≤ j))) : OuterKept K jb cnt (frameAddr K j i) := by
  have hF := le_frameAddr K j i
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, fun v h => ?_, fun j' h1 h2 i' h => ?_⟩
  · rcases hj with hj | ⟨hj, _⟩
    · subst hj; exact frame0_ne_tab (by omega) v i h
    · exact tabAddr_ne_frame hj hjK v h.symm
  · have := (frameAddr_eq hjK (by omega) h).1; omega

/-- State after the preprocessing and the loop over `A`. -/
def BQ2 (L0 n a b G LoA WoA TnA X : ℕ) (wB oA : ℕ → List ℤ) (c0 c : Config) : Prop :=
  c.mem 1 = n ∧ c.mem 2 = a ∧ c.mem 3 = b ∧ c.mem 4 = 1 ∧
    c.mem 10 = ((32 * L0 + 32 : ℕ) : ℤ) ∧ c.mem 11 = ((3 + a : ℕ) : ℤ) ∧
    c.mem 12 = ((a * b + 1 : ℕ) : ℤ) ∧ c.mem 22 = ((4 + a * n : ℕ) : ℤ) ∧
    c.mem 24 = ((32 * L0 + 32 : ℕ) : ℤ) ∧ c.mem 25 = 0 ∧
    (∀ v, c.mem (tabAddr (32 * L0 + 32) v) = tabSum oA a v % ((a * b + 1 : ℕ) : ℤ)) ∧
    (∀ k < b, ∀ t (ht : t < (wB k).length),
      c.mem (frameAddr (32 * L0 + 32) 0 (4 + a * n + k * n + t)) = (wB k)[t]) ∧
    (∀ j', 3 + a ≤ j' → j' < 32 * L0 + 32 → ∀ i, c.mem (frameAddr (32 * L0 + 32) j' i) = 0) ∧
    c.coins = c0.coins ∧
    c.cost ≤ c0.cost + (5000 * wordLen ((32 * L0 + 32 : ℕ) : ℤ) *
      wordLen ((32 * L0 + 32 : ℕ) : ℤ) * (L0 + 30) + PWAB a b) +
      (a * ((3000 * G * G * (n + 1 + LoA + WoA) + 5000 * G * TnA) + loopCost 13 4 a) +
        (adrLen 13 + 3)) + X

theorem big_stA (ω : ℕ → Bool) (AL : Program) (hQ : Deterministic AL)
    (L0 n a b G LoA WoA TnA : ℕ) (wA wB oA : ℕ → List ℤ) (c0 : Config)
    (hL : 2 ≤ L0) (hn : 1 ≤ n) (hab : (a + b) * n ≤ L0)
    (hlenA : ∀ k < a, (wA k).length = n)
    (ho : ∀ k < a, Outputs AL blankTape ((n : ℤ) :: wA k) (oA k))
    (hc : ∀ k < a, CostWithin AL blankTape ((n : ℤ) :: wA k) TnA)
    (hLo : ∀ k < a, (oA k).length ≤ LoA) (hWo : ∀ k < a, wordsLen (oA k) ≤ WoA)
    (hG : wordLen (((frameAddr (32 * L0 + 32) 0 (4 + a * n) +
      frameAddr (32 * L0 + 32) (3 + a) (n + 2 + LoA) : ℕ)) : ℤ) ≤ G)
    (hnG : wordLen ((n : ℤ) + 1) ≤ G) (hMG : wordLen ((a * b + 1 : ℕ) : ℤ) ≤ G)
    (hws : ∀ k < a, ∀ t (ht : t < (wA k).length), wordLen ((wA k)[t]) ≤ 3)
    (hlayA : ∀ k < a, ∀ t (ht : t < (wA k).length), c0.mem (4 + k * n + t) = (wA k)[t])
    (hlayB : ∀ k < b, ∀ t (ht : t < (wB k).length), (wB k).length = n →
      c0.mem (4 + a * n + k * n + t) = (wB k)[t])
    (hlenB : ∀ k < b, (wB k).length = n) :
    Spec ω (loopB 13 4 (strA AL)) (fun c => PrepPost L0 n a b c0 c ∧ c.cost ≤ c0.cost +
        (5000 * wordLen ((32 * L0 + 32 : ℕ) : ℤ) * wordLen ((32 * L0 + 32 : ℕ) : ℤ) * (L0 + 30) +
          PWAB a b))
      (fun _ c' => BQ2 L0 n a b G LoA WoA TnA 0 wB oA c0 c') := by
  have ha : a ≤ L0 := le_trans (Nat.le_mul_of_pos_right _ hn) (le_trans
    (Nat.mul_le_mul_right n (Nat.le_add_right a b)) hab)
  have hb : b ≤ L0 := le_trans (Nat.le_mul_of_pos_right _ hn) (le_trans
    (Nat.mul_le_mul_right n (Nat.le_add_left b a)) hab)
  have hidx : ∀ k < a, ∀ t < n, 4 + k * n + t < 32 + L0 := by
    intro k hk t ht
    have : (k + 1) * n ≤ a * n := Nat.mul_le_mul_right n hk
    have : a * n ≤ (a + b) * n := Nat.mul_le_mul_right n (Nat.le_add_right a b)
    rw [Nat.add_mul] at *; omega
  have hidxB : ∀ k < b, ∀ t < n, 4 + a * n + k * n + t < 32 + L0 := by
    intro k hk t ht
    have : (k + 1) * n ≤ b * n := Nat.mul_le_mul_right n hk
    rw [Nat.add_mul] at *; omega
  refine (spec_outerA ω AL hQ a n (32 * L0 + 32) (a * b + 1) G LoA WoA 3 4 TnA wA oA (by omega)
    le_rfl (by omega) (by omega) hlenA ho hc hLo hWo hG hnG hMG hws).conseq ?_ ?_
  · intro c _ ⟨⟨p1, _, _, p4, p10, p11, p12, p13, p22, p24, p25, pf0, pz, _, _⟩, _⟩
    refine ⟨p1, p4, p10, by rw [p11]; norm_num, by rw [p12]; push_cast; try ring, by rw [p22]; norm_num,
      p24, p25, p13, fun k hk t ht => ?_, fun j' h1 h2 i => pz j' (by omega) (by omega) i,
      fun v => ?_⟩
    · rw [pf0 _ (by omega) (hidx k hk t (by rw [← hlenA k hk]; exact ht)), hlayA k hk t ht]
    · unfold tabAddr; split_ifs
      · exact pz 1 le_rfl (by omega) _
      · exact pz 2 (by omega) (by omega) _
  · intro c c' _ _ ⟨⟨p1, p2, p3, p4, p10, _, p12, _, _, p24, p25, pf0, pz, pco, _⟩, pc⟩
      ⟨htab, r11, r22, _, hk, hco, hcost⟩
    have kr : ∀ x, (x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 10 ∨ x = 12 ∨ x = 24 ∨ x = 25) →
        c'.mem x = c.mem x := fun x hx => hk x (outerKept_reg (by omega) hx)
    refine ⟨by rw [kr 1 (by omega), p1], by rw [kr 2 (by omega), p2], by rw [kr 3 (by omega), p3],
      by rw [kr 4 (by omega), p4], by rw [kr 10 (by omega), p10], by rw [r11]; push_cast; try ring,
      by rw [kr 12 (by omega), p12]; push_cast; try ring, by rw [r22]; push_cast; try ring,
      by rw [kr 24 (by omega), p24], by rw [kr 25 (by omega), p25], fun v => by rw [htab v],
      fun k hkb t ht => ?_, fun j' h1 h2 i => ?_, by rw [hco, pco], ?_⟩
    · rw [hk _ (outerKept_frame (by omega) (by omega) (by omega) (by omega) (Or.inl rfl)),
        pf0 _ (by omega) (hidxB k hkb t (by rw [← hlenB k hkb]; exact ht)),
        hlayB k hkb t ht (hlenB k hkb)]
    · rw [hk _ (outerKept_frame (by omega) h2 (by omega) (by omega) (Or.inr ⟨by omega, Or.inr h1⟩)),
        pz j' (by omega) h2 i]
    · omega

theorem s4Is_nonJump : ∀ i ∈ s4Is, i.NonJump := by
  intro i hi; simp only [s4Is, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> trivial

theorem big_stS (ω : ℕ → Bool) (L0 n a b G LoA WoA TnA : ℕ) (wB oA : ℕ → List ℤ) (c0 : Config)
    (hL : 2 ≤ L0) :
    Spec ω (Block.straight s4Is) (BQ2 L0 n a b G LoA WoA TnA 0 wB oA c0)
      (fun _ c' => BQ2 L0 n a b G LoA WoA TnA (100 + wordLen (b : ℤ)) wB oA c0 c' ∧
        c'.mem 13 = b ∧ c'.mem 21 = 0) := by
  refine (spec_straight ω s4Is s4Is_nonJump).conseq (fun _ _ _ => trivial) ?_
  intro c c' _ _ ⟨p1, p2, p3, p4, p10, p11, p12, p22, p24, p25, ptab, play, pz, pco, pcost⟩ hc'
  subst hc'
  obtain ⟨M, C, T⟩ := s4Is_exec ω c b p3
  generalize execs s4Is ω c = e at *
  have kept : ∀ x, x ≠ 21 → x ≠ 13 → e.mem x = c.mem x := by
    intro x a1 a2; rw [M]; simp [Function.update_apply, a1, a2]
  have kb : ∀ x, 32 * L0 + 32 ≤ x → e.mem x = c.mem x := fun x hx => kept x (by omega) (by omega)
  refine ⟨⟨by rw [kept 1 (by omega) (by omega), p1], by rw [kept 2 (by omega) (by omega), p2],
    by rw [kept 3 (by omega) (by omega), p3], by rw [kept 4 (by omega) (by omega), p4],
    by rw [kept 10 (by omega) (by omega), p10], by rw [kept 11 (by omega) (by omega), p11],
    by rw [kept 12 (by omega) (by omega), p12], by rw [kept 22 (by omega) (by omega), p22],
    by rw [kept 24 (by omega) (by omega), p24], by rw [kept 25 (by omega) (by omega), p25],
    fun v => by rw [kb _ (le_tabAddr _ _), ptab v],
    fun k hk t ht => by rw [kb _ (le_frameAddr _ _ _), play k hk t ht],
    fun j' h1 h2 i => by rw [kb _ (le_frameAddr _ _ _), pz j' h1 h2 i], C.trans pco, ?_⟩,
    by rw [M]; simp, by rw [M]; simp⟩
  exact (show e.cost ≤ _ by omega)

/-- Final state of the main loops. -/
def BQ4 (L0 n a b G LoA WoA TnA LoB WoB TnB : ℕ) (oA oB : ℕ → List ℤ) (c0 c : Config) : Prop :=
  c.mem 21 = dotSum (fun v => tabSum oA a v % ((a * b + 1 : ℕ) : ℤ)) oB b % ((a * b + 1 : ℕ) : ℤ) ∧
    c.coins = c0.coins ∧
    c.cost ≤ c0.cost + (5000 * wordLen ((32 * L0 + 32 : ℕ) : ℤ) *
      wordLen ((32 * L0 + 32 : ℕ) : ℤ) * (L0 + 30) + PWAB a b) +
      (a * ((3000 * G * G * (n + 1 + LoA + WoA) + 5000 * G * TnA) + loopCost 13 4 a) +
        (adrLen 13 + 3)) + (100 + wordLen (b : ℤ)) +
      (b * ((3000 * G * G * (n + 1 + LoB + WoB) + 5000 * G * TnB) + loopCost 13 4 b) +
        (adrLen 13 + 3))

theorem big_stB (ω : ℕ → Bool) (AR : Program) (hQ : Deterministic AR)
    (L0 n a b G LoA WoA TnA LoB WoB TnB : ℕ) (wB oA oB : ℕ → List ℤ) (c0 : Config)
    (hL : 2 ≤ L0) (hn : 1 ≤ n) (hab : (a + b) * n ≤ L0)
    (hlenB : ∀ k < b, (wB k).length = n)
    (ho : ∀ k < b, Outputs AR blankTape ((n : ℤ) :: wB k) (oB k))
    (hc : ∀ k < b, CostWithin AR blankTape ((n : ℤ) :: wB k) TnB)
    (hLo : ∀ k < b, (oB k).length ≤ LoB) (hWo : ∀ k < b, wordsLen (oB k) ≤ WoB)
    (hG : wordLen (((frameAddr (32 * L0 + 32) 0 (4 + a * n + b * n) +
      frameAddr (32 * L0 + 32) (3 + a + b) (n + 2 + LoB) : ℕ)) : ℤ) ≤ G)
    (hnG : wordLen ((n : ℤ) + 1) ≤ G) (hMG : wordLen ((a * b + 1 : ℕ) : ℤ) ≤ G)
    (hws : ∀ k < b, ∀ t (ht : t < (wB k).length), wordLen ((wB k)[t]) ≤ 3) :
    Spec ω (loopB 13 4 (strB AR))
      (fun c => BQ2 L0 n a b G LoA WoA TnA (100 + wordLen (b : ℤ)) wB oA c0 c ∧
        c.mem 13 = b ∧ c.mem 21 = 0)
      (fun _ c' => BQ4 L0 n a b G LoA WoA TnA LoB WoB TnB oA oB c0 c') := by
  have ha : a ≤ L0 := le_trans (Nat.le_mul_of_pos_right _ hn) (le_trans
    (Nat.mul_le_mul_right n (Nat.le_add_right a b)) hab)
  have hb : b ≤ L0 := le_trans (Nat.le_mul_of_pos_right _ hn) (le_trans
    (Nat.mul_le_mul_right n (Nat.le_add_left b a)) hab)
  have hM : (0 : ℤ) < ((a * b + 1 : ℕ) : ℤ) := by positivity
  refine (spec_outerB ω AR hQ b n (32 * L0 + 32) (a * b + 1) G LoB WoB (3 + a) (4 + a * n) TnB wB oB
    (by omega) (by omega) (by omega) (by omega) hlenB ho hc hLo hWo hG hnG hMG hws
    (fun v => tabSum oA a v % ((a * b + 1 : ℕ) : ℤ))
    (fun v => ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩)).conseq ?_ ?_
  · intro c _ ⟨⟨p1, _, _, p4, p10, p11, p12, p22, p24, p25, ptab, play, pz, _, _⟩, p13, p21⟩
    exact ⟨p1, p4, p10, p11, p12, p22, p24, p25, p13, play,
      fun j' h1 h2 i => pz j' h1 (by omega) i, ptab, p21⟩
  · intro c c' _ _ ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, pco, pcost⟩, _, _⟩ ⟨r21, _, hco, hcost⟩
    exact ⟨r21, hco.trans pco, by omega⟩

@[simp] theorem outputOf_tick (c : Config) (k : ℕ) : outputOf (c.tick k) = outputOf c := rfl

def OUTB (v : ℤ) : Block := Block.straight [.const 0 1, .const 1 v]

theorem OUTB_noRand (v : ℤ) : (OUTB v).NoRand := Block.noRand_straight (by simp)

theorem spec_OUTB (ω : ℕ → Bool) (v : ℤ) (hv : v = 0 ∨ v = 1) :
    Spec ω (OUTB v) (fun _ => True)
      (fun c c' => outputOf c' = [v] ∧ c'.coins = c.coins ∧ c'.cost ≤ c.cost + 20) := by
  refine (spec_straight ω _ (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> trivial)).conseq
    (fun _ _ _ => trivial) ?_
  intro c c' _ _ _ hc'
  subst hc'
  refine ⟨?_, by simp [execs, exec, Config.write], ?_⟩
  · simp [outputOf, execs, exec, Config.write, Function.update_apply]
  · have a0 : adrLen 0 = 1 := by decide
    have a1 : adrLen 1 = 2 := by decide
    have w0 : wordLen 0 = 1 := by decide
    have w1 : wordLen 1 = 2 := by decide
    rcases hv with rfl | rfl
    · simp [execs, exec, Config.write, a0, a1, w0, w1]
    · simp [execs, exec, Config.write, a0, a1, w1]

def FIN : Block := Block.ite 21 (OUTB 1) (OUTB 0)

theorem FIN_noRand : FIN.NoRand := (OUTB_noRand 1).ite (OUTB_noRand 0)

theorem spec_FIN (ω : ℕ → Bool) :
    Spec ω FIN (fun _ => True)
      (fun c c' => outputOf c' = [if 0 < c.mem 21 then 1 else 0] ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + 30 + wordLen (c.mem 21)) := by
  refine (spec_ite (spec_OUTB ω 1 (Or.inr rfl)) (spec_OUTB ω 0 (Or.inl rfl))
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)).conseq (fun _ _ _ => trivial) ?_
  intro c c' _ _ _ h
  have a21 : adrLen 21 ≤ 6 := adrLen_le_6 (by norm_num)
  rcases h with ⟨hp, ho, hco, hcost⟩ | ⟨hp, c2, _, ⟨ho, hco, hcost⟩, rfl⟩
  · refine ⟨by rw [ho, if_pos hp], hco, ?_⟩
    simp only [Config.tick, testCost] at hcost; omega
  · refine ⟨by rw [outputOf_tick, ho, if_neg (not_lt.mpr hp)], hco, ?_⟩
    simp only [Config.tick, testCost] at hcost ⊢; omega

def BIG (AL AR : Program) : Block :=
  prep.seq ((loopB 13 4 (strA AL)).seq ((Block.straight s4Is).seq
    ((loopB 13 4 (strB AR)).seq FIN)))

theorem wl_emod_le {x : ℤ} {M : ℕ} (hM : 0 < M) : wordLen (x % (M : ℤ)) ≤ wordLen (M : ℤ) := by
  apply wordLen_mono
  have h1 := Int.emod_nonneg x (show (M : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < M by omega)
  omega

/-- Total cost bound of the main block. -/
def bigCost (L0 n a b G LoA WoA TnA LoB WoB TnB : ℕ) : ℕ :=
  (5000 * wordLen ((32 * L0 + 32 : ℕ) : ℤ) * wordLen ((32 * L0 + 32 : ℕ) : ℤ) * (L0 + 30) +
      PWAB a b) +
    (a * ((3000 * G * G * (n + 1 + LoA + WoA) + 5000 * G * TnA) + loopCost 13 4 a) +
      (adrLen 13 + 3)) + (100 + wordLen (b : ℤ)) +
    (b * ((3000 * G * G * (n + 1 + LoB + WoB) + 5000 * G * TnB) + loopCost 13 4 b) +
      (adrLen 13 + 3)) + (30 + G)

theorem spec_big (ω : ℕ → Bool) (AL AR : Program) (hQA : Deterministic AL)
    (hQB : Deterministic AR)
    (L0 n a b G LoA WoA TnA LoB WoB TnB : ℕ) (wA wB oA oB : ℕ → List ℤ) (c0 : Config)
    (hL : 2 ≤ L0) (hn : 1 ≤ n) (hab : (a + b) * n ≤ L0)
    (h0 : c0.mem 0 = L0) (h1 : c0.mem 1 = n) (h2 : c0.mem 2 = a) (h3 : c0.mem 3 = b)
    (hw : ∀ i, 4 ≤ i → wordLen (c0.mem i) ≤ 3) (hz : ∀ i, L0 < i → c0.mem i = 0)
    (hlenA : ∀ k < a, (wA k).length = n)
    (hoA : ∀ k < a, Outputs AL blankTape ((n : ℤ) :: wA k) (oA k))
    (hcA : ∀ k < a, CostWithin AL blankTape ((n : ℤ) :: wA k) TnA)
    (hLoA : ∀ k < a, (oA k).length ≤ LoA) (hWoA : ∀ k < a, wordsLen (oA k) ≤ WoA)
    (hGA : wordLen (((frameAddr (32 * L0 + 32) 0 (4 + a * n) +
      frameAddr (32 * L0 + 32) (3 + a) (n + 2 + LoA) : ℕ)) : ℤ) ≤ G)
    (hwsA : ∀ k < a, ∀ t (ht : t < (wA k).length), wordLen ((wA k)[t]) ≤ 3)
    (hlayA : ∀ k < a, ∀ t (ht : t < (wA k).length), c0.mem (4 + k * n + t) = (wA k)[t])
    (hlenB : ∀ k < b, (wB k).length = n)
    (hoB : ∀ k < b, Outputs AR blankTape ((n : ℤ) :: wB k) (oB k))
    (hcB : ∀ k < b, CostWithin AR blankTape ((n : ℤ) :: wB k) TnB)
    (hLoB : ∀ k < b, (oB k).length ≤ LoB) (hWoB : ∀ k < b, wordsLen (oB k) ≤ WoB)
    (hGB : wordLen (((frameAddr (32 * L0 + 32) 0 (4 + a * n + b * n) +
      frameAddr (32 * L0 + 32) (3 + a + b) (n + 2 + LoB) : ℕ)) : ℤ) ≤ G)
    (hwsB : ∀ k < b, ∀ t (ht : t < (wB k).length), wordLen ((wB k)[t]) ≤ 3)
    (hlayB : ∀ k < b, ∀ t (ht : t < (wB k).length),
      c0.mem (4 + a * n + k * n + t) = (wB k)[t])
    (hnG : wordLen ((n : ℤ) + 1) ≤ G) (hMG : wordLen ((a * b + 1 : ℕ) : ℤ) ≤ G) :
    Spec ω (BIG AL AR) (fun c => c = c0)
      (fun _ c' => outputOf c' = [if 0 < dotSum (fun v => tabSum oA a v % ((a * b + 1 : ℕ) : ℤ))
          oB b % ((a * b + 1 : ℕ) : ℤ) then 1 else 0] ∧
        c'.cost ≤ c0.cost + bigCost L0 n a b G LoA WoA TnA LoB WoB TnB) := by
  have ha : a ≤ L0 := le_trans (Nat.le_mul_of_pos_right _ hn) (le_trans
    (Nat.mul_le_mul_right n (Nat.le_add_right a b)) hab)
  have hP := spec_prep ω L0 n a b hL ha
  have hA := big_stA ω AL hQA L0 n a b G LoA WoA TnA wA wB oA c0 hL hn hab hlenA hoA hcA hLoA hWoA
    hGA hnG hMG hwsA hlayA (fun k hk t ht _ => hlayB k hk t ht) hlenB
  have hS := big_stS ω L0 n a b G LoA WoA TnA wB oA c0 hL
  have hB := big_stB ω AR hQB L0 n a b G LoA WoA TnA LoB WoB TnB wB oA oB c0 hL hn hab hlenB hoB
    hcB hLoB hWoB hGB hnG hMG hwsB
  have hF := spec_FIN ω
  refine (spec_seq (hP.conseq (pre' := fun c => c = c0) (fun c _ hc => by
      subst hc; exact ⟨h0, h1, h2, h3, hw, hz⟩) (fun _ _ _ _ _ h => h))
    (spec_seq hA (spec_seq hS (spec_seq hB hF (fun _ _ _ _ _ h => trivial))
      (fun _ _ _ _ _ h => h)) (fun _ _ _ _ _ h => h))
    (fun c c' _ _ hc h => by subst hc; exact ⟨h, by have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega⟩)).conseq
    (fun _ _ h => h) ?_
  intro c c' _ _ hc ⟨_, _, _, _, _, _, _, _, _, c4, _, hq4, ho, _, hcost⟩
  subst hc
  obtain ⟨r21, _, hc4⟩ := hq4
  refine ⟨by rw [ho, r21], ?_⟩
  have hwl : wordLen (c4.mem 21) ≤ G := by
    rw [r21]; exact le_trans (wl_emod_le (by positivity)) hMG
  unfold bigCost
  omega

end C33
end SubsetSumPartialMatch.SubsetSum

-- ===== part H =====
/-! C33 part H: the arithmetic of the circuit evaluation. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace C33

theorem ev_cc0 (x y : ℤ) (out : List ℤ) : ev (x :: y :: out) 0 = x := rfl
theorem ew_cc0 (x y : ℤ) (out : List ℤ) : ew (x :: y :: out) 0 = y := rfl
theorem ev_cc (x y : ℤ) (out : List ℤ) (i : ℕ) : ev (x :: y :: out) (i + 1) = ev out i := by
  simp [ev, show 2 * (i + 1) = 2 * i + 2 by ring]
theorem ew_cc (x y : ℤ) (out : List ℤ) (i : ℕ) : ew (x :: y :: out) (i + 1) = ew out i := by
  simp [ew, show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring]

theorem edgeWords_cons {M : Type} (name coef : M → ℤ) (e : M) (es : List M) :
    edgeWords name coef (e :: es) = name e :: coef e :: edgeWords name coef es := by
  simp [edgeWords]

theorem edgeWords_length {M : Type} (name coef : M → ℤ) (es : List M) :
    (edgeWords name coef es).length = 2 * es.length := by
  induction es with
  | nil => simp [edgeWords]
  | cons e es ih => rw [edgeWords_cons]; simp [ih]; ring

theorem edgeWords_half {M : Type} (name coef : M → ℤ) (es : List M) :
    (edgeWords name coef es).length / 2 = es.length := by
  rw [edgeWords_length]; omega

theorem coefPart_edge {M : Type} (name coef : M → ℤ) (es : List M) (v : ℤ) :
    coefPart (edgeWords name coef es) es.length v =
      (es.map fun e => if name e = v then coef e else 0).sum := by
  induction es with
  | nil => simp [coefPart]
  | cons e es ih =>
    rw [edgeWords_cons]
    simp only [coefPart, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finset.sum_range_succ', ← ih]
    simp only [ev_cc, ew_cc, ev_cc0, ew_cc0]; exact add_comm _ _

theorem dotPart_edge {M : Type} (T : ℤ → ℤ) (name coef : M → ℤ) (es : List M) :
    dotPart T (edgeWords name coef es) es.length = (es.map fun e => T (name e) * coef e).sum := by
  induction es with
  | nil => simp [dotPart]
  | cons e es ih =>
    rw [edgeWords_cons]
    simp only [dotPart, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finset.sum_range_succ', ← ih]
    simp only [ev_cc, ew_cc, ev_cc0, ew_cc0]; exact add_comm _ _

theorem enum_sum {X : Type} [Fintype X] (es : List X) (coef f : X → ℤ)
    (h : Enumerates es {e | coef e ≠ 0}) (hf : ∀ e, coef e = 0 → f e = 0) :
    (es.map f).sum = ∑ e, f e := by
  classical
  rw [← List.sum_toFinset f h.1]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => hf e ?_
  by_contra hne
  exact he (List.mem_toFinset.mpr ((h.2 e).mpr hne))

open Classical in
theorem pmEntry_eq {n : ℕ} (x : BinStr n) (y : QueryStr n) :
    pmEntry x y = if Matches x y then 1 else 0 := by
  unfold pmEntry Matches
  have hP : ∀ i, P1 (x i) (y i) = if (y i = none ∨ y i = some (x i)) then 1 else 0 := by
    intro i; unfold P1; rcases y i with _ | b
    · simp
    · by_cases h : x i = b
      · simp [h]
      · simp [h]; exact fun h' => h h'.symm
  simp only [hP]
  rw [Finset.prod_boole]
  · congr 1
    apply propext; constructor
    · intro h i hi; simp [specified] at hi
      rcases h i (Finset.mem_univ _) with h | h
      · exact absurd h hi
      · exact h
    · intro h i _
      by_cases hn : y i = none
      · exact Or.inl hn
      · exact Or.inr (h i (by simp [specified, hn]))

open Classical in
/-- The circuit identity: the program's accumulator equals the number of matching pairs mod `M`. -/
theorem circuit_identity {n : ℕ} (C : LinCircuit (BinStr n) (PMCol n (1 / 2)))
    (hC : C.Computes (pm n (1 / 2))) (name : C.Mid → ℤ) (hname : Function.Injective name)
    (a b M : ℕ) (xA : ℕ → BinStr n) (yB : ℕ → PMCol n (1 / 2))
    (esA esB : ℕ → List C.Mid) (oA oB : ℕ → List ℤ)
    (hesA : ∀ k < a, Enumerates (esA k) {e | C.L (xA k) e ≠ 0})
    (hoA : ∀ k < a, oA k = edgeWords name (fun e => C.L (xA k) e) (esA k))
    (hesB : ∀ k < b, Enumerates (esB k) {e | C.R e (yB k) ≠ 0})
    (hoB : ∀ k < b, oB k = edgeWords name (fun e => C.R e (yB k)) (esB k)) :
    dotSum (fun v => tabSum oA a v % (M : ℤ)) oB b % (M : ℤ) =
      (∑ k ∈ Finset.range a, ∑ k' ∈ Finset.range b,
        (if Matches (xA k) (yB k').1 then (1 : ℤ) else 0)) % (M : ℤ) := by
  classical
  have htab : ∀ v, tabSum oA a v =
      ∑ e, if name e = v then ∑ k ∈ Finset.range a, C.L (xA k) e else 0 := by
    intro v
    unfold tabSum
    rw [Finset.sum_congr rfl fun k hk => by
      rw [hoA k (Finset.mem_range.mp hk), edgeWords_half, coefPart_edge,
        enum_sum _ _ _ (hesA k (Finset.mem_range.mp hk)) (fun e he => by simp [he])]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  have htabn : ∀ e, tabSum oA a (name e) = ∑ k ∈ Finset.range a, C.L (xA k) e := by
    intro e; rw [htab]
    rw [Finset.sum_eq_single e (fun e' _ he' => by simp [hname.ne he']) (by simp)]
    simp
  have hdot : ∀ (T : ℤ → ℤ), dotSum T oB b =
      ∑ k' ∈ Finset.range b, ∑ e, T (name e) * C.R e (yB k') := by
    intro T; unfold dotSum
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hoB k (Finset.mem_range.mp hk), edgeWords_half, dotPart_edge,
      enum_sum _ _ _ (hesB k (Finset.mem_range.mp hk)) (fun e he => by simp [he])]
  have hpm : ∀ k k', ∑ e, C.L (xA k) e * C.R e (yB k') =
      if Matches (xA k) (yB k').1 then (1 : ℤ) else 0 := by
    intro k k'
    have := congrFun (congrFun hC (xA k)) (yB k')
    rw [Matrix.mul_apply] at this
    rw [this]; unfold pm; exact pmEntry_eq _ _
  have hInt : dotSum (fun v => tabSum oA a v) oB b = ∑ k ∈ Finset.range a,
      ∑ k' ∈ Finset.range b, (if Matches (xA k) (yB k').1 then (1 : ℤ) else 0) := by
    rw [hdot]; symm; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    simp only [htabn, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => (hpm k k').symm
  have hMod : dotSum (fun v => tabSum oA a v % (M : ℤ)) oB b % (M : ℤ) =
      dotSum (fun v => tabSum oA a v) oB b % (M : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff', hdot, hdot]
    push_cast
    simp only
  rw [hMod, hInt]

end C33
end SubsetSumPartialMatch.SubsetSum

-- ===== part I =====
/-! C33 part I: the whole program and its run on a partial-match input. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace C33

def TOP (AL AR : Program) : Block :=
  Block.ite 2 (Block.ite 3 (Block.ite 1 (BIG AL AR) (OUTB 1)) (OUTB 0)) (OUTB 0)

theorem BIG_noRand (AL AR : Program) : (BIG AL AR).NoRand :=
  prep_noRand.seq ((loopB_noRand (strA_noRand AL)).seq
    ((Block.noRand_straight (by simp [s4Is])).seq ((loopB_noRand (strB_noRand AR)).seq FIN_noRand)))

theorem TOP_noRand (AL AR : Program) : (TOP AL AR).NoRand :=
  (((BIG_noRand AL AR).ite (OUTB_noRand 1)).ite (OUTB_noRand 0)).ite (OUTB_noRand 0)

theorem spec_top (ω : ℕ → Bool) (AL AR : Program) (m : ℕ → ℤ) (v : ℤ) (X : ℕ)
    (hBIG : 0 < m 1 → 0 < m 2 → 0 < m 3 → ∀ c1 : Config, c1.mem = m →
      Spec ω (BIG AL AR) (fun c => c = c1) (fun _ c' => outputOf c' = [v] ∧ c'.cost ≤ c1.cost + X)) :
    Spec ω (TOP AL AR) (fun c => c.mem = m)
      (fun c c' => outputOf c' =
          [if 0 < m 2 then (if 0 < m 3 then (if 0 < m 1 then v else 1) else 0) else 0] ∧
        c'.cost ≤ c.cost + 100 + wordLen (m 2) +
          (if 0 < m 2 then wordLen (m 3) + wordLen (m 1) + X else 0)) := by
  have a1 : adrLen 1 ≤ 6 := adrLen_le_6 (by norm_num)
  have a2 : adrLen 2 ≤ 6 := adrLen_le_6 (by norm_num)
  have a3 : adrLen 3 ≤ 6 := adrLen_le_6 (by norm_num)
  have hB : Spec ω (BIG AL AR) (fun c => c.mem = m ∧ 0 < m 1 ∧ 0 < m 2 ∧ 0 < m 3)
      (fun c c' => outputOf c' = [v] ∧ c'.cost ≤ c.cost + X) :=
    Spec.of_forall fun c1 _ ⟨hm, h1, h2, h3⟩ =>
      (hBIG h1 h2 h3 c1 hm).conseq (fun c _ h => h) (fun c c' _ _ hc h => by subst hc; exact h)
  have h1 := spec_ite (r := 1) hB (spec_OUTB ω 1 (Or.inr rfl))
    (pre := fun c => c.mem = m ∧ 0 < m 2 ∧ 0 < m 3)
    (fun c _ ⟨hm, h2, h3⟩ hp => ⟨by simp [hm], by rw [← hm]; exact hp, h2, h3⟩)
    (fun _ _ _ _ => trivial)
  have h1' : Spec ω (Block.ite 1 (BIG AL AR) (OUTB 1)) (fun c => c.mem = m ∧ 0 < m 2 ∧ 0 < m 3)
      (fun c c' => outputOf c' = [if 0 < m 1 then v else 1] ∧
        c'.cost ≤ c.cost + 30 + wordLen (m 1) + X) := by
    refine h1.conseq (fun _ _ h => h) ?_
    intro c c' _ _ ⟨hm, _, _⟩ h
    rcases h with ⟨hp, ho, hc⟩ | ⟨hp, c2, _, ⟨ho, _, hc⟩, rfl⟩
    · rw [hm] at hp; refine ⟨by rw [ho, if_pos hp], ?_⟩
      simp only [Config.tick, testCost, hm] at hc; omega
    · rw [hm] at hp; refine ⟨by rw [outputOf_tick, ho, if_neg (not_lt.mpr hp)], ?_⟩
      simp only [Config.tick, testCost, hm] at hc ⊢; omega
  have h2 := spec_ite (r := 3) h1' (spec_OUTB ω 0 (Or.inl rfl))
    (pre := fun c => c.mem = m ∧ 0 < m 2)
    (fun c _ ⟨hm, h2⟩ hp => ⟨by simp [hm], h2, by rw [← hm]; exact hp⟩)
    (fun _ _ _ _ => trivial)
  have h2' : Spec ω (Block.ite 3 (Block.ite 1 (BIG AL AR) (OUTB 1)) (OUTB 0))
      (fun c => c.mem = m ∧ 0 < m 2)
      (fun c c' => outputOf c' = [if 0 < m 3 then (if 0 < m 1 then v else 1) else 0] ∧
        c'.cost ≤ c.cost + 60 + wordLen (m 3) + wordLen (m 1) + X) := by
    refine h2.conseq (fun _ _ h => h) ?_
    intro c c' _ _ ⟨hm, _⟩ h
    rcases h with ⟨hp, ho, hc⟩ | ⟨hp, c2, _, ⟨ho, _, hc⟩, rfl⟩
    · rw [hm] at hp; refine ⟨by rw [ho, if_pos hp], ?_⟩
      simp only [Config.tick, testCost, hm] at hc; omega
    · rw [hm] at hp; refine ⟨by rw [outputOf_tick, ho, if_neg (not_lt.mpr hp)], ?_⟩
      simp only [Config.tick, testCost, hm] at hc ⊢; omega
  have h3 := spec_ite (r := 2) h2' (spec_OUTB ω 0 (Or.inl rfl))
    (pre := fun c => c.mem = m)
    (fun c _ hm hp => ⟨by simp [hm], by rw [← hm]; exact hp⟩)
    (fun _ _ _ _ => trivial)
  refine h3.conseq (fun _ _ h => h) ?_
  intro c c' _ _ hm h
  rcases h with ⟨hp, ho, hc⟩ | ⟨hp, c2, _, ⟨ho, _, hc⟩, rfl⟩
  · rw [hm] at hp; refine ⟨by rw [ho, if_pos hp], ?_⟩
    simp only [Config.tick, testCost, hm] at hc; rw [if_pos hp]; omega
  · rw [hm] at hp; refine ⟨by rw [outputOf_tick, ho, if_neg (not_lt.mpr hp)], ?_⟩
    simp only [Config.tick, testCost, hm] at hc ⊢; rw [if_neg (not_lt.mpr hp)]; omega

theorem flatMap_length_eq {α : Type} (L : List α) (f : α → List ℤ) (n : ℕ)
    (hf : ∀ x ∈ L, (f x).length = n) : (L.flatMap f).length = L.length * n := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf x (by simp), ih (fun y hy => hf y (by simp [hy]))]; ring

theorem flatMap_getD {α : Type} (L : List α) (f : α → List ℤ) (n : ℕ)
    (hf : ∀ x ∈ L, (f x).length = n) (k t : ℕ) (hk : k < L.length) (ht : t < n) :
    (L.flatMap f).getD (k * n + t) 0 = (f L[k]).getD t 0 := by
  induction L generalizing k with
  | nil => simp at hk
  | cons x L ih =>
    have hx := hf x (by simp)
    simp only [List.flatMap_cons]
    rcases k with _ | k
    · simp only [zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by rw [hx]; nlinarith), hx,
        show (k + 1) * n + t - n = k * n + t by rw [Nat.add_mul]; omega]
      exact ih (fun y hy => hf y (by simp [hy])) k (by simpa using hk)

theorem binWords_length {n : ℕ} (x : BinStr n) : (binWords x).length = n := by simp [binWords]
theorem queryWords_length {n : ℕ} (y : QueryStr n) : (queryWords y).length = n := by
  simp [queryWords]

theorem binWords_mem {n : ℕ} (x : BinStr n) (w : ℤ) (h : w ∈ binWords x) : 0 ≤ w ∧ w ≤ 2 := by
  simp only [binWords, List.mem_ofFn] at h
  obtain ⟨i, rfl⟩ := h; split_ifs <;> norm_num

theorem queryWords_mem {n : ℕ} (y : QueryStr n) (w : ℤ) (h : w ∈ queryWords y) :
    0 ≤ w ∧ w ≤ 2 := by
  simp only [queryWords, List.mem_ofFn] at h
  obtain ⟨i, rfl⟩ := h; rcases y i with _ | _ | _ <;> norm_num

theorem wl_le3 {w : ℤ} (h : 0 ≤ w ∧ w ≤ 2) : wordLen w ≤ 3 := by
  obtain ⟨h1, h2⟩ := h
  interval_cases w <;> decide

theorem binWords_wl {n : ℕ} (x : BinStr n) : wordsLen (binWords x) ≤ 3 * n := by
  unfold wordsLen
  have : ∀ w ∈ (binWords x).map wordLen, w ≤ 3 := by
    intro w hw; simp only [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
    exact wl_le3 (binWords_mem x u hu)
  have := List.sum_le_card_nsmul _ 3 this
  simpa [binWords_length, mul_comm] using this

theorem queryWords_wl {n : ℕ} (y : QueryStr n) : wordsLen (queryWords y) ≤ 3 * n := by
  unfold wordsLen
  have : ∀ w ∈ (queryWords y).map wordLen, w ≤ 3 := by
    intro w hw; simp only [List.mem_map] at hw; obtain ⟨u, hu, rfl⟩ := hw
    exact wl_le3 (queryWords_mem y u hu)
  have := List.sum_le_card_nsmul _ 3 this
  simpa [queryWords_length, mul_comm] using this

/-- The memory of the initial configuration on a partial-match input. -/
theorem pm_input {n : ℕ} (A : List (BinStr n)) (B : List (QueryStr n)) :
    let m := initMem (pmWords A B)
    m 0 = ((3 + (A.length + B.length) * n : ℕ) : ℤ) ∧ m 1 = n ∧ m 2 = A.length ∧
      m 3 = B.length ∧ (∀ i, 4 ≤ i → wordLen (m i) ≤ 3) ∧
      (∀ i, 3 + (A.length + B.length) * n < i → m i = 0) ∧
      (∀ k (hk : k < A.length), ∀ t (ht : t < n),
        m (4 + k * n + t) = (binWords A[k]).getD t 0) ∧
      (∀ k (hk : k < B.length), ∀ t (ht : t < n),
        m (4 + A.length * n + k * n + t) = (queryWords B[k]).getD t 0) := by
  intro m
  have hA := flatMap_length_eq A binWords n (fun x _ => binWords_length x)
  have hB := flatMap_length_eq B queryWords n (fun x _ => queryWords_length x)
  have hrest : ∀ j, m (4 + j) = (A.flatMap binWords ++ B.flatMap queryWords).getD j 0 := by
    intro j; simp only [m, show 4 + j = (3 + j) + 1 by omega, initMem, pmWords]
    simp [show 3 + j = j + 1 + 1 + 1 by omega]
  refine ⟨?_, rfl, rfl, rfl, fun i hi => ?_, fun i hi => ?_, fun k hk t ht => ?_,
    fun k hk t ht => ?_⟩
  · simp only [m, initMem, pmWords, List.length_cons, List.length_append, hA, hB]; push_cast; ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = 4 + j := ⟨i - 4, by omega⟩
    rw [hrest]
    rw [List.getD_eq_getElem?_getD]
    rcases h : (A.flatMap binWords ++ B.flatMap queryWords)[j]? with _ | w
    · simp
    · simp only [Option.getD_some]
      have hw := List.mem_of_getElem? h
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hw; exact wl_le3 (binWords_mem x w hx)
      · obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hw; exact wl_le3 (queryWords_mem y w hy)
  · obtain ⟨j, rfl⟩ : ∃ j, i = 4 + j := ⟨i - 4, by omega⟩
    rw [hrest, List.getD_eq_default]
    simp only [List.length_append, hA, hB]; rw [Nat.add_mul] at hi; omega
  · rw [show 4 + k * n + t = 4 + (k * n + t) by ring, hrest,
      List.getD_append _ _ _ _ (by rw [hA]; have := Nat.mul_le_mul_right n hk; rw [Nat.succ_mul] at this; omega)]
    exact flatMap_getD A binWords n (fun x _ => binWords_length x) k t hk ht
  · rw [show 4 + A.length * n + k * n + t = 4 + (A.length * n + (k * n + t)) by ring, hrest,
      List.getD_append_right _ _ _ _ (by rw [hA]; omega), hA, Nat.add_sub_cancel_left]
    exact flatMap_getD B queryWords n (fun x _ => queryWords_length x) k t hk ht

theorem two_le_wl_of_ne {v : ℤ} (h : v ≠ 0) : 2 ≤ wordLen v := by
  unfold wordLen
  have : 0 < v.natAbs := Int.natAbs_pos.mpr h
  have := Nat.size_pos.mpr this
  omega

theorem edgeWords_wordsLen {M : Type} (name coef : M → ℤ) (es : List M)
    (hnz : ∀ e ∈ es, coef e ≠ 0) : 3 * es.length ≤ wordsLen (edgeWords name coef es) := by
  induction es with
  | nil => simp [edgeWords, wordsLen]
  | cons e es ih =>
    rw [edgeWords_cons]
    have h1 := one_le_wordLen (name e)
    have h2 := two_le_wl_of_ne (hnz e (by simp))
    have := ih (fun e' he' => hnz e' (by simp [he']))
    simp only [wordsLen, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    omega

theorem edge_out_bounds {M : Type} {ω : ℕ → Bool} (Q : Program) (inp : List ℤ)
    (name coef : M → ℤ) (es : List M) (hnz : ∀ e ∈ es, coef e ≠ 0) (T : ℝ) (Tn W : ℕ)
    (hT : T ≤ Tn) (hW : wordsLen inp ≤ W)
    (ho : Outputs Q ω inp (edgeWords name coef es)) (hc : CostWithin Q ω inp T) :
    (edgeWords name coef es).length ≤ 2 * (Tn + W) ∧
      wordsLen (edgeWords name coef es) ≤ 3 * (Tn + W) := by
  have h1 := wordsLen_output_le ho hc
  have h2 := edgeWords_wordsLen name coef es hnz
  rw [edgeWords_length] at h1 ⊢
  have h3 : (wordsLen (edgeWords name coef es) : ℝ) ≤ Tn + W + 2 * es.length := by
    have : (wordsLen inp : ℝ) ≤ W := by exact_mod_cast hW
    push_cast at h1; linarith
  have h4 : wordsLen (edgeWords name coef es) ≤ Tn + W + 2 * es.length := by exact_mod_cast h3
  constructor <;> omega

open Classical in
theorem count_facts (a b : ℕ) (p : ℕ → ℕ → Prop) :
    let S : ℤ := ∑ k ∈ Finset.range a, ∑ k' ∈ Finset.range b, if p k k' then (1 : ℤ) else 0
    S % ((a * b + 1 : ℕ) : ℤ) = S ∧ (0 < S ↔ ∃ k < a, ∃ k' < b, p k k') := by
  intro S
  have h0 : 0 ≤ S := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun k' _ => by
    split_ifs <;> norm_num
  have h1 : S ≤ a * b := by
    have : S ≤ ∑ k ∈ Finset.range a, ∑ k' ∈ Finset.range b, (1 : ℤ) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => by split_ifs <;> norm_num
    simpa using this
  refine ⟨Int.emod_eq_of_lt h0 (by push_cast; linarith), ⟨fun h => ?_, fun ⟨k, hk, k', hk', hp⟩ => ?_⟩⟩
  · by_contra hn
    push_neg at hn
    have : S = 0 := Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun k' hk' => by
      rw [if_neg (hn k (Finset.mem_range.mp hk) k' (Finset.mem_range.mp hk'))]
    omega
  · have e1 : (if p k k' then (1 : ℤ) else 0) ≤ ∑ k' ∈ Finset.range b, if p k k' then (1 : ℤ) else 0 :=
      Finset.single_le_sum (f := fun k' => if p k k' then (1 : ℤ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_range.mpr hk')
    have e2 : (∑ k' ∈ Finset.range b, if p k k' then (1 : ℤ) else 0) ≤ S :=
      Finset.single_le_sum (f := fun k => ∑ k' ∈ Finset.range b, if p k k' then (1 : ℤ) else 0)
        (fun j _ => Finset.sum_nonneg fun k' _ => by split_ifs <;> norm_num)
        (Finset.mem_range.mpr hk)
    rw [if_pos hp] at e1
    linarith

theorem pmcol_card {n : ℕ} (y : QueryStr n) (h : 2 * (specified y).card = n) :
    (specified y).card = ⌊(1 / 2 : ℝ) * n⌋₊ := by
  rw [show (1 / 2 : ℝ) * n = (n : ℝ) / ((2 : ℕ) : ℝ) by push_cast; ring, Nat.floor_div_eq_div]
  omega

def Wf (n : ℕ) : ℕ := wordLen (n : ℤ) + 3 * n

/-- The size hypotheses on `G`. -/
def GOK (n a b TnA TnB G : ℕ) : Prop :=
  wordLen (((frameAddr (32 * (3 + (a + b) * n) + 32) 0 (4 + a * n) +
      frameAddr (32 * (3 + (a + b) * n) + 32) (3 + a) (n + 2 + 2 * (TnA + Wf n)) : ℕ)) : ℤ) ≤ G ∧
    wordLen (((frameAddr (32 * (3 + (a + b) * n) + 32) 0 (4 + a * n + b * n) +
      frameAddr (32 * (3 + (a + b) * n) + 32) (3 + a + b) (n + 2 + 2 * (TnB + Wf n)) : ℕ)) : ℤ) ≤
      G ∧
    wordLen ((n : ℤ) + 1) ≤ G ∧ wordLen ((a * b + 1 : ℕ) : ℤ) ≤ G

def topCost (n a b TnA TnB G : ℕ) : ℕ :=
  100 + wordLen (a : ℤ) + (if 0 < a then wordLen (b : ℤ) + wordLen (n : ℤ) +
    bigCost (3 + (a + b) * n) n a b G (2 * (TnA + Wf n)) (3 * (TnA + Wf n)) TnA
      (2 * (TnB + Wf n)) (3 * (TnB + Wf n)) TnB else 0)

theorem inp_wl {n : ℕ} (ws : List ℤ) (h : wordsLen ws ≤ 3 * n) :
    wordsLen ((n : ℤ) :: ws) ≤ Wf n := by
  simp only [wordsLen, List.map_cons, List.sum_cons, Wf] at h ⊢; omega

open Classical in
theorem run_main {n : ℕ} (hn : 2 ≤ n) (C : LinCircuit (BinStr n) (PMCol n (1 / 2)))
    (hC : C.Computes (pm n (1 / 2))) (name : C.Mid → ℤ) (hname : Function.Injective name)
    (AL AR : Program) (hAL : Deterministic AL) (hAR : Deterministic AR) (TL TR : ℝ)
    (TnA TnB : ℕ) (hTA : TL ≤ TnA) (hTB : TR ≤ TnB)
    (hLx : ∀ x : BinStr n, ∃ es : List C.Mid, Enumerates es {e | C.L x e ≠ 0} ∧
      Outputs AL blankTape ((n : ℤ) :: binWords x) (edgeWords name (fun e => C.L x e) es) ∧
      CostWithin AL blankTape ((n : ℤ) :: binWords x) TL)
    (hRy : ∀ y : PMCol n (1 / 2), ∃ es : List C.Mid, Enumerates es {e | C.R e y ≠ 0} ∧
      Outputs AR blankTape ((n : ℤ) :: queryWords y.1) (edgeWords name (fun e => C.R e y) es) ∧
      CostWithin AR blankTape ((n : ℤ) :: queryWords y.1) TR)
    (A : List (BinStr n)) (B : List (QueryStr n)) (hB : ∀ y ∈ B, 2 * (specified y).card = n)
    (G : ℕ) (hG : GOK n A.length B.length TnA TnB G) :
    Outputs (TOP AL AR).toProgram blankTape (pmWords A B)
        (decisionWords (∃ x ∈ A, ∃ y ∈ B, Matches x y)) ∧
      CostWithin (TOP AL AR).toProgram blankTape (pmWords A B)
        (topCost n A.length B.length TnA TnB G) := by
  choose esL hesL hoL hcL using hLx
  choose esR hesR hoR hcR using hRy
  obtain ⟨m0, m1, m2, m3, mw, mz, mA, mB⟩ := pm_input A B
  obtain ⟨hGA, hGB, hnG, hMG⟩ := hG
  set a := A.length with ha_def
  set b := B.length with hb_def
  set m := initMem (pmWords A B) with hm_def
  set v : ℤ := if (∃ x ∈ A, ∃ y ∈ B, Matches x y) then 1 else 0 with hv
  set X := bigCost (3 + (a + b) * n) n a b G (2 * (TnA + Wf n)) (3 * (TnA + Wf n)) TnA
      (2 * (TnB + Wf n)) (3 * (TnB + Wf n)) TnB with hX
  have hBIG : 0 < m 1 → 0 < m 2 → 0 < m 3 → ∀ c1 : Config, c1.mem = m →
      Spec blankTape (BIG AL AR) (fun c => c = c1)
        (fun _ c' => outputOf c' = [v] ∧ c'.cost ≤ c1.cost + X) := by
    intro _ h2 h3 c1 hc1
    rw [m2] at h2; rw [m3] at h3
    have hb0 : 0 < b := by exact_mod_cast h3
    let xA : ℕ → BinStr n := fun k => A.getD k (fun _ => false)
    let yB : ℕ → PMCol n (1 / 2) := fun k =>
      if h : k < b then ⟨B[k], pmcol_card _ (hB _ (List.getElem_mem h))⟩
      else ⟨B[0], pmcol_card _ (hB _ (List.getElem_mem hb0))⟩
    have hxA : ∀ k (hk : k < a), xA k = A[k] := fun k hk => by
      simp only [xA]; rw [List.getD_eq_getElem]
    have hyB : ∀ k (hk : k < b), (yB k).1 = B[k] := fun k hk => by
      simp only [yB, dif_pos hk]
    let oA : ℕ → List ℤ := fun k => edgeWords name (fun e => C.L (xA k) e) (esL (xA k))
    let oB : ℕ → List ℤ := fun k => edgeWords name (fun e => C.R e (yB k)) (esR (yB k))
    have hbndA : ∀ k, (oA k).length ≤ 2 * (TnA + Wf n) ∧ wordsLen (oA k) ≤ 3 * (TnA + Wf n) :=
      fun k => edge_out_bounds AL _ name _ (esL (xA k)) (fun e he => ((hesL (xA k)).2 e).mp he)
        TL TnA (Wf n) hTA (inp_wl _ (binWords_wl _)) (hoL _) (hcL _)
    have hbndB : ∀ k, (oB k).length ≤ 2 * (TnB + Wf n) ∧ wordsLen (oB k) ≤ 3 * (TnB + Wf n) :=
      fun k => edge_out_bounds AR _ name _ (esR (yB k)) (fun e he => ((hesR (yB k)).2 e).mp he)
        TR TnB (Wf n) hTB (inp_wl _ (queryWords_wl _)) (hoR _) (hcR _)
    have hsp := spec_big blankTape AL AR hAL hAR (3 + (a + b) * n) n a b G (2 * (TnA + Wf n))
      (3 * (TnA + Wf n)) TnA (2 * (TnB + Wf n)) (3 * (TnB + Wf n)) TnB
      (fun k => binWords (xA k)) (fun k => queryWords (yB k).1) oA oB c1 (by omega) (by omega)
      (by omega) (by rw [hc1, m0]) (by rw [hc1, m1]) (by rw [hc1, m2]) (by rw [hc1, m3])
      (fun i hi => by rw [hc1]; exact mw i hi) (fun i hi => by rw [hc1]; exact mz i hi)
      (fun k _ => binWords_length _) (fun k _ => hoL _)
      (fun k _ => (hcL _).mono hTA) (fun k _ => (hbndA k).1) (fun k _ => (hbndA k).2) hGA
      (fun k _ t ht => wl_le3 (binWords_mem _ _ (List.getElem_mem ht)))
      (fun k hk t ht => by
        rw [hc1, mA k hk t (by simpa [binWords_length] using ht), ← hxA k hk,
          List.getD_eq_getElem])
      (fun k _ => queryWords_length _) (fun k _ => hoR _)
      (fun k _ => (hcR _).mono hTB) (fun k _ => (hbndB k).1) (fun k _ => (hbndB k).2) hGB
      (fun k _ t ht => wl_le3 (queryWords_mem _ _ (List.getElem_mem ht)))
      (fun k hk t ht => by
        rw [hc1, mB k hk t (by simpa [queryWords_length] using ht), ← hyB k hk,
          List.getD_eq_getElem])
      hnG hMG
    refine hsp.conseq (fun _ _ h => h) ?_
    intro c c' _ _ _ ⟨ho, hc⟩
    refine ⟨?_, hc⟩
    rw [ho, circuit_identity C hC name hname a b (a * b + 1) xA yB (fun k => esL (xA k))
      (fun k => esR (yB k)) oA oB (fun k _ => hesL _) (fun k _ => rfl) (fun k _ => hesR _)
      (fun k _ => rfl)]
    obtain ⟨e1, e2⟩ := count_facts a b (fun k k' => Matches (xA k) (yB k').1)
    rw [e1, hv]
    congr 2
    apply propext
    rw [e2]
    constructor
    · rintro ⟨k, hk, k', hk', hM⟩
      exact ⟨A[k], List.getElem_mem hk, B[k'], List.getElem_mem hk', by
        rw [← hxA k hk, ← hyB k' hk']; exact hM⟩
    · rintro ⟨x, hx, y, hy, hM⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.mp hy
      exact ⟨k, hk, k', hk', by rw [hxA k hk, hyB k' hk']; exact hM⟩
  obtain ⟨c', _, ⟨ho, hc⟩, hO, hCW⟩ :=
    spec_toProgram (spec_top blankTape AL AR m v X hBIG) (pmWords A B) rfl
  refine ⟨?_, hCW.mono ?_⟩
  · rw [ho] at hO
    convert hO using 1
    unfold decisionWords
    rw [m1, m2, m3]
    have hn0 : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [if_pos hn0]
    by_cases hA0 : 0 < a
    · by_cases hB0 : 0 < b
      · have : (0 : ℤ) < a := by exact_mod_cast hA0
        have : (0 : ℤ) < b := by exact_mod_cast hB0
        simp only [if_pos ‹(0 : ℤ) < a›, if_pos ‹(0 : ℤ) < b›, hv]
        congr
      · have hb : B = [] := List.eq_nil_of_length_eq_zero (by omega)
        have : ¬ (0 : ℤ) < b := by exact_mod_cast hB0
        simp [hb]
        intro _ h; omega
    · have hA : A = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hA]
      intro h; omega
  · have h0 : (initConfig (pmWords A B)).cost = 0 := rfl
    rw [h0, m2, m3, m1] at hc
    unfold topCost
    by_cases hA0 : 0 < a
    · have : (0 : ℤ) < a := by exact_mod_cast hA0
      rw [if_pos this] at hc; rw [if_pos hA0]
      exact_mod_cast (by omega : c'.cost ≤ _)
    · have : ¬ (0 : ℤ) < a := by exact_mod_cast hA0
      rw [if_neg this] at hc; rw [if_neg hA0]
      exact_mod_cast (by omega : c'.cost ≤ _)

open Classical in
theorem run_zero (AL AR : Program) (A : List (BinStr 0)) (B : List (QueryStr 0)) :
    Outputs (TOP AL AR).toProgram blankTape (pmWords A B)
      (decisionWords (∃ x ∈ A, ∃ y ∈ B, Matches x y)) := by
  obtain ⟨m0, m1, m2, m3, mw, mz, mA, mB⟩ := pm_input A B
  obtain ⟨c', _, ⟨ho, _⟩, hO, _⟩ :=
    spec_toProgram (spec_top blankTape AL AR (initMem (pmWords A B)) 0 0
      (fun h1 => by rw [m1] at h1; simp at h1)) (pmWords A B) rfl
  rw [ho] at hO
  convert hO using 1
  unfold decisionWords
  rw [m1, m2, m3]
  have hM : ∀ (x : BinStr 0) (y : QueryStr 0), Matches x y := fun x y i => Fin.elim0 i
  by_cases hA0 : 0 < A.length
  · by_cases hB0 : 0 < B.length
    · have h1 : (0 : ℤ) < A.length := by exact_mod_cast hA0
      have h2 : (0 : ℤ) < B.length := by exact_mod_cast hB0
      rw [if_pos h1, if_pos h2]
      rw [if_pos ⟨A[0], List.getElem_mem hA0, B[0], List.getElem_mem hB0, hM _ _⟩]
      simp
    · have hb : B = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hb]
  · have hA : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hA]

end C33
end SubsetSumPartialMatch.SubsetSum

-- ===== part J =====
/-! C33 part J: cost asymptotics. -/

namespace SubsetSumPartialMatch.SubsetSum
namespace C33

theorem inner_le (n T G g wa W : ℕ) (hG : G = g * (n + 1)) (hg : 1 ≤ g) (hwa : wa ≤ G)
    (hW : W ≤ 4 * (n + 1)) (a13 a4 : ℕ) (h13 : a13 ≤ 6) (h4 : a4 ≤ 6) :
    3000 * G * G * (n + 1 + 2 * (T + W) + 3 * (T + W)) + 5000 * G * T +
      (3 * (a13 + a4 + wa) + 5) ≤ 68044 * (g * g * (n + 1) ^ 3) * (T + 1) := by
  subst hG
  set U := n + 1 with hU
  have hU1 : 1 ≤ U := by omega
  have e1 : U + 2 * (T + W) + 3 * (T + W) ≤ 21 * U * (T + 1) := by nlinarith
  have hP : g * g * U ^ 3 = g * U * (g * U) * U := by ring
  have e2 : 3000 * (g * U) * (g * U) * (U + 2 * (T + W) + 3 * (T + W)) ≤
      63000 * (g * g * U ^ 3) * (T + 1) := by
    rw [hP]
    have := Nat.mul_le_mul_left (3000 * (g * U) * (g * U)) e1
    nlinarith
  have hgU : g * U ≤ g * g * U ^ 3 := by
    have : 1 ≤ g * U ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc g * U = g * U * 1 := by ring
      _ ≤ g * U * (g * U ^ 2) := Nat.mul_le_mul_left _ this
      _ = g * g * U ^ 3 := by ring
  have e3 : 5000 * (g * U) * T ≤ 5000 * (g * g * U ^ 3) * (T + 1) := by
    have := Nat.mul_le_mul hgU (Nat.le_succ T); nlinarith
  have e4 : 3 * (a13 + a4 + wa) + 5 ≤ 44 * (g * g * U ^ 3) * (T + 1) := by
    have : 1 ≤ g * g * U ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have := Nat.mul_le_mul_left (44 * (g * g * U ^ 3)) (show 1 ≤ T + 1 by omega)
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
theorem topCost_le (n a b TnA TnB g : ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g) (ha : 1 ≤ a)
    (hD : wordLen (((32 * (3 + (a + b) * n) + 32 : ℕ)) : ℤ) ≤ g * (n + 1))
    (hwa : wordLen (a : ℤ) ≤ g * (n + 1)) (hwb : wordLen (b : ℤ) ≤ g * (n + 1))
    (hwn : wordLen (n : ℤ) ≤ n + 1) :
    topCost n a b TnA TnB (g * (n + 1)) ≤
      1000000 * (g * g * (n + 1) ^ 3) * (a * (TnA + 1) + b * (TnB + 1)) := by
  unfold topCost bigCost PWAB loopCost
  rw [if_pos (by omega)]
  have a13 := adrLen_le_6 (d := 13) (by norm_num)
  have a4 := adrLen_le_6 (d := 4) (by norm_num)
  have hW : Wf n ≤ 4 * (n + 1) := by unfold Wf; omega
  have iA := inner_le n TnA (g * (n + 1)) g _ (Wf n) rfl hg hwa hW _ _ a13 a4
  have iB := inner_le n TnB (g * (n + 1)) g _ (Wf n) rfl hg hwb hW _ _ a13 a4
  generalize wordLen (((32 * (3 + (a + b) * n) + 32 : ℕ)) : ℤ) = D at *
  generalize wordLen (a : ℤ) = wa at *
  generalize wordLen (b : ℤ) = wb at *
  generalize wordLen (n : ℤ) = wn at *
  generalize adrLen 13 = d13 at *
  generalize adrLen 4 = d4 at *
  generalize Wf n = W at *
  set U := n + 1 with hU
  set P := g * g * U ^ 3 with hP
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hgU : g * U ≤ P := by
    have : 1 ≤ g * U ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc g * U = g * U * 1 := by ring
      _ ≤ g * U * (g * U ^ 2) := Nat.mul_le_mul_left _ this
      _ = P := by ring
  have hGG : g * U * (g * U) * U = P := by rw [hP]; ring
  have t1 : 5000 * D * D * (3 + (a + b) * n + 30) ≤ 170000 * P * (a + b) := by
    have h1 : D * D ≤ g * U * (g * U) := Nat.mul_le_mul hD hD
    have h2 : 3 + (a + b) * n + 30 ≤ 34 * U * (a + b) := by nlinarith
    have := Nat.mul_le_mul h1 h2
    nlinarith
  have t2 : wa * wb + 2 * (wa + wb) ≤ 5 * P * a := by
    have h1 : wa * wb ≤ g * U * (g * U) := Nat.mul_le_mul hwa hwb
    have h2 : g * U * (g * U) ≤ P := by nlinarith
    nlinarith
  have tA : a * (3000 * (g * U) * (g * U) * (U + 2 * (TnA + W) + 3 * (TnA + W)) +
      5000 * (g * U) * TnA + (3 * (d13 + d4 + wa) + 5)) ≤ a * (68044 * P * (TnA + 1)) :=
    Nat.mul_le_mul_left _ iA
  have tB : b * (3000 * (g * U) * (g * U) * (U + 2 * (TnB + W) + 3 * (TnB + W)) +
      5000 * (g * U) * TnB + (3 * (d13 + d4 + wb) + 5)) ≤ b * (68044 * P * (TnB + 1)) :=
    Nat.mul_le_mul_left _ iB
  have hPa : P ≤ P * a := Nat.le_mul_of_pos_right _ ha
  have hab1 : a ≤ a * (TnA + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hab2 : b ≤ b * (TnB + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : a * (68044 * P * (TnA + 1)) = 68044 * P * (a * (TnA + 1)) := by ring
  have e2 : b * (68044 * P * (TnB + 1)) = 68044 * P * (b * (TnB + 1)) := by ring
  have e3 : 1000000 * P * (a * (TnA + 1) + b * (TnB + 1)) =
      1000000 * (P * (a * (TnA + 1))) + 1000000 * (P * (b * (TnB + 1))) := by ring
  have f1 : P * a ≤ P * (a * (TnA + 1)) := Nat.mul_le_mul_left _ hab1
  have f2 : P * b ≤ P * (b * (TnB + 1)) := Nat.mul_le_mul_left _ hab2
  have e4 : 170000 * P * (a + b) = 170000 * (P * a) + 170000 * (P * b) := by ring
  have e5 : 5 * P * a = 5 * (P * a) := by ring
  have e6 : 68044 * P * (a * (TnA + 1)) = 68044 * (P * (a * (TnA + 1))) := by ring
  have e7 : 68044 * P * (b * (TnB + 1)) = 68044 * (P * (b * (TnB + 1))) := by ring
  have hUg : U ≤ g * U := Nat.le_mul_of_pos_left _ hg
  have hPa' : P ≤ P * a := hPa
  rw [e3]
  omega

theorem wl_le_pow (x m : ℕ) (h : x ≤ 5000 * (2 ^ m) ^ 4) : wordLen (x : ℤ) ≤ 4 * m + 14 := by
  have : (x : ℤ).natAbs < 2 ^ (4 * m + 13) := by
    rw [Int.natAbs_natCast, pow_add, pow_mul']
    have : (5000 : ℕ) < 2 ^ 13 := by norm_num
    have hp : 0 < (2 ^ m) ^ 4 := by positivity
    calc x ≤ 5000 * (2 ^ m) ^ 4 := h
      _ < 2 ^ 13 * (2 ^ m) ^ 4 := Nat.mul_lt_mul_of_pos_right this hp
      _ = (2 ^ m) ^ 4 * 2 ^ 13 := by ring
  have := wordLen_le_of_lt_two_pow this
  omega

theorem wl_nat_le_succ (n : ℕ) : wordLen (n : ℤ) ≤ n + 1 := by
  have : (n : ℤ).natAbs < 2 ^ n := by rw [Int.natAbs_natCast]; exact Nat.lt_two_pow_self
  exact wordLen_le_of_lt_two_pow this

theorem size_bounds (n a b TnA TnB E : ℕ) (hn : 1 ≤ n)
    (ha : a ≤ 2 ^ (E * (n + 1))) (hb : b ≤ 2 ^ (E * (n + 1)))
    (hTA : TnA ≤ 2 ^ (E * (n + 1))) (hTB : TnB ≤ 2 ^ (E * (n + 1)))
    (hU : n + 1 ≤ 2 ^ (E * (n + 1))) :
    GOK n a b TnA TnB ((4 * E + 14) * (n + 1)) ∧
      wordLen (((32 * (3 + (a + b) * n) + 32 : ℕ)) : ℤ) ≤ (4 * E + 14) * (n + 1) ∧
      wordLen (a : ℤ) ≤ (4 * E + 14) * (n + 1) ∧ wordLen (b : ℤ) ≤ (4 * E + 14) * (n + 1) := by
  have hm : 4 * (E * (n + 1)) + 14 ≤ (4 * E + 14) * (n + 1) := by nlinarith
  have hW : Wf n ≤ 4 * 2 ^ (E * (n + 1)) := by
    unfold Wf; have := wl_nat_le_succ n; omega
  generalize hZ : 2 ^ (E * (n + 1)) = Z at *
  have key : ∀ x, x ≤ 5000 * Z ^ 4 → wordLen (x : ℤ) ≤ (4 * E + 14) * (n + 1) := by
    intro x hx; rw [← hZ] at hx; have := wl_le_pow x _ hx; omega
  have hZ1 : 1 ≤ Z := by omega
  have hn' : n ≤ Z := by omega
  have han : a * n ≤ Z * Z := Nat.mul_le_mul ha hn'
  have hbn : b * n ≤ Z * Z := Nat.mul_le_mul hb hn'
  have hZ2 : Z ≤ Z * Z := Nat.le_mul_of_pos_left _ hZ1
  have hZ3 : Z * Z ≤ Z * Z * Z := Nat.le_mul_of_pos_right _ hZ1
  have hZ4 : Z * Z * Z ≤ Z * Z * Z * Z := Nat.le_mul_of_pos_right _ hZ1
  have hZ4' : Z ^ 4 = Z * Z * Z * Z := by ring
  have hK : 32 * (3 + (a + b) * n) + 32 ≤ 192 * (Z * Z) := by rw [Nat.add_mul]; omega
  have hK' : 32 * (3 + (a + b) * n) + 32 ≤ 5000 * Z ^ 4 := by omega
  refine ⟨⟨key _ ?_, key _ ?_, ?_, key _ ?_⟩, key _ hK', key _ (by omega), key _ (by omega)⟩
  · unfold frameAddr
    generalize 32 * (3 + (a + b) * n) + 32 = K at hK hK'
    have h1 : (4 + a * n + 1) * K ≤ (6 * (Z * Z)) * (192 * (Z * Z)) :=
      Nat.mul_le_mul (by omega) hK
    have h2 : (n + 2 + 2 * (TnA + Wf n) + 1) * K ≤ (14 * Z) * (192 * (Z * Z)) :=
      Nat.mul_le_mul (by omega) hK
    have e1 : (6 * (Z * Z)) * (192 * (Z * Z)) = 1152 * (Z * Z * Z * Z) := by ring
    have e2 : (14 * Z) * (192 * (Z * Z)) = 2688 * (Z * Z * Z) := by ring
    omega
  · unfold frameAddr
    generalize 32 * (3 + (a + b) * n) + 32 = K at hK hK'
    have h1 : (4 + a * n + b * n + 1) * K ≤ (7 * (Z * Z)) * (192 * (Z * Z)) :=
      Nat.mul_le_mul (by omega) hK
    have h2 : (n + 2 + 2 * (TnB + Wf n) + 1) * K ≤ (14 * Z) * (192 * (Z * Z)) :=
      Nat.mul_le_mul (by omega) hK
    have e1 : (7 * (Z * Z)) * (192 * (Z * Z)) = 1344 * (Z * Z * Z * Z) := by ring
    have e2 : (14 * Z) * (192 * (Z * Z)) = 2688 * (Z * Z * Z) := by ring
    omega
  · have := key (n + 1) (by omega); push_cast at this; exact this
  · have : a * b ≤ Z * Z := Nat.mul_le_mul ha hb
    omega

theorem poly_le_exp (δ : ℝ) (hδ : 0 < δ) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ 3 ≤ K' * (2 : ℝ) ^ (δ * n) := by
  set q := δ * Real.log 2 with hq
  have hq0 : 0 < q := mul_pos hδ (Real.log_pos (by norm_num))
  refine ⟨48 / q ^ 3 + 1, by positivity, fun n => ?_⟩
  have h2 : (2 : ℝ) ^ (δ * n) = Real.exp (q * n) := by
    rw [Real.rpow_def_of_pos (by norm_num), hq]; ring_nf
  rw [h2]
  have hE : 1 ≤ Real.exp (q * n) := Real.one_le_exp (by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, one_pow, mul_zero, Real.exp_zero, mul_one]
    have : 0 ≤ 48 / q ^ 3 := by positivity
    linarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp := Real.pow_div_factorial_le_exp (x := q * n) (by positivity) 3
    norm_num [Nat.factorial] at hexp
    have h8 : ((n : ℝ) + 1) ^ 3 ≤ 8 * (n : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
        (show (n : ℝ) + 1 ≤ 2 * n by linarith) 3
      calc ((n : ℝ) + 1) ^ 3 ≤ (2 * n) ^ 3 := this
        _ = 8 * (n : ℝ) ^ 3 := by ring
    have hq3 : 0 < q ^ 3 := by positivity
    have key : 8 * (n : ℝ) ^ 3 ≤ 48 / q ^ 3 * Real.exp (q * n) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq3]
      have : (q * n) ^ 3 = q ^ 3 * (n : ℝ) ^ 3 := by ring
      nlinarith
    nlinarith

theorem ceil_bound (c x : ℝ) (hc : 0 < c) (hx : 0 ≤ x) :
    ((⌈c * (2 : ℝ) ^ x⌉₊ : ℕ) : ℝ) + 1 ≤ (c + 2) * (2 : ℝ) ^ x := by
  have h1 : (1 : ℝ) ≤ 2 ^ x := Real.one_le_rpow (by norm_num) hx
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ c * (2 : ℝ) ^ x by positivity)
  nlinarith

theorem ceil_le_pow (c x : ℝ) (n s p : ℕ) (hc : 0 < c) (hcs : c ≤ s) (hx : x ≤ p) (hx0 : 0 ≤ x) :
    ⌈c * (2 : ℝ) ^ (x * n)⌉₊ ≤ 2 ^ ((s + p + 2) * (n + 1)) := by
  have h1 : (2 : ℝ) ^ (x * n) ≤ (2 : ℝ) ^ ((p : ℝ) * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hx (by positivity))
  have h2 : (2 : ℝ) ^ ((p : ℝ) * n) = ((2 ^ (p * n) : ℕ) : ℝ) := by
    rw [mul_comm, Real.rpow_mul (by norm_num)]; push_cast
    rw [Real.rpow_natCast, ← Real.rpow_natCast, mul_comm]; simp [Real.rpow_natCast, ← pow_mul]
  have h3 : (s : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h4 : c * (2 : ℝ) ^ (x * n) ≤ ((2 ^ s * 2 ^ (p * n) : ℕ) : ℝ) := by
    push_cast
    rw [h2] at h1; push_cast at h1 h3
    exact mul_le_mul (hcs.trans h3) h1 (by positivity) (by positivity)
  have h5 := Nat.ceil_le.mpr h4
  calc ⌈c * (2 : ℝ) ^ (x * n)⌉₊ ≤ 2 ^ s * 2 ^ (p * n) := h5
    _ = 2 ^ (s + p * n) := by rw [pow_add]
    _ ≤ 2 ^ ((s + p + 2) * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end C33
end SubsetSumPartialMatch.SubsetSum

-- ===== part K =====
open SubsetSumPartialMatch.SubsetSum SubsetSumPartialMatch.SubsetSum.C33

theorem solution {l r : ℝ} (hK : (l, r) ∈ K (1 / 2)) : AdmissiblePair l r := by
  have hK0 := hK
  obtain ⟨hl, hr, -⟩ := hK0
  refine ⟨hl, hr, fun ε hε => ?_⟩
  obtain ⟨C, name, AL, AR, c, hAL, hAR, hc, hsp⟩ := uniform_edge_listing hK (half_pos hε)
  obtain ⟨K', hK'0, hpoly⟩ := poly_le_exp (ε / 2) (half_pos hε)
  set s := ⌈c⌉₊ with hs
  set p := ⌈l + r + ε⌉₊ with hp
  set E := s + p + 2 with hE
  set g := 4 * E + 14 with hg
  refine ⟨(TOP AL AR).toProgram, (TOP_noRand AL AR).toProgram,
    101 + 1000000 * ((g : ℝ) * g) * K' * (c + 2), 2, by positivity, ?_⟩
  intro n hn A B hAnd hBnd hBs
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact ⟨run_zero AL AR A B, fun h => absurd h (by norm_num)⟩
  have hn2 : 2 ≤ n := by
    obtain ⟨k, hk⟩ := hn; omega
  obtain ⟨hCn, hinj, hLx, hRy⟩ := hsp n hn2 hn
  set a := A.length with ha
  set b := B.length with hb
  set TnA := ⌈c * (2 : ℝ) ^ ((l + ε / 2) * n)⌉₊ with hTA
  set TnB := ⌈c * (2 : ℝ) ^ ((r + ε / 2) * n)⌉₊ with hTB
  have hcs : c ≤ (s : ℝ) := Nat.le_ceil c
  have hlp : l + ε / 2 ≤ (p : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
  have hrp : r + ε / 2 ≤ (p : ℝ) := le_trans (by linarith) (Nat.le_ceil _)
  have bA : TnA ≤ 2 ^ (E * (n + 1)) := ceil_le_pow c _ n s p hc hcs hlp (by linarith)
  have bB : TnB ≤ 2 ^ (E * (n + 1)) := ceil_le_pow c _ n s p hc hcs hrp (by linarith)
  have hZ : 2 ^ (2 * n) ≤ 2 ^ (E * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have ba : a ≤ 2 ^ (E * (n + 1)) := by
    have := hAnd.length_le_card; simp at this
    exact this.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hZ)
  have bb : b ≤ 2 ^ (E * (n + 1)) := by
    have := hBnd.length_le_card; simp at this
    refine this.trans (le_trans ?_ hZ)
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have bU : n + 1 ≤ 2 ^ (E * (n + 1)) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  obtain ⟨hGOK, hD, hwa, hwb⟩ := size_bounds n a b TnA TnB E (by omega) ba bb bA bB bU
  obtain ⟨hO, hCW⟩ := run_main hn2 (C n) hCn (name n) hinj AL AR hAL hAR _ _ TnA TnB
    (Nat.le_ceil _) (Nat.le_ceil _) hLx hRy A B hBs _ hGOK
  refine ⟨hO, fun _ => hCW.mono ?_⟩
  have hP1 : (0 : ℝ) ≤ 2 ^ ((l + ε) * n) := by positivity
  have hP2 : (0 : ℝ) ≤ 2 ^ ((r + ε) * n) := by positivity
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · have : topCost n a b TnA TnB ((4 * E + 14) * (n + 1)) = 101 := by
      unfold topCost; rw [if_neg (by omega), ha0]; decide
    rw [this]
    have : (0 : ℝ) ≤ 1000000 * ((g : ℝ) * g) * K' * (c + 2) := by positivity
    have : (0 : ℝ) ≤ 2 ^ ((l + ε) * n) * a + 2 ^ ((r + ε) * n) * b := by positivity
    push_cast
    nlinarith
  · have hT := topCost_le n a b TnA TnB g (by omega) (by omega) ha0 hD hwa hwb (wl_nat_le_succ n)
    have hT' : (topCost n a b TnA TnB (g * (n + 1)) : ℝ) ≤
        1000000 * ((g : ℝ) * g * ((n : ℝ) + 1) ^ 3) * (a * ((TnA : ℝ) + 1) + b * ((TnB : ℝ) + 1)) := by
      exact_mod_cast hT
    have cA := ceil_bound c ((l + ε / 2) * n) hc (by positivity)
    have cB := ceil_bound c ((r + ε / 2) * n) hc (by positivity)
    have hpn := hpoly n
    have eA : (2 : ℝ) ^ (ε / 2 * n) * 2 ^ ((l + ε / 2) * n) = 2 ^ ((l + ε) * n) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have eB : (2 : ℝ) ^ (ε / 2 * n) * 2 ^ ((r + ε / 2) * n) = 2 ^ ((r + ε) * n) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    rw [show g * (n + 1) = (4 * E + 14) * (n + 1) from rfl] at hT'
    -- combine
    have hg0 : (0 : ℝ) ≤ (g : ℝ) * g := by positivity
    have ha' : (0 : ℝ) ≤ a := by positivity
    have hb' : (0 : ℝ) ≤ b := by positivity
    have hX : a * ((TnA : ℝ) + 1) + b * ((TnB : ℝ) + 1) ≤
        a * ((c + 2) * 2 ^ ((l + ε / 2) * n)) + b * ((c + 2) * 2 ^ ((r + ε / 2) * n)) := by
      have := mul_le_mul_of_nonneg_left cA ha'
      have := mul_le_mul_of_nonneg_left cB hb'
      linarith
    have hX0 : (0 : ℝ) ≤ a * ((TnA : ℝ) + 1) + b * ((TnB : ℝ) + 1) := by positivity
    have step1 : (topCost n a b TnA TnB ((4 * E + 14) * (n + 1)) : ℝ) ≤
        1000000 * ((g : ℝ) * g) * (K' * 2 ^ (ε / 2 * n)) *
          (a * ((c + 2) * 2 ^ ((l + ε / 2) * n)) + b * ((c + 2) * 2 ^ ((r + ε / 2) * n))) := by
      refine hT'.trans ?_
      have h1 : 1000000 * ((g : ℝ) * g * ((n : ℝ) + 1) ^ 3) ≤
          1000000 * ((g : ℝ) * g) * (K' * 2 ^ (ε / 2 * n)) := by
        rw [mul_assoc (1000000 : ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpn hg0) (by norm_num)
      exact mul_le_mul h1 hX hX0 (by positivity)
    have step2 : 1000000 * ((g : ℝ) * g) * (K' * 2 ^ (ε / 2 * n)) *
          (a * ((c + 2) * 2 ^ ((l + ε / 2) * n)) + b * ((c + 2) * 2 ^ ((r + ε / 2) * n))) =
        1000000 * ((g : ℝ) * g) * K' * (c + 2) *
          (2 ^ ((l + ε) * n) * a + 2 ^ ((r + ε) * n) * b) := by
      rw [← eA, ← eB]; ring
    rw [step2] at step1
    refine step1.trans ?_
    have : (0 : ℝ) ≤ 1000000 * ((g : ℝ) * g) * K' * (c + 2) := by positivity
    nlinarith
