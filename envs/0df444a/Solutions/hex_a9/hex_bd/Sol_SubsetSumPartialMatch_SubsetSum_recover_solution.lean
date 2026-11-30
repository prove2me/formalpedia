-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.recover_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:22:35.649371+00:00
-- url     : https://prove2.me/submissions/65a8dadc-28f6-4c01-af29-e308d0aa91fc

import Mathlib
import Definitions.hex_0a.hex_80.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U7c

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

theorem sizes (n Bn NL NR : ℕ) (hn : 1 ≤ n) (hB : 1 ≤ Bn) (hNL : NL ≤ 2 ^ n) (hNR : NR ≤ 4 ^ n) :
    n + 6 + NL * n + NR * n ≤ 2 ^ (4 * (n + Bn + 1)) ∧ 4096 ≤ 2 ^ (4 * (n + Bn + 1)) ∧
    2 ^ n ≤ 2 ^ (4 * (n + Bn + 1)) ∧ 4 ^ n ≤ 2 ^ (4 * (n + Bn + 1)) ∧
    2 ^ Bn ≤ 2 ^ (4 * (n + Bn + 1)) ∧
    (n + 2) * (2 ^ Bn * 2 ^ Bn) ≤ 2 ^ (4 * (n + Bn + 1)) := by
  have hp : n < 2 ^ n := Nat.lt_two_pow_self
  have p4 : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hp1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hG3 : 2 ^ n * 2 ^ n * 2 ^ n * 16 ≤ 2 ^ (4 * (n + Bn + 1)) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : NL * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hNL hp.le
    have h2 : NR * n ≤ 2 ^ n * 2 ^ n * 2 ^ n := Nat.mul_le_mul (p4 ▸ hNR) hp.le
    have h3 : 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.le_mul_of_pos_right _ hp1
    have h4 : 2 ^ n * 2 ^ n ≤ 2 ^ n * 2 ^ n * 2 ^ n := Nat.le_mul_of_pos_right _ hp1
    generalize 2 ^ n * 2 ^ n * 2 ^ n = c at *
    generalize 2 ^ n * 2 ^ n = b at *
    generalize 2 ^ n = a at *
    omega
  · calc 4096 = 2 ^ 12 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · have : n + 2 ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
    calc (n + 2) * (2 ^ Bn * 2 ^ Bn) ≤ 2 ^ (n + 1) * (2 ^ Bn * 2 ^ Bn) := Nat.mul_le_mul_right _ this
      _ = 2 ^ (n + 1 + Bn + Bn) := by rw [pow_add, pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem Ssh_le {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w ℓ : ℕ) (LA LB : List (Fin n → ℤ)) (q : ℕ)
    (hq : 1 ≤ q) (hz : ∀ i, (z i).natAbs ≤ q) (hτ : τ.natAbs ≤ q) :
    0 ≤ Ssh (XI z τ w ℓ LA LB) n τ ∧ Ssh (XI z τ w ℓ LA LB) n τ ≤ ((n + 2) * (q * q) : ℕ) := by
  have sq : ∀ x : ℤ, x.natAbs ≤ q → x * x ≤ (q : ℤ) * q := fun x hx => by
    have h : |x| ≤ q := by rw [Int.abs_eq_natAbs]; exact_mod_cast hx
    rw [← abs_mul_abs_self]; exact mul_le_mul h h (abs_nonneg _) (by positivity)
  have hs : ∑ u ∈ Finset.range n, XI z τ w ℓ LA LB (3 + u) * XI z τ w ℓ LA LB (3 + u) ≤
      n * ((q : ℤ) * q) := by
    have := Finset.sum_le_card_nsmul (Finset.range n)
      (fun u => XI z τ w ℓ LA LB (3 + u) * XI z τ w ℓ LA LB (3 + u)) ((q : ℤ) * q) (fun u hu => by
        have hu' : u < n := by simpa using hu
        rw [XI_z z τ w ℓ LA LB u hu']; exact sq _ (hz _))
    simpa using this
  have hs0 : 0 ≤ ∑ u ∈ Finset.range n, XI z τ w ℓ LA LB (3 + u) * XI z τ w ℓ LA LB (3 + u) :=
    Finset.sum_nonneg fun u _ => mul_self_nonneg _
  have ht := sq τ hτ
  have hq0 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hq1 : (1 : ℤ) ≤ (q : ℤ) * q := by nlinarith
  unfold Ssh
  refine ⟨by nlinarith [mul_self_nonneg τ], ?_⟩
  push_cast
  nlinarith

theorem recover_main {l r ξ ε : ℝ} (hadm : AdmissiblePair l r) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) (hε : 0 < ε) :
    ∃ Q : Program, Deterministic Q ∧ ∀ B : ℕ → ℕ, IsSubexpEnvelope B →
      ∃ g : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop g (fun n : ℕ => (n : ℝ)) ∧
        ∀ (n : ℕ), 6 ∣ n → 0 < n → ∀ (z : Fin n → ℤ) (τ : ℤ), instanceBits z τ ≤ B n →
          ∀ w ≤ n / 6, ∀ α < hashModulus z τ, ∀ β < hashModulus z τ,
            ∀ LA LB : List (Fin n → ℤ),
              Enumerates LA (survivingLeft z τ (splitPoint n l r (density n w)) α β) →
              Enumerates LB (survivingRight z τ (splitPoint n l r (density n w)) w α β) →
              ((∃ a ∈ LA, ∃ b ∈ LB, ∃ c, PairFormsSolution z τ a b c ∧
                  Outputs Q blankTape
                    (matchWords z τ w (splitPoint n l r (density n w)) LA LB) (solutionWords c)) ∨
                ((¬ ∃ a ∈ LA, ∃ b ∈ LB, ∃ c, PairFormsSolution z τ a b c) ∧
                  Outputs Q blankTape
                    (matchWords z τ w (splitPoint n l r (density n w)) LA LB) noSolutionWords)) ∧
              CostWithin Q blankTape (matchWords z τ w (splitPoint n l r (density n w)) LA LB)
                ((2 : ℝ) ^ g n *
                  (1 + pmCost n l r ε (density n w) (LA.length : ℝ) (LB.length : ℝ))) := by
  obtain ⟨hl0, hr0, hP⟩ := hadm
  obtain ⟨P, hPd, C, N, hC, hPN⟩ := hP ε hε
  obtain ⟨Cq, hCq0, hPMQ⟩ := pm_uniform (P := P) (le := l + ε) (re := r + ε) hC.le
    (fun m hm A B hA hB hsp => hPN m hm A B hA hB hsp)
  refine ⟨(L28prog P).toProgram, L28prog_det P, fun B hB => ?_⟩
  obtain ⟨gB, hgB⟩ : ∃ gB : ℕ → ℝ, gB = fun n : ℕ => (n : ℝ) + B n + 1 := ⟨_, rfl⟩
  have hg : SubE gB := by rw [hgB]; exact (SubE.linear.add (SubE.env hB)).add (SubE.const 1)
  have hg1 : ∀ n, 1 ≤ gB n := fun n => by
    rw [hgB]; have := Nat.cast_nonneg (α := ℝ) n; have := Nat.cast_nonneg (α := ℝ) (B n); linarith
  have hg0 : ∀ n, 0 ≤ gB n := fun n => le_trans zero_le_one (hg1 n)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ => 10 ^ 9 * (1 + Cq) * ((gB n * gB n) * (gB n * gB n)) :=
    ⟨_, rfl⟩
  have hfS : SubE f := by
    rw [hf]
    exact (SubE.const (10 ^ 9 * (1 + Cq))).mul ((hg.mul hg hg0 hg0).mul (hg.mul hg hg0 hg0)
      (fun n => mul_nonneg (hg0 n) (hg0 n)) (fun n => mul_nonneg (hg0 n) (hg0 n)))
      (fun _ => by positivity) (fun n => by have := hg0 n; positivity)
  have hf1 : ∀ n, 1 ≤ f n := fun n => by
    rw [hf]; have h1 := hg1 n
    have a1 : 1 ≤ gB n * gB n := one_le_mul_of_one_le_of_one_le h1 h1
    have a2 : 1 ≤ (gB n * gB n) * (gB n * gB n) := one_le_mul_of_one_le_of_one_le a1 a1
    have a3 : (1 : ℝ) ≤ 10 ^ 9 * (1 + Cq) := by nlinarith
    exact one_le_mul_of_one_le_of_one_le a3 a2
  refine ⟨fun n => Real.logb 2 (f n), logb_littleO hfS hf1, ?_⟩
  intro n h6 hn0 z τ hbits w hw α hα β hβ LA LB hLA hLB
  have hn1 : 1 ≤ n := hn0
  have h2w : 2 * w ≤ n / 3 := by omega
  generalize hℓ : splitPoint n l r (density n w) = ℓ at hLA hLB ⊢
  have hLA' : ∀ a ∈ LA, a ∈ leftList n ℓ := fun a ha => ((hLA.2 a).1 ha).1
  have hLB' : ∀ b ∈ LB, b ∈ rightList n ℓ w := fun b hb => ((hLB.2 b).1 hb).1
  obtain ⟨hA1, hB1, recL, recR, hsuf, hcnt⟩ := inst_hyps z τ w ℓ LA LB hLA' hLB'
  have hNL : LA.length ≤ 2 ^ n := (length_le_of_sub hLA.1 hLA').trans (leftList_card n ℓ)
  have hNR : LB.length ≤ 4 ^ n := (length_le_of_sub hLB.1 hLB').trans (rightList_card n ℓ w)
  have hℓn : ℓ ≤ n := hℓ ▸ splitPoint_le hl0 hr0 (by linarith) hw hn0
  obtain ⟨hz, hτ⟩ := inst_abs z τ (B n) hbits
  have hBn : 1 ≤ B n := hB.1 n
  obtain ⟨sL, sG, sp, s4, sq, sS⟩ := sizes n (B n) LA.length LB.length hn1 hBn hNL hNR
  have hp : n < 2 ^ n := Nat.lt_two_pow_self
  generalize hT : n + B n + 1 = T at sL sG sp s4 sq sS
  generalize hG : 2 ^ (4 * T) = G at sL sG sp s4 sq sS
  have hq1 : 1 ≤ 2 ^ B n := Nat.one_le_two_pow

  have hlen := mw_length z τ w ℓ LA LB
  have hLG : (matchWords z τ w ℓ LA LB).length ≤ G := by rw [hlen]; exact sL
  have hall : ∀ x ∈ matchWords z τ w ℓ LA LB, x.natAbs ≤ G :=
    mw_abs z τ w ℓ LA LB G (by omega) (by omega) (fun i => by have := hz i; omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hLA' hLB'
  have hXG := initMem_abs _ G hLG hall
  obtain ⟨hS0, hSq⟩ := Ssh_le z τ w ℓ LA LB (2 ^ B n) hq1 hz hτ
  have hSG : Ssh (XI z τ w ℓ LA LB) n τ ≤ (G : ℤ) := le_trans hSq (by exact_mod_cast sS)
  have h3G : 3 ^ (n / 3) ≤ G := le_trans (Nat.pow_le_pow_left (by norm_num) _)
    (le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self n 3)) s4)

  obtain ⟨V, hVdef⟩ : ∃ V, V = 2 ^ (8 * T + 9) := ⟨_, rfl⟩
  have hVG : V = 512 * (G * G) := by
    rw [hVdef, ← hG, ← pow_add, show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_add]; ring_nf
  have hGG : G ≤ G * G := Nat.le_mul_of_pos_left G (by omega)
  have hGV : G ≤ V := by rw [hVG]; omega
  have hVW : wordLen (V : ℤ) ≤ 8 * T + 11 := wordLen_le_pow (by rw [hVdef]; simp)
  have hinp : ∀ k, (initMem (matchWords z τ w ℓ LA LB) k).natAbs ≤ V := fun k =>
    le_trans (hXG k) hGV
  have hWi0 : ∀ k, 1 ≤ k → wordLen (initMem (matchWords z τ w ℓ LA LB) k) ≤ (8 * T + 11) + 1 :=
    fun k _ => by
      have := wordLen_le_pow (le_trans (hinp k) (le_of_eq hVdef)); omega
  have hV8 : 8 * (matchWords z τ w ℓ LA LB).length + 20 ≤ V := by
    rw [hVG]; generalize G * G = gg at hGG; omega
  have hSV : Ssh (XI z τ w ℓ LA LB) n τ ≤ (V : ℤ) := le_trans hSG (by exact_mod_cast hGV)
  have hM : Mof (matchWords z τ w ℓ LA LB).length n (Ssh (XI z τ w ℓ LA LB) n τ) ≤ 5 * G := by
    unfold Mof
    have : (Ssh (XI z τ w ℓ LA LB) n τ).toNat ≤ G := by omega
    omega
  have hVM : 5 * Mof (matchWords z τ w ℓ LA LB).length n (Ssh (XI z τ w ℓ LA LB) n τ) *
      Mof (matchWords z τ w ℓ LA LB).length n (Ssh (XI z τ w ℓ LA LB) n τ) ≤ V := by
    rw [hVG]
    have h := Nat.mul_le_mul hM hM
    generalize Mof (matchWords z τ w ℓ LA LB).length n (Ssh (XI z τ w ℓ LA LB) n τ) = M at h ⊢
    have e : 5 * G * (5 * G) = 25 * (G * G) := by ring
    rw [e] at h
    rw [mul_assoc]
    generalize M * M = mm at h ⊢
    generalize G * G = gg at h ⊢
    omega

  have hspec := spec_L28 hPd Cq (l + ε) (r + ε) hCq0 hPMQ (matchWords z τ w ℓ LA LB) n w
    LA.length LB.length τ V (8 * T + 11) (8 * T + 11) hWi0 hlen hn1 h2w (XI_one z τ w ℓ LA LB)
    (XI_two z τ w ℓ LA LB) (XI_w z τ w ℓ LA LB) (XI_NL z τ w ℓ LA LB) (XI_NR z τ w ℓ LA LB)
    hinp hV8 hSV hVM hVW (by omega) hA1 hB1 recL recR hsuf hcnt
  obtain ⟨c', -, ⟨hOut, hcost⟩, ho, hcw⟩ := spec_toProgram hspec _ rfl
  refine ⟨?_, hcw.mono ?_⟩
  · rcases out_correct z τ w ℓ LA LB hLA' hLB' (outputOf c') hOut with ⟨a, ha, b, hb, c, hpf, he⟩ | ⟨hno, he⟩
    · exact Or.inl ⟨a, ha, b, hb, c, hpf, he ▸ ho⟩
    · exact Or.inr ⟨hno, he ▸ ho⟩

  set L := (matchWords z τ w ℓ LA LB).length with hLdef
  obtain ⟨K, hKL⟩ : ∃ K, Kof L = K := ⟨_, rfl⟩
  rw [hKL] at hcost
  have hG16 : L + 16 ≤ 2 * G := by omega
  have hK3 : K ≤ 2 ^ (12 * T + 3) := by
    rw [← hKL]; unfold Kof
    calc (L + 16) ^ 3 ≤ (2 * G) ^ 3 := Nat.pow_le_pow_left hG16 3
      _ = 2 ^ (12 * T + 3) := by rw [← hG, mul_pow, ← pow_mul]; ring_nf
  have wK : wordLen (K : ℤ) ≤ 12 * T + 5 := wordLen_le_pow (by simpa using hK3)
  have w12 : wordLen ((12 * K : ℕ) : ℤ) ≤ 12 * T + 9 := wordLen_le_pow (m := 12 * T + 7) (by
    simp only [Int.natAbs_natCast]
    rw [show 12 * T + 7 = 12 * T + 3 + 4 by ring, pow_add]; norm_num; omega)
  have w10 : wordLen ((frameAddr K 0 10 : ℕ) : ℤ) ≤ 12 * T + 9 := wordLen_le_pow (m := 12 * T + 7) (by
    simp only [Int.natAbs_natCast]; unfold frameAddr
    rw [show 12 * T + 7 = 12 * T + 3 + 4 by ring, pow_add]; norm_num; omega)
  have w9 : wordLen ((frameAddr K 0 9 : ℕ) : ℤ) ≤ 12 * T + 9 := wordLen_le_pow (m := 12 * T + 7) (by
    simp only [Int.natAbs_natCast]; unfold frameAddr
    rw [show 12 * T + 7 = 12 * T + 3 + 4 by ring, pow_add]; norm_num; omega)
  have w13 : wordLen (((n + 13) * K : ℕ) : ℤ) ≤ 13 * T + 7 := wordLen_le_pow (m := 13 * T + 5) (by
    simp only [Int.natAbs_natCast]
    have hn13 : n + 13 ≤ 2 ^ (T + 2) := by
      have : 2 ^ n * 16 ≤ 2 ^ (T + 2) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    calc (n + 13) * K ≤ 2 ^ (T + 2) * 2 ^ (12 * T + 3) := Nat.mul_le_mul hn13 hK3
      _ = 2 ^ (13 * T + 5) := by rw [← pow_add]; ring_nf)
  obtain ⟨hu, ho', ha, hCp, hCe⟩ := consts_le n T K L (8 * T + 11) (by omega) (by omega) hKL wK w12
    w10 w9 w13 rfl
  have hy : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hnT : (n : ℝ) ≤ T := by exact_mod_cast (show n ≤ T by omega)
  have hLT : (L : ℝ) ≤ 7 * T * (1 + LA.length + LB.length) := by
    have : L ≤ 7 * T * (1 + LA.length + LB.length) := by
      rw [hlen]
      have h1 : LA.length * n ≤ LA.length * (7 * T) := Nat.mul_le_mul_left _ (by omega)
      have h2 : LB.length * n ≤ LB.length * (7 * T) := Nat.mul_le_mul_left _ (by omega)
      have e : 7 * T * (1 + LA.length + LB.length) = 7 * T + LA.length * (7 * T) +
        LB.length * (7 * T) := by ring
      rw [e]
      generalize LA.length * n = a at h1 ⊢
      generalize LB.length * n = b at h2 ⊢
      generalize LA.length * (7 * T) = c at h1 ⊢
      generalize LB.length * (7 * T) = d at h2 ⊢
      omega
    exact_mod_cast this
  set n2 := n / 3 - 2 * w + n / 3 with hn2
  have hA : (1 : ℝ) ≤ (2 : ℝ) ^ ((l + ε) * (n2 : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have hB' : (1 : ℝ) ≤ (2 : ℝ) ^ ((r + ε) * (n2 : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have htot := tot_le hu ho' ha hy (L := L) (n := n) (w := w) (NL := LA.length) (NR := LB.length)
    (Cq := Cq) (A := (2 : ℝ) ^ ((l + ε) * (n2 : ℝ))) (B := (2 : ℝ) ^ ((r + ε) * (n2 : ℝ)))
    (Cp := (Cpro L (8 * T + 11) : ℝ)) (Ce := (Cepi K (8 * T + 11) n : ℝ)) hCq0 hA hB' hnT hLT hCp
    (le_trans hCe (le_mul_of_one_le_right (by positivity) hy))
  have hpow : (2 : ℝ) ^ (Real.logb 2 (f n)) = f n :=
    Real.rpow_logb (by norm_num) (by norm_num) (lt_of_lt_of_le one_pos (hf1 n))
  have hfn : f n = 1000 * (10 ^ 6 * (T : ℝ) ^ 2 * (T : ℝ) ^ 2 * (1 + Cq)) := by
    rw [hf, hgB]
    have : (T : ℝ) = (n : ℝ) + B n + 1 := by rw [← hT]; push_cast; ring
    rw [this]; ring
  have hpm : 1 + pmCost n l r ε (density n w) (LA.length : ℝ) (LB.length : ℝ) =
      1 + (2 : ℝ) ^ ((l + ε) * (n2 : ℝ)) * LA.length + (2 : ℝ) ^ ((r + ε) * (n2 : ℝ)) * LB.length := by
    unfold pmCost; rw [hn2, n2_eq n w h6 hw hn0]; ring
  show (c'.cost : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (f n)) * _
  rw [hpow, hpm, hfn]
  exact le_trans hcost htot

end L28
end SubsetSumPartialMatch.SubsetSum

open SubsetSumPartialMatch.SubsetSum

theorem solution {l r ξ ε : ℝ} (hadm : AdmissiblePair l r) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) (hε : 0 < ε) :
    ∃ Q : Program, Deterministic Q ∧ ∀ B : ℕ → ℕ, IsSubexpEnvelope B →
      ∃ g : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop g (fun n : ℕ => (n : ℝ)) ∧
        ∀ (n : ℕ), 6 ∣ n → 0 < n → ∀ (z : Fin n → ℤ) (τ : ℤ), instanceBits z τ ≤ B n →
          ∀ w ≤ n / 6, ∀ α < hashModulus z τ, ∀ β < hashModulus z τ,
            ∀ LA LB : List (Fin n → ℤ),
              Enumerates LA (survivingLeft z τ (splitPoint n l r (density n w)) α β) →
              Enumerates LB (survivingRight z τ (splitPoint n l r (density n w)) w α β) →
              ((∃ a ∈ LA, ∃ b ∈ LB, ∃ c, PairFormsSolution z τ a b c ∧
                  Outputs Q blankTape
                    (matchWords z τ w (splitPoint n l r (density n w)) LA LB) (solutionWords c)) ∨
                ((¬ ∃ a ∈ LA, ∃ b ∈ LB, ∃ c, PairFormsSolution z τ a b c) ∧
                  Outputs Q blankTape
                    (matchWords z τ w (splitPoint n l r (density n w)) LA LB) noSolutionWords)) ∧
              CostWithin Q blankTape (matchWords z τ w (splitPoint n l r (density n w)) LA LB)
                ((2 : ℝ) ^ g n *
                  (1 + pmCost n l r ε (density n w) (LA.length : ℝ) (LB.length : ℝ))) :=
  SubsetSumPartialMatch.SubsetSum.L28.recover_main hadm hξ hlr hε
