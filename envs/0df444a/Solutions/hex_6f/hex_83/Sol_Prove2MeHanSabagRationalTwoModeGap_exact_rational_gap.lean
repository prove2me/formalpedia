-- Prove2me | solution 1 for Prove2MeHanSabagRationalTwoModeGap.exact_rational_gap
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:50:20.115919+00:00
-- url     : https://prove2.me/submissions/1fe114bb-cd30-4a81-9850-bf8a498ff9ae

import Mathlib
import Definitions.hex_da.hex_bd.Def_Prove2MeHanSabagRationalTwoModeGap

/- Adapted from lean/Conjectures/HanSabagCounterexample.lean
https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/HanSabagCounterexample.lean
The selected matrix lemmas are used below via the entrywise Lyapunov formula.

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
set_option maxHeartbeats 1600000

noncomputable section

namespace Han

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def diag2 (a b : ℝ) : Mat := Matrix.diagonal (fun i => if i = 0 then a else b)

def B : Mat := diag2 (4/5) (3/5)

def q11 (d : ℝ) : ℝ := (16 - 25*d)/9
def q22 (d : ℝ) : ℝ := (9 - 25*d)/16
def q12 (d : ℝ) : ℝ := (12 - 25*d)/13

theorem one_channel_determinant (d : ℝ) :
    q11 d * q22 d - (q12 d)^2 = (25/24336)*(1-d)*(144-625*d) := by
  simp [q11, q22, q12]
  ring

theorem same_channel_necessary (d : ℝ) (hd : d ≤ 1)
    (hdet : 0 < q11 d * q22 d - (q12 d)^2) : d < 144/625 := by
  rw [one_channel_determinant] at hdet
  by_contra h
  have h1 : 0 ≤ 1-d := by linarith
  have h2 : 144-625*d ≤ 0 := by linarith
  have h3 : (1-d)*(144-625*d) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 h2
  nlinarith

def noise (p q : ℝ) : Mat := diag2 (1/(1+(49/16)*p)) (1/(1+q))


theorem solution_entry00 (p q : ℝ) (g j : Mat)
    (h : j = B*j*B - g.transpose*(noise p q)*g + B*g.transpose*g*B) :
    j 0 0 = g 0 0 ^ 2 * q11 (1/(1+(49/16)*p)) +
            g 1 0 ^ 2 * q11 (1/(1+q)) := by
  have hh := congrFun (congrFun h 0) 0
  simp [B, noise, diag2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] at hh
  dsimp [q11]
  simp only [one_div]
  nlinarith [hh]

theorem solution_entry11 (p q : ℝ) (g j : Mat)
    (h : j = B*j*B - g.transpose*(noise p q)*g + B*g.transpose*g*B) :
    j 1 1 = g 0 1 ^ 2 * q22 (1/(1+(49/16)*p)) +
            g 1 1 ^ 2 * q22 (1/(1+q)) := by
  have hh := congrFun (congrFun h 1) 1
  simp [B, noise, diag2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] at hh
  dsimp [q22]
  simp only [one_div]
  nlinarith [hh]

theorem solution_entry01 (p q : ℝ) (g j : Mat)
    (h : j = B*j*B - g.transpose*(noise p q)*g + B*g.transpose*g*B) :
    j 0 1 = g 0 0 * g 0 1 * q12 (1/(1+(49/16)*p)) +
            g 1 0 * g 1 1 * q12 (1/(1+q)) := by
  have hh := congrFun (congrFun h 0) 1
  simp [B, noise, diag2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] at hh
  dsimp [q12]
  simp only [one_div]
  nlinarith [hh]

theorem solution_entry10 (p q : ℝ) (g j : Mat)
    (h : j = B*j*B - g.transpose*(noise p q)*g + B*g.transpose*g*B) :
    j 1 0 = g 0 0 * g 0 1 * q12 (1/(1+(49/16)*p)) +
            g 1 0 * g 1 1 * q12 (1/(1+q)) := by
  have hh := congrFun (congrFun h 1) 0
  simp [B, noise, diag2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] at hh
  dsimp [q12]
  simp only [one_div]
  nlinarith [hh]


theorem factor_nonnegative_cancel (u v d : ℝ)
    (h : 0 < (u^2 * q11 d) * (v^2 * q22 d) -
      (u*v*q12 d)*(v*u*q12 d)) : 0 < q11 d * q22 d - q12 d^2 := by
  have hid : (u^2 * q11 d) * (v^2 * q22 d) -
      (u*v*q12 d)*(v*u*q12 d) =
      (u^2*v^2) * (q11 d * q22 d - q12 d^2) := by ring
  rw [hid] at h
  by_contra hn
  have hfac : 0 ≤ u^2*v^2 := mul_nonneg (sq_nonneg u) (sq_nonneg v)
  have hbad := mul_nonpos_of_nonneg_of_nonpos hfac (le_of_not_gt hn)
  linarith

theorem reciprocal_power_bound (p c t : ℝ) (hp : 0 ≤ p) (hc : 0 < c)
    (ht : 0 < t) (h : 1 / (1 + c*p) < t) : (1-t)/(t*c) < p := by
  have hd : 0 < 1 + c*p := by positivity
  have htc : 0 < t*c := mul_pos ht hc
  apply (div_lt_iff₀ htc).2
  have h' := (div_lt_iff₀ hd).1 h
  nlinarith

theorem q11_positive_bound (d : ℝ) (h : 0 < q11 d) : d < 16/25 := by
  dsimp [q11] at h
  linarith

theorem q22_positive_bound (d : ℝ) (h : 0 < q22 d) : d < 9/25 := by
  dsimp [q22] at h
  linarith

theorem factor_positive (u x : ℝ) (h : 0 < u^2*x) : 0 < x := by
  by_contra hn
  have hb := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (le_of_not_gt hn)
  linarith

theorem reciprocal_le_one (p c : ℝ) (hp : 0 ≤ p) (hc : 0 ≤ c) :
    1/(1+c*p) ≤ 1 := by
  have hc' : 0 ≤ c*p := mul_nonneg hc hp
  have hd : 0 < 1+c*p := by linarith
  apply (div_le_one₀ hd).2
  linarith


theorem sparse_lower_bound (p q : ℝ) (g j : Mat) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hj : j.PosDef)
    (heq : j = B*j*B - g.transpose*(noise p q)*g + B*g.transpose*g*B)
    (hs0 : g 0 0 = 0 ∨ g 1 0 = 0) (hs1 : g 0 1 = 0 ∨ g 1 1 = 0) :
    (481/441 : ℝ) < p+q := by
  have h00 := solution_entry00 p q g j heq
  have h11 := solution_entry11 p q g j heq
  have h01 := solution_entry01 p q g j heq
  have h10 := solution_entry10 p q g j heq
  have hpos00 : 0 < j 0 0 := hj.diag_pos
  have hpos11 : 0 < j 1 1 := hj.diag_pos
  have hdet := hj.det_pos
  rw [Matrix.det_fin_two] at hdet
  rcases hs0 with h00z | h10z <;> rcases hs1 with h01z | h11z
  · simp [h00z, h01z] at h00 h11 h01 h10
    rw [h00, h11, h01, h10] at hdet
    have hd := same_channel_necessary (1/(1+q)) (by simpa using reciprocal_le_one q 1 hq (by norm_num))
      (factor_nonnegative_cancel (g 1 0) (g 1 1) _ (by simpa [mul_comm] using hdet))
    have ht := reciprocal_power_bound q 1 (144/625) hq (by norm_num) (by norm_num) (by simpa using hd)
    norm_num at ht
    linarith
  · simp [h00z, h11z] at h00 h11
    rw [h00] at hpos00
    rw [h11] at hpos11
    have hd1 := q22_positive_bound _ (factor_positive _ _ hpos11)
    have hd2 := q11_positive_bound _ (factor_positive _ _ hpos00)
    have ht1 := reciprocal_power_bound p (49/16) (9/25) hp (by norm_num) (by norm_num) (by simpa using hd1)
    have ht2 := reciprocal_power_bound q 1 (16/25) hq (by norm_num) (by norm_num) (by simpa using hd2)
    norm_num at ht1 ht2
    linarith
  · simp [h10z, h01z] at h00 h11
    rw [h00] at hpos00
    rw [h11] at hpos11
    have hd1 := q11_positive_bound _ (factor_positive _ _ hpos00)
    have hd2 := q22_positive_bound _ (factor_positive _ _ hpos11)
    have ht1 := reciprocal_power_bound p (49/16) (16/25) hp (by norm_num) (by norm_num) (by simpa using hd1)
    have ht2 := reciprocal_power_bound q 1 (9/25) hq (by norm_num) (by norm_num) (by simpa using hd2)
    norm_num at ht1 ht2
    linarith
  · simp [h10z, h11z] at h00 h11 h01 h10
    rw [h00, h11, h01, h10] at hdet
    have hd := same_channel_necessary (1/(1+(49/16)*p))
      (reciprocal_le_one p (49/16) hp (by norm_num))
      (factor_nonnegative_cancel (g 0 0) (g 0 1) _ (by simpa [mul_comm] using hdet))
    have ht := reciprocal_power_bound p (49/16) (144/625) hp (by norm_num) (by norm_num) (by simpa using hd)
    norm_num at ht
    linarith


def symmetric2 (a b c : ℝ) : Mat :=
  fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else c)

theorem symmetric2_posDef (a b c : ℝ) (ha : 0 < a) (hdet : 0 < a*c-b^2) :
    (symmetric2 a b c).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [symmetric2]
  · intro x hx
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, symmetric2]
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        funext i
        fin_cases i <;> simp [h0,h1]
      have hs : 0 < (x 0)^2 := sq_pos_of_ne_zero h0
      have ht := mul_pos ha hs
      simp [h1]
      nlinarith
    · have hs : 0 < (x 1)^2 := sq_pos_of_ne_zero h1
      have ht := mul_pos hdet hs
      have hs2 := sq_nonneg (a*x 0+b*x 1)
      nlinarith

def sameChannelEncoder : Mat := fun i _ => if i = 0 then 1 else 0

def channelJ (d : ℝ) : Mat := symmetric2 (q11 d) (q12 d) (q22 d)

theorem channelJ_pos (d : ℝ) (hd : 0 < d) (ht : d < 144/625) : (channelJ d).PosDef := by
  apply symmetric2_posDef
  · simp only [q11]
    linarith
  · rw [one_channel_determinant]
    have h1 : 0 < 1-d := by linarith
    have h2 : 0 < 144-625*d := by linarith
    positivity


end Han
end

open Prove2MeHanSabagRationalTwoModeGap
private noncomputable def matrixJ (p : Vec) (g : Mat) : Han.Mat :=
  Matrix.of (lyapunov (gains (7/4)) p g)

private lemma quad (j : Han.Mat) (v : Vec) :
    star v ⬝ᵥ j.mulVec v = ∑ i, ∑ k, v i * j i k * v k := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

private lemma feasible_iff (p : Vec) (g : Mat) :
    Feasible (gains (7/4)) p g ↔ (∀ i, 0 ≤ p i) ∧ (matrixJ p g).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have sym : (matrixJ p g).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [matrixJ,lyapunov,mul_comm]
  simp only [Feasible,sym,true_and,quad]
  rfl

private lemma eqn (p : Vec) (g : Mat) :
    matrixJ p g = Han.B * matrixJ p g * Han.B -
      (Matrix.of g).transpose * Han.noise (p 0) (p 1) * Matrix.of g +
      Han.B * (Matrix.of g).transpose * Matrix.of g * Han.B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matrixJ,lyapunov,gains,stable,Han.B,Han.noise,Han.diag2,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;> ring

private lemma sparse_cost {p : Vec} {g : Mat}
    (hf : Feasible (gains (7/4)) p g) (hs : Sparse g) : 481/441 < power p := by
  obtain ⟨hp,hj⟩ := (feasible_iff p g).mp hf
  have disj (i : Fin 2) : g 0 i = 0 ∨ g 1 i = 0 := by
    by_contra! h
    exact zero_ne_one ((hs i).unique h.1 h.2)
  rw [power,Fin.sum_univ_two]
  exact Han.sparse_lower_bound _ _ (Matrix.of g) _ (hp 0) (hp 1) hj (eqn p g) (disj 0) (disj 1)


private lemma sparse_realization (t : ℝ) (ht : 481/441 < t) :
    ∃ p g, Feasible (gains (7/4)) p g ∧ Sparse g ∧ t = power p := by
  let p : Vec := ![t,0]
  let g : Mat := Han.sameChannelEncoder
  have ht0 : 0 < t := by linarith
  have hd : 0 < 1+(49/16)*t := by positivity
  have hd' : 1/(1+(49/16)*t) < 144/625 := (div_lt_iff₀ hd).mpr (by linarith)
  have hj : matrixJ p g = Han.channelJ (1/(1+(49/16)*t)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [p,g,Han.sameChannelEncoder,matrixJ,lyapunov,gains,stable,Han.channelJ,
        Han.symmetric2,Han.q11,Han.q12,Han.q22,Fin.sum_univ_two] <;> ring
  refine ⟨p,g,(feasible_iff p g).mpr ⟨?_,?_⟩,?_,?_⟩
  · intro i
    fin_cases i <;> simp [p,ht0.le]
  · rw [hj]
    exact Han.channelJ_pos _ (by positivity) hd'
  · intro i
    refine ⟨0,by simp [g,Han.sameChannelEncoder],?_⟩
    intro k hk
    fin_cases k
    · rfl
    · simp [g,Han.sameChannelEncoder] at hk
  · simp [power,p,Fin.sum_univ_two]

theorem solution :
    let h := gains (7/4)
    let p := witnessPower (7/4)
    Feasible h p witnessEncoder ∧ power p=23825/22491 ∧
    IsGLB {r | ∃ p' γ, Feasible h p' γ ∧ Sparse γ ∧ r=power p'} (481/441 : ℝ) ∧
    power p < 481/441 := by
  dsimp only
  refine ⟨(feasible_iff _ _).mpr ⟨?_,?_⟩,?_,⟨?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> norm_num [witnessPower]
  · have eq : matrixJ (witnessPower (7/4)) witnessEncoder =
        Han.diag2 (211/57600) (35289/246113344) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [matrixJ,witnessPower,witnessEncoder,lyapunov,stable,gains,Han.diag2,
          Matrix.diagonal_apply,Fin.sum_univ_two]
    rw [eq]
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> norm_num
  · norm_num [power,witnessPower,Fin.sum_univ_two]
  · rintro _ ⟨p,g,hf,hs,rfl⟩
    exact (sparse_cost hf hs).le
  · intro a ha
    by_contra! h
    obtain ⟨b,hb,hba⟩ := exists_between h
    exact (not_le.mpr hba) (ha (sparse_realization b hb))
  · norm_num [power,witnessPower,Fin.sum_univ_two]


