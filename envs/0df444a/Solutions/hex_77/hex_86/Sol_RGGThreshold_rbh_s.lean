-- Prove2me | solution 1 for RGGThreshold.rbh_s
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:49:41.23907+00:00
-- url     : https://prove2.me/submissions/7ba5f7ad-fdd8-4b9c-b3f0-d5d38ebfe5eb

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf
open MeasureTheory
namespace RBH
noncomputable def rr (n d : ℕ) : ℝ := Real.sqrt d * (10 * Real.sqrt (n * Real.log n) / d)
lemma rr_nonneg (n d : ℕ) : 0 ≤ rr n d := by
  unfold rr; positivity
noncomputable def E1v (C₁ : ℝ) (B₁ n d : ℕ) : ℝ :=
  C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d)
noncomputable def E2v (C₁ : ℝ) (B₁ n d : ℕ) : ℝ :=
  C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n / (d * Real.sqrt d)
noncomputable def rho (n d : ℕ) : ℝ := 10 * Real.sqrt (n * Real.log n) / d
lemma rho_nonneg (n d : ℕ) : 0 ≤ rho n d := by unfold rho; positivity
noncomputable def Ebd (Q C₁ : ℝ) (B₁ n d : ℕ) : ℝ := (1 + Q * Q) / d + E2v C₁ B₁ n d
noncomputable def Tmd (K Q C₁ : ℝ) (B₁ : ℕ) (p : ℝ) (n d : ℕ) : ℝ :=
  (2 * Q * (K * Real.sqrt (p * n * Real.log n) + p) +
    Q * (4 * Q ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p))) / d +
    E2v C₁ B₁ n d * (2 * Q * (K * p * n))
noncomputable def gam (K Q : ℝ) (n d : ℕ) : ℝ := 300 * Q ^ 4 * (K + 2) * rr n d
noncomputable def GR (K Q : ℝ) (n d : ℕ) : ℝ :=
  gam K Q n d * (gam K Q n d + 2 * Q) + 10 * (2 * Q + 1) ^ 3 * rr n d
lemma E2v_nonneg (C₁ : ℝ) (hC : 0 ≤ C₁) (B₁ n d : ℕ) : 0 ≤ E2v C₁ B₁ n d := by
  unfold E2v
  have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  positivity
lemma E1v_nonneg (C₁ : ℝ) (hC : 0 ≤ C₁) (B₁ n d : ℕ) : 0 ≤ E1v C₁ B₁ n d := by
  unfold E1v
  have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  positivity
noncomputable def SUd (K Q C₁ : ℝ) (B₁ : ℕ) (p : ℝ) (n d : ℕ) : ℝ :=
  Real.sqrt d / 2 * (2 * Q * rho n d * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
    E1v C₁ B₁ n d * (2 * Q * (K * p * n)) +
    gam K Q n d * (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho n d) + n * E1v C₁ B₁ n d))
noncomputable def UMd (K Q C₁ : ℝ) (B₁ : ℕ) (n d : ℕ) : ℝ :=
  Real.sqrt d / 2 * (2 * Q * rho n d * (Q * Q) + E1v C₁ B₁ n d * Q +
    gam K Q n d * (Q * (1 / Real.sqrt d + 2 * Q * rho n d) + E1v C₁ B₁ n d))
noncomputable def Abd (K Q p : ℝ) (n : ℕ) : ℝ :=
  3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n))
noncomputable def dmd (Q C₁ : ℝ) (B₁ n d : ℕ) : ℝ := Q * (2 * Q * rho n d) + E1v C₁ B₁ n d
noncomputable def dsd (Q C₁ : ℝ) (B₁ n d : ℕ) : ℝ :=
  E2v C₁ B₁ n d + dmd Q C₁ B₁ n d * (2 * Q / Real.sqrt d + dmd Q C₁ B₁ n d)
noncomputable def Btd (K Q p : ℝ) (n : ℕ) : ℝ := 3 / 4 * Q ^ 4 * (K * p ^ 2 * n)
noncomputable def sBd (Q : ℝ) (d : ℕ) : ℝ := (1 + Q * (2 * Q)) / d
noncomputable def Dlt (K Q C₁ : ℝ) (B₁ : ℕ) (p : ℝ) (n d : ℕ) : ℝ :=
  2 * dsd Q C₁ B₁ n d * ((Abd K Q p n + SUd K Q C₁ B₁ p n d) ^ 2 + 2 * Btd K Q p n +
      2 * UMd K Q C₁ B₁ n d * SUd K Q C₁ B₁ p n d) +
    2 * sBd Q d * (SUd K Q C₁ B₁ p n d * (2 * Abd K Q p n + SUd K Q C₁ B₁ p n d) +
      (UMd K Q C₁ B₁ n d + Q ^ 2) * SUd K Q C₁ B₁ p n d)
end RBH
open MeasureTheory
namespace RBH
open RGGThreshold
lemma mono {s t q : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t) (hst : s ^ 2 * t ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (a b c a' b' c' : ℕ) (hb : b' ≤ b) (hc : c' ≤ c) (ha : a ≤ a' + 2 * (b - b')) :
    s ^ a * t ^ b * q ^ c ≤ s ^ a' * t ^ b' * q ^ c' := by
  obtain ⟨k, rfl⟩ : ∃ k, b = b' + k := ⟨b - b', by omega⟩
  have hk : b' + k - b' = k := by omega
  rw [hk] at ha
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ^ a ≤ s ^ (a' + 2 * k) := pow_le_pow_right₀ hs ha
  have h3 : (s ^ 2 * t) ^ k ≤ 1 := pow_le_one₀ (by positivity) hst
  have h4 : q ^ c ≤ q ^ c' := pow_le_pow_of_le_one hq0 hq1 hc
  calc s ^ a * t ^ (b' + k) * q ^ c ≤ s ^ (a' + 2 * k) * t ^ (b' + k) * q ^ c' := by
        gcongr
    _ = s ^ a' * t ^ b' * q ^ c' * (s ^ 2 * t) ^ k := by
        rw [mul_pow, ← pow_mul, pow_add, pow_add]; ring
    _ ≤ s ^ a' * t ^ b' * q ^ c' * 1 := by gcongr
    _ = _ := by ring
section Scale
variable {s t q : ℝ}
lemma mY1 (hs : 1 ≤ s) (ht : 0 ≤ t) (hst : s ^ 2 * t ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    s ^ 2 * t ^ 2 * (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2) ≤ 2 * (s ^ 5 * t ^ 3) := by
  have h1 := mono hs ht hst hq0 hq1 5 3 2 5 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := mono hs ht hst hq0 hq1 5 4 0 5 3 0 (by norm_num) (by norm_num) (by norm_num)
  calc s ^ 2 * t ^ 2 * (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2) =
      s ^ 5 * t ^ 3 * q ^ 2 + s ^ 5 * t ^ 4 * q ^ 0 := by ring
    _ ≤ s ^ 5 * t ^ 3 * q ^ 0 + s ^ 5 * t ^ 3 * q ^ 0 := add_le_add h1 h2
    _ = _ := by ring
lemma mY2 (hs : 1 ≤ s) (ht : 0 ≤ t) (hst : s ^ 2 * t ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    s ^ 2 * t ^ 2 * (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2) ^ 2 ≤
      2 * (s ^ 6 * t ^ 3 * q ^ 4) + 2 * (s ^ 5 * t ^ 3) := by
  have h1 := mono hs ht hst hq0 hq1 8 4 4 6 3 4 (by norm_num) (by norm_num) (by norm_num)
  have h2 := mono hs ht hst hq0 hq1 8 6 0 5 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h3 : (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2) ^ 2 ≤
      2 * (q ^ 2 * s ^ 3 * t) ^ 2 + 2 * (s ^ 3 * t ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (q ^ 2 * s ^ 3 * t - s ^ 3 * t ^ 2)]
  calc _ ≤ s ^ 2 * t ^ 2 * (2 * (q ^ 2 * s ^ 3 * t) ^ 2 + 2 * (s ^ 3 * t ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 * (s ^ 8 * t ^ 4 * q ^ 4) + 2 * (s ^ 8 * t ^ 6 * q ^ 0) := by ring
    _ ≤ 2 * (s ^ 6 * t ^ 3 * q ^ 4) + 2 * (s ^ 5 * t ^ 3 * q ^ 0) := by linarith
    _ = _ := by ring
lemma mY3 (hs : 1 ≤ s) (ht : 0 ≤ t) (hst : s ^ 2 * t ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    s ^ 2 * t ^ 2 * (q ^ 2 * s) * (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2) ≤
      s ^ 6 * t ^ 3 * q ^ 4 + s ^ 5 * t ^ 3 := by
  have h2 := mono hs ht hst hq0 hq1 6 4 2 5 3 0 (by norm_num) (by norm_num) (by norm_num)
  calc _ = s ^ 6 * t ^ 3 * q ^ 4 + s ^ 6 * t ^ 4 * q ^ 2 := by ring
    _ ≤ s ^ 6 * t ^ 3 * q ^ 4 + s ^ 5 * t ^ 3 * q ^ 0 := by linarith
    _ = _ := by ring
lemma mF (hs : 1 ≤ s) (ht : 0 ≤ t) (hst : s ^ 2 * t ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q ^ 4 * (s ^ 5 * t ^ 3) + q ^ 4 * (s ^ 3 * t ^ 2) ≤ s ^ 5 * t ^ 3 + s ^ 3 * t ^ 2 * q := by
  have h1 := mono hs ht hst hq0 hq1 5 3 4 5 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h2 := mono hs ht hst hq0 hq1 3 2 4 3 2 1 (by norm_num) (by norm_num) (by norm_num)
  calc _ = s ^ 5 * t ^ 3 * q ^ 4 + s ^ 3 * t ^ 2 * q ^ 4 := by ring
    _ ≤ s ^ 5 * t ^ 3 * q ^ 0 + s ^ 3 * t ^ 2 * q ^ 1 := add_le_add h1 h2
    _ = _ := by ring
end Scale
lemma pP {P : ℝ} (hP : 1 ≤ P) {a : ℕ} (ha : a ≤ 30) : P ^ a ≤ P ^ 30 := pow_le_pow_right₀ hP ha
structure Sc (K Q C₁ : ℝ) (B₁ n d : ℕ) (s t q ℓ P P0 : ℝ) : Prop where
  hs : 1 ≤ s
  ht : 0 < t
  hst : s ^ 2 * t ≤ 1
  hq0 : 0 ≤ q
  hq1 : q ≤ 1
  hℓ : 1 ≤ ℓ
  hr1 : 10 * s * ℓ * t ≤ 1
  hK : 0 ≤ K
  hQ0 : 0 ≤ Q
  hC : 0 ≤ C₁
  hQP : Q ≤ P
  hKP : K + 2 ≤ P
  hℓP : ℓ ≤ P
  hP0P : P0 ≤ P
  hP1 : 1 ≤ P
  hn : (n : ℝ) = s ^ 2
  hd : Real.sqrt d = 1 / t
  hd' : (d : ℝ) = 1 / t ^ 2
  hsnl : Real.sqrt (n * Real.log n) = s * ℓ
  hspnl : Real.sqrt (q ^ 2 * n * Real.log n) = q * s * ℓ
  hsp2 : Real.sqrt ((q ^ 2) ^ 2 * n * Real.log n) = q ^ 2 * s * ℓ
  hE1 : E1v C₁ B₁ n d ≤ P0 * (s ^ 2 * t ^ 3 + t ^ 2)
  hE2 : E2v C₁ B₁ n d * s ≤ P0 * (s ^ 2 * t ^ 3 + t ^ 2)
namespace Sc
variable {K Q C₁ : ℝ} {B₁ n d : ℕ} {s t q ℓ P P0 : ℝ}
lemma hss (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) : s ≤ s ^ 2 := by
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have := c.hs; nlinarith
lemma hs0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 < s := by
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  linarith
lemma ht0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) : 0 ≤ t := c.ht.le
lemma hP0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 ≤ P := by
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  linarith
lemma hKP' (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    K ≤ P := by
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  linarith
lemma hstt (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) : s * t ≤ 1 :=
  le_trans (mul_le_mul_of_nonneg_right c.hss c.ht0) c.hst
lemma ht1 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) : t ≤ 1 :=
  le_trans (le_mul_of_one_le_left c.ht0 (le_trans c.hs c.hss)) c.hst
lemma hE10 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) : 0 ≤ E1v C₁ B₁ n d := E1v_nonneg C₁ c.hC B₁ n d
lemma hE20 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) : 0 ≤ E2v C₁ B₁ n d := E2v_nonneg C₁ c.hC B₁ n d
lemma hrho (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    rho n d = 10 * s * ℓ * t ^ 2 := by
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hd' := c.hd'
  have hsnl := c.hsnl
  unfold rho; rw [hsnl, hd']; field_simp
lemma hrr (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    rr n d = 10 * s * ℓ * t := by
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hd := c.hd
  have hd' := c.hd'
  have hsnl := c.hsnl
  unfold rr; rw [hd, hsnl, hd']; field_simp
lemma hrr1 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    rr n d ≤ 1 := by
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hr1 := c.hr1
  have hrr := c.hrr
  rw [hrr]; exact hr1
lemma hrr2 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    rr n d ≤ 10 * P * (s * t) := by
  have hrr1 := c.hrr1
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hrr := c.hrr
  have hℓP := c.hℓP
  rw [hrr]
  have := mul_le_mul_of_nonneg_left hℓP (show 0 ≤ 10 * s * t by positivity)
  linarith
lemma hrr0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) : 0 ≤ rr n d := rr_nonneg n d
lemma hst3 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    s ^ 2 * t ^ 3 ≤ t ^ 2 := by
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hst := c.hst
  calc s ^ 2 * t ^ 3 = (s ^ 2 * t) * t ^ 2 := by ring
    _ ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right hst (sq_nonneg t)
    _ = t ^ 2 := one_mul _
lemma hE1' (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    E1v C₁ B₁ n d ≤ P * (s ^ 2 * t ^ 3 + t ^ 2) := by
  have hst3 := c.hst3
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hE1 := c.hE1
  have hP0P := c.hP0P
  exact le_trans hE1 (mul_le_mul_of_nonneg_right hP0P (by positivity))
lemma hE2' (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    E2v C₁ B₁ n d * s ≤ P * (s ^ 2 * t ^ 3 + t ^ 2) := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hE2 := c.hE2
  have hP0P := c.hP0P
  exact le_trans hE2 (mul_le_mul_of_nonneg_right hP0P (by positivity))
lemma hE1c (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    E1v C₁ B₁ n d ≤ 2 * P * t ^ 2 := by
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hP0 := c.hP0
  have hst3 := c.hst3
  have := mul_le_mul_of_nonneg_left hst3 hP0; linarith
lemma hE2c (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    E2v C₁ B₁ n d ≤ 2 * P * t ^ 2 := by
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hrr0 := c.hrr0
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hE20 := c.hE20
  have hP0 := c.hP0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hst3 := c.hst3
  have h1 : E2v C₁ B₁ n d ≤ E2v C₁ B₁ n d * s := le_mul_of_one_le_right hE20 hs
  have := mul_le_mul_of_nonneg_left hst3 hP0; linarith
lemma hE1t (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    E1v C₁ B₁ n d * (1 / t) ≤ P * (s ^ 2 * t ^ 2 + t) := by
  have hst3 := c.hst3
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hE1' := c.hE1'
  have h := mul_le_mul_of_nonneg_right hE1' (show 0 ≤ 1 / t by positivity)
  have e : P * (s ^ 2 * t ^ 3 + t ^ 2) * (1 / t) = P * (s ^ 2 * t ^ 2 + t) := by
    field_simp
  linarith
lemma hE1t2 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    E1v C₁ B₁ n d * (1 / t) ≤ 2 * P := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hKP' := c.hKP'
  have hP0 := c.hP0
  have hstt := c.hstt
  have ht1 := c.ht1
  have h1 : s ^ 2 * t ^ 2 ≤ 1 := by
    rw [show s ^ 2 * t ^ 2 = (s * t) ^ 2 by ring]; exact pow_le_one₀ (by positivity) hstt
  have h2 : P * (s ^ 2 * t ^ 2) ≤ P := mul_le_of_le_one_right hP0 h1
  have h3 : P * t ≤ P := mul_le_of_le_one_right hP0 ht1
  linarith
lemma hgam1 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    gam K Q n d ≤ 300 * P ^ 5 := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hC := c.hC
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hQ0 := c.hQ0
  have hQP := c.hQP
  unfold gam
  have hQ4 : Q ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ hQ0 hQP 4
  calc 300 * Q ^ 4 * (K + 2) * rr n d ≤ 300 * P ^ 4 * P * 1 := by gcongr
    _ = 300 * P ^ 5 := by ring
lemma hgam2 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    gam K Q n d ≤ 3000 * P ^ 6 * (s * t) := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hC := c.hC
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hQ0 := c.hQ0
  have hQP := c.hQP
  unfold gam
  have hQ4 : Q ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ hQ0 hQP 4
  calc 300 * Q ^ 4 * (K + 2) * rr n d ≤ 300 * P ^ 4 * P * (10 * P * (s * t)) := by gcongr
    _ = 3000 * P ^ 6 * (s * t) := by ring
lemma hgam0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 ≤ gam K Q n d := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  unfold gam; positivity
lemma hEb (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    Ebd Q C₁ B₁ n d ≤ 4 * P ^ 2 * t ^ 2 := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hC := c.hC
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hP0 := c.hP0
  have hP1 := c.hP1
  have hQ0 := c.hQ0
  have hQP := c.hQP
  have hd' := c.hd'
  unfold Ebd
  rw [hd']
  have e : (1 + Q * Q) / (1 / t ^ 2) = (1 + Q * Q) * t ^ 2 := by field_simp
  rw [e]
  have hQQ : 1 + Q * Q ≤ 2 * P ^ 2 := by
    have a : Q * Q ≤ P * P := mul_le_mul hQP hQP hQ0 hP0
    have b : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
    nlinarith
  have h1 : (1 + Q * Q) * t ^ 2 ≤ 2 * P ^ 2 * t ^ 2 :=
    mul_le_mul_of_nonneg_right hQQ (sq_nonneg t)
  have h2 : 2 * P * t ^ 2 ≤ 2 * P ^ 2 * t ^ 2 := by
    have : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
    have := mul_le_mul_of_nonneg_right this (sq_nonneg t); linarith
  linarith
lemma hEb0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 ≤ Ebd Q C₁ B₁ n d := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  unfold Ebd; positivity
lemma hTm0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 ≤ Tmd K Q C₁ B₁ (q ^ 2) n d := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  unfold Tmd; positivity
lemma hTm (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    s ^ 2 * Tmd K Q C₁ B₁ (q ^ 2) n d ≤ 18 * P ^ 5 * ((s ^ 3 * t ^ 2 * q) + (s ^ 5 * t ^ 3)) := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hℓ := c.hℓ
  have hK := c.hK
  have hC := c.hC
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hs0 := c.hs0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hE2' := c.hE2'
  have hP1 := c.hP1
  have hQ0 := c.hQ0
  have hQP := c.hQP
  have hd' := c.hd'
  have hn := c.hn
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hsp2 := c.hsp2
  have hspnl := c.hspnl
  have hst := c.hst
  have ht0 := c.ht0
  unfold Tmd
  rw [hspnl, hsp2, hd', hn]
  have e : s ^ 2 * ((2 * Q * (K * (q * s * ℓ) + q ^ 2) +
      Q * (4 * Q ^ 2 * (K * (q ^ 2 * s * ℓ) + 2 * q ^ 2))) / (1 / t ^ 2) +
      E2v C₁ B₁ n d * (2 * Q * (K * q ^ 2 * s ^ 2))) =
      2 * Q * K * ℓ * (s ^ 3 * t ^ 2 * q) + 2 * Q * (q ^ 2 * s ^ 2 * t ^ 2) +
      4 * Q ^ 3 * K * ℓ * (q ^ 2 * s ^ 3 * t ^ 2) + 8 * Q ^ 3 * (q ^ 2 * s ^ 2 * t ^ 2) +
      2 * Q * K * q ^ 2 * s ^ 3 * (E2v C₁ B₁ n d * s) := by
    field_simp <;> ring
  rw [e]
  have m1 := mono hs ht0 hst hq0 hq1 2 2 2 3 2 1 (by norm_num) (by norm_num) (by norm_num)
  have m2 := mono hs ht0 hst hq0 hq1 3 2 2 3 2 1 (by norm_num) (by norm_num) (by norm_num)
  have m3 := mono hs ht0 hst hq0 hq1 5 3 2 5 3 0 (by norm_num) (by norm_num) (by norm_num)
  have e1 : q ^ 2 * s ^ 2 * t ^ 2 ≤ (s ^ 3 * t ^ 2 * q) := by
    calc q ^ 2 * s ^ 2 * t ^ 2 = s ^ 2 * t ^ 2 * q ^ 2 := by ring
      _ ≤ s ^ 3 * t ^ 2 * q ^ 1 := m1
      _ = (s ^ 3 * t ^ 2 * q) := by ring
  have e2 : q ^ 2 * s ^ 3 * t ^ 2 ≤ (s ^ 3 * t ^ 2 * q) := by
    calc q ^ 2 * s ^ 3 * t ^ 2 = s ^ 3 * t ^ 2 * q ^ 2 := by ring
      _ ≤ s ^ 3 * t ^ 2 * q ^ 1 := m2
      _ = (s ^ 3 * t ^ 2 * q) := by ring
  have e3 : q ^ 2 * s ^ 3 * (s ^ 2 * t ^ 3 + t ^ 2) ≤ (s ^ 5 * t ^ 3) + (s ^ 3 * t ^ 2 * q) := by
    have h5 : s ^ 5 * t ^ 3 * q ^ 2 ≤ (s ^ 5 * t ^ 3) := by
      calc s ^ 5 * t ^ 3 * q ^ 2 ≤ s ^ 5 * t ^ 3 * q ^ 0 := m3
        _ = (s ^ 5 * t ^ 3) := by ring
    calc q ^ 2 * s ^ 3 * (s ^ 2 * t ^ 3 + t ^ 2) =
        s ^ 5 * t ^ 3 * q ^ 2 + q ^ 2 * s ^ 3 * t ^ 2 := by ring
      _ ≤ (s ^ 5 * t ^ 3) + (s ^ 3 * t ^ 2 * q) := add_le_add h5 e2
  have hQ3 : Q ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hQ0 hQP 3
  have a1 : 2 * Q * K * ℓ * (s ^ 3 * t ^ 2 * q) ≤ 2 * P ^ 5 * (s ^ 3 * t ^ 2 * q) := by
    have : 2 * Q * K * ℓ ≤ 2 * P * P * P := by gcongr
    have h5 : 2 * P * P * P ≤ 2 * P ^ 5 := by
      have : P ^ 3 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
      have e : 2 * P * P * P = 2 * P ^ 3 := by ring
      linarith
    exact mul_le_mul_of_nonneg_right (le_trans this h5) (by positivity)
  have a2 : 2 * Q * (q ^ 2 * s ^ 2 * t ^ 2) ≤ 2 * P ^ 5 * (s ^ 3 * t ^ 2 * q) := by
    have : P ≤ P ^ 5 := by
      calc P = P ^ 1 := (pow_one P).symm
        _ ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
    have h := mul_le_mul (show 2 * Q ≤ 2 * P ^ 5 by linarith) e1 (by positivity) (by positivity)
    linarith
  have a3 : 4 * Q ^ 3 * K * ℓ * (q ^ 2 * s ^ 3 * t ^ 2) ≤ 4 * P ^ 5 * (s ^ 3 * t ^ 2 * q) := by
    have : 4 * Q ^ 3 * K * ℓ ≤ 4 * P ^ 3 * P * P := by gcongr
    have h5 : 4 * P ^ 3 * P * P = 4 * P ^ 5 := by ring
    exact mul_le_mul (by linarith) e2 (by positivity) (by positivity)
  have a4 : 8 * Q ^ 3 * (q ^ 2 * s ^ 2 * t ^ 2) ≤ 8 * P ^ 5 * (s ^ 3 * t ^ 2 * q) := by
    have : P ^ 3 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
    exact mul_le_mul (by linarith) e1 (by positivity) (by positivity)
  have a5 : 2 * Q * K * q ^ 2 * s ^ 3 * (E2v C₁ B₁ n d * s) ≤ 2 * P ^ 5 * ((s ^ 5 * t ^ 3) + (s ^ 3 * t ^ 2 * q)) := by
    have h1 : 2 * Q * K * q ^ 2 * s ^ 3 * (E2v C₁ B₁ n d * s) ≤
        2 * P * P * (q ^ 2 * s ^ 3 * (P * (s ^ 2 * t ^ 3 + t ^ 2))) := by
      have := mul_le_mul_of_nonneg_left hE2' (show 0 ≤ 2 * Q * K * q ^ 2 * s ^ 3 by positivity)
      calc _ ≤ 2 * Q * K * q ^ 2 * s ^ 3 * (P * (s ^ 2 * t ^ 3 + t ^ 2)) := this
        _ = 2 * Q * K * (q ^ 2 * s ^ 3 * (P * (s ^ 2 * t ^ 3 + t ^ 2))) := by ring
        _ ≤ 2 * P * P * (q ^ 2 * s ^ 3 * (P * (s ^ 2 * t ^ 3 + t ^ 2))) := by gcongr
    have h2 : 2 * P * P * (q ^ 2 * s ^ 3 * (P * (s ^ 2 * t ^ 3 + t ^ 2))) =
        2 * P ^ 3 * (q ^ 2 * s ^ 3 * (s ^ 2 * t ^ 3 + t ^ 2)) := by ring
    have h3 : P ^ 3 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
    have h4 := mul_le_mul (show 2 * P ^ 3 ≤ 2 * P ^ 5 by linarith) e3 (by positivity)
      (by positivity)
    linarith
  have hX12 : 0 ≤ P ^ 5 * (s ^ 5 * t ^ 3) := by positivity
  linarith
lemma hT1 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    d / 4 * Q * (n * (Ebd Q C₁ B₁ n d * Tmd K Q C₁ B₁ (q ^ 2) n d)) ≤
      18 * P ^ 8 * ((s ^ 3 * t ^ 2 * q) + (s ^ 5 * t ^ 3)) := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hEb := c.hEb
  have hP0 := c.hP0
  have hQP := c.hQP
  have hTm := c.hTm
  have hd' := c.hd'
  have hn := c.hn
  rw [hd', hn]
  have e : 1 / t ^ 2 / 4 * Q * (s ^ 2 * (Ebd Q C₁ B₁ n d * Tmd K Q C₁ B₁ (q ^ 2) n d)) =
      Q * (Ebd Q C₁ B₁ n d / t ^ 2) * (s ^ 2 * Tmd K Q C₁ B₁ (q ^ 2) n d) / 4 := by
    field_simp
  rw [e]
  have hEbt : Ebd Q C₁ B₁ n d / t ^ 2 ≤ 4 * P ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; exact hEb
  have h1 : Q * (Ebd Q C₁ B₁ n d / t ^ 2) ≤ P * (4 * P ^ 2) :=
    mul_le_mul hQP hEbt (by positivity) hP0
  have h2 := mul_le_mul h1 hTm (by positivity) (by positivity)
  have : P * (4 * P ^ 2) * (18 * P ^ 5 * ((s ^ 3 * t ^ 2 * q) + (s ^ 5 * t ^ 3))) / 4 = 18 * P ^ 8 * ((s ^ 3 * t ^ 2 * q) + (s ^ 5 * t ^ 3)) := by ring
  linarith
lemma hGR (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    GR K Q n d ≤ 908700 * P ^ 11 * (s * t) := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hC := c.hC
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hP1 := c.hP1
  have hQ0 := c.hQ0
  have hQP := c.hQP
  have hrr0 := c.hrr0
  have hrr2 := c.hrr2
  unfold GR
  have hgam2' : gam K Q n d ≤ 300 * P ^ 5 * rr n d := by
    unfold gam
    have hQ4 : Q ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ hQ0 hQP 4
    calc 300 * Q ^ 4 * (K + 2) * rr n d ≤ 300 * P ^ 4 * P * rr n d := by gcongr
      _ = 300 * P ^ 5 * rr n d := by ring
  have h1 : gam K Q n d + 2 * Q ≤ 302 * P ^ 5 := by
    have : P ≤ P ^ 5 := by
      calc P = P ^ 1 := (pow_one P).symm
        _ ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
    linarith
  have h2 : gam K Q n d * (gam K Q n d + 2 * Q) ≤ 300 * P ^ 5 * rr n d * (302 * P ^ 5) :=
    mul_le_mul hgam2' h1 (by positivity) (by positivity)
  have h3 : 10 * (2 * Q + 1) ^ 3 * rr n d ≤ 10 * (3 * P) ^ 3 * rr n d := by
    gcongr; linarith
  have h4 : P ^ 3 ≤ P ^ 10 := pow_le_pow_right₀ hP1 (by norm_num)
  have h5 : 300 * P ^ 5 * rr n d * (302 * P ^ 5) + 10 * (3 * P) ^ 3 * rr n d ≤
      90870 * P ^ 10 * rr n d := by
    have : 300 * P ^ 5 * rr n d * (302 * P ^ 5) + 10 * (3 * P) ^ 3 * rr n d =
        (90600 * P ^ 10 + 270 * P ^ 3) * rr n d := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ hrr0
    linarith
  have h6 : 90870 * P ^ 10 * rr n d ≤ 90870 * P ^ 10 * (10 * P * (s * t)) :=
    mul_le_mul_of_nonneg_left hrr2 (by positivity)
  have h7 : 90870 * P ^ 10 * (10 * P * (s * t)) = 908700 * P ^ 11 * (s * t) := by ring
  linarith
lemma hGR0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 ≤ GR K Q n d := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  unfold GR; positivity
lemma hT2 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    d / 4 * (n * (n * (GR K Q n d * Ebd Q C₁ B₁ n d ^ 2))) ≤
      3634800 * P ^ 15 * (s ^ 5 * t ^ 3) := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hEb := c.hEb
  have hEb0 := c.hEb0
  have hGR := c.hGR
  have hd' := c.hd'
  have hn := c.hn
  rw [hd', hn]
  have hEb2 : Ebd Q C₁ B₁ n d ^ 2 ≤ (4 * P ^ 2 * t ^ 2) ^ 2 :=
    pow_le_pow_left₀ hEb0 hEb 2
  have h1 : GR K Q n d * Ebd Q C₁ B₁ n d ^ 2 ≤
      908700 * P ^ 11 * (s * t) * (4 * P ^ 2 * t ^ 2) ^ 2 :=
    mul_le_mul hGR hEb2 (by positivity) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / t ^ 2 / 4 * (s ^ 2 * s ^ 2) by positivity)
  have e1 : 1 / t ^ 2 / 4 * (s ^ 2 * (s ^ 2 * (GR K Q n d * Ebd Q C₁ B₁ n d ^ 2))) =
      1 / t ^ 2 / 4 * (s ^ 2 * s ^ 2) * (GR K Q n d * Ebd Q C₁ B₁ n d ^ 2) := by ring
  have e2 : 1 / t ^ 2 / 4 * (s ^ 2 * s ^ 2) *
      (908700 * P ^ 11 * (s * t) * (4 * P ^ 2 * t ^ 2) ^ 2) = 3634800 * P ^ 15 * (s ^ 5 * t ^ 3) := by
    field_simp <;> ring
  rw [e1]; linarith
lemma hsB (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    sBd Q d ≤ 3 * P ^ 2 * t ^ 2 := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hC := c.hC
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hP1 := c.hP1
  have hQ0 := c.hQ0
  have hQP := c.hQP
  have hd' := c.hd'
  unfold sBd; rw [hd']
  have e : (1 + Q * (2 * Q)) / (1 / t ^ 2) = (1 + 2 * Q ^ 2) * t ^ 2 := by field_simp <;> ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
  have a : Q ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hQ0 hQP 2
  have b : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
  linarith
lemma hsB0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 ≤ sBd Q d := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  unfold sBd; positivity
lemma hAb (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    Abd K Q (q ^ 2) n ≤ 3 / 2 * P ^ 4 * (q ^ 2 * s) := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hC := c.hC
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hQ0 := c.hQ0
  have hQP := c.hQP
  have hsnl := c.hsnl
  unfold Abd; rw [hsnl]
  have hQ2 : Q ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hQ0 hQP 2
  calc 3 / 2 * Q ^ 2 * (K + 2) * (q ^ 2 * (s * ℓ)) ≤ 3 / 2 * P ^ 2 * P * (q ^ 2 * (s * P)) := by
        gcongr
    _ = 3 / 2 * P ^ 4 * (q ^ 2 * s) := by ring
lemma hAb0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 ≤ Abd K Q (q ^ 2) n := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  unfold Abd; positivity
lemma hBt (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    Btd K Q (q ^ 2) n ≤ 3 / 4 * P ^ 5 * (q ^ 4 * s ^ 2) := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hAb0 := c.hAb0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hC := c.hC
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hQ0 := c.hQ0
  have hQP := c.hQP
  have hn := c.hn
  unfold Btd; rw [hn]
  have hQ4 : Q ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ hQ0 hQP 4
  calc 3 / 4 * Q ^ 4 * (K * (q ^ 2) ^ 2 * s ^ 2) ≤ 3 / 4 * P ^ 4 * (P * (q ^ 2) ^ 2 * s ^ 2) := by
        gcongr
    _ = 3 / 4 * P ^ 5 * (q ^ 4 * s ^ 2) := by ring
lemma hBt0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 ≤ Btd K Q (q ^ 2) n := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hAb0 := c.hAb0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  unfold Btd; positivity
lemma hdm (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    dmd Q C₁ B₁ n d ≤ 22 * P ^ 3 * (s * t ^ 2) := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hAb0 := c.hAb0
  have hBt0 := c.hBt0
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  have hP1 := c.hP1
  have hrho := c.hrho
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  unfold dmd; rw [hrho]
  have h1 : Q * (2 * Q * (10 * s * ℓ * t ^ 2)) ≤ P * (2 * P * (10 * s * P * t ^ 2)) := by
    gcongr
  have h2 : t ^ 2 ≤ s * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) hs
  have h3 : P ≤ P ^ 3 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
  have h4 : 2 * P * t ^ 2 ≤ 2 * P ^ 3 * (s * t ^ 2) := by
    have := mul_le_mul h3 h2 (sq_nonneg t) (by positivity); linarith
  have e : P * (2 * P * (10 * s * P * t ^ 2)) = 20 * P ^ 3 * (s * t ^ 2) := by ring
  linarith
lemma hdm0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 ≤ dmd Q C₁ B₁ n d := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hAb0 := c.hAb0
  have hBt0 := c.hBt0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  unfold dmd; positivity
lemma hds_c (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    dsd Q C₁ B₁ n d ≤ 530 * P ^ 6 * t ^ 2 := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hAb0 := c.hAb0
  have hBt0 := c.hBt0
  have hdm0 := c.hdm0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have ht1 := c.ht1
  have hP1 := c.hP1
  have hd := c.hd
  have hdm := c.hdm
  have hstt := c.hstt
  have ht0 := c.ht0
  unfold dsd; rw [hd]
  have e : 2 * Q / (1 / t) = 2 * Q * t := by field_simp
  rw [e]
  have h1 : 2 * Q * t + dmd Q C₁ B₁ n d ≤ 24 * P ^ 3 * t := by
    have : s * t ^ 2 ≤ t := by
      calc s * t ^ 2 = (s * t) * t := by ring
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right hstt ht0
        _ = t := one_mul t
    have h3 : P ≤ P ^ 3 := by
      calc P = P ^ 1 := (pow_one P).symm
        _ ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 22 * P ^ 3 by positivity)
    have h4 : 2 * Q * t ≤ 2 * P ^ 3 * t := by gcongr; linarith
    linarith
  have h2 : dmd Q C₁ B₁ n d * (2 * Q * t + dmd Q C₁ B₁ n d) ≤
      22 * P ^ 3 * (s * t ^ 2) * (24 * P ^ 3 * t) :=
    mul_le_mul hdm h1 (by positivity) (by positivity)
  have h3 : 22 * P ^ 3 * (s * t ^ 2) * (24 * P ^ 3 * t) = 528 * P ^ 6 * (s * t * t ^ 2) := by ring
  have h4 : 528 * P ^ 6 * (s * t * t ^ 2) ≤ 528 * P ^ 6 * t ^ 2 := by
    have := mul_le_mul_of_nonneg_right hstt (sq_nonneg t)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 528 * P ^ 6 by positivity)
    linarith
  have h5 : 2 * P * t ^ 2 ≤ 2 * P ^ 6 * t ^ 2 := by
    have : P ≤ P ^ 6 := by
      calc P = P ^ 1 := (pow_one P).symm
        _ ≤ P ^ 6 := pow_le_pow_right₀ hP1 (by norm_num)
    have := mul_le_mul_of_nonneg_right this (sq_nonneg t); linarith
  linarith
lemma hds_f (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    s * dsd Q C₁ B₁ n d ≤ 529 * P ^ 6 * (s ^ 2 * t ^ 3 + t ^ 2) := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hAb0 := c.hAb0
  have hBt0 := c.hBt0
  have hdm0 := c.hdm0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have ht1 := c.ht1
  have hP1 := c.hP1
  have hd := c.hd
  have hdm := c.hdm
  have hs0 := c.hs0
  have hstt := c.hstt
  have ht0 := c.ht0
  unfold dsd; rw [hd]
  have e : 2 * Q / (1 / t) = 2 * Q * t := by field_simp
  rw [e]
  have h1 : 2 * Q * t + dmd Q C₁ B₁ n d ≤ 24 * P ^ 3 * t := by
    have : s * t ^ 2 ≤ t := by
      calc s * t ^ 2 = (s * t) * t := by ring
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right hstt ht0
        _ = t := one_mul t
    have h3 : P ≤ P ^ 3 := by
      calc P = P ^ 1 := (pow_one P).symm
        _ ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 22 * P ^ 3 by positivity)
    have h4 : 2 * Q * t ≤ 2 * P ^ 3 * t := by gcongr; linarith
    linarith
  have h2 : dmd Q C₁ B₁ n d * (2 * Q * t + dmd Q C₁ B₁ n d) ≤
      22 * P ^ 3 * (s * t ^ 2) * (24 * P ^ 3 * t) :=
    mul_le_mul hdm h1 (by positivity) (by positivity)
  have h3 : s * (22 * P ^ 3 * (s * t ^ 2) * (24 * P ^ 3 * t)) = 528 * P ^ 6 * (s ^ 2 * t ^ 3) := by
    ring
  have h4 := mul_le_mul_of_nonneg_left h2 hs0.le
  have h5 : P ≤ P ^ 6 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 6 := pow_le_pow_right₀ hP1 (by norm_num)
  have h6 : P * (s ^ 2 * t ^ 3 + t ^ 2) ≤ P ^ 6 * (s ^ 2 * t ^ 3 + t ^ 2) :=
    mul_le_mul_of_nonneg_right h5 (by positivity)
  have h7 : 0 ≤ s ^ 2 * t ^ 3 := by positivity
  have e2 : s * (E2v C₁ B₁ n d + dmd Q C₁ B₁ n d * (2 * Q * t + dmd Q C₁ B₁ n d)) =
      E2v C₁ B₁ n d * s + s * (dmd Q C₁ B₁ n d * (2 * Q * t + dmd Q C₁ B₁ n d)) := by ring
  rw [e2]
  have h8 : 0 ≤ P ^ 6 * t ^ 2 := by positivity
  linarith
lemma hds0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 ≤ dsd Q C₁ B₁ n d := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hAb0 := c.hAb0
  have hBt0 := c.hBt0
  have hdm0 := c.hdm0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  unfold dsd; positivity
lemma hUM (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    UMd K Q C₁ B₁ n d ≤ 3500 * P ^ 8 := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hAb0 := c.hAb0
  have hBt0 := c.hBt0
  have hdm0 := c.hdm0
  have hds0 := c.hds0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hC := c.hC
  have hKP := c.hKP
  have hP0P := c.hP0P
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hKP' := c.hKP'
  have ht1 := c.ht1
  have hE1t2 := c.hE1t2
  have hP0 := c.hP0
  have hP1 := c.hP1
  have hQ0 := c.hQ0
  have hQP := c.hQP
  have hd := c.hd
  have hgam1 := c.hgam1
  have hrho := c.hrho
  have hstt := c.hstt
  have hℓP := c.hℓP
  unfold UMd; rw [hd, hrho]
  have e : 1 / t / 2 * (2 * Q * (10 * s * ℓ * t ^ 2) * (Q * Q) + E1v C₁ B₁ n d * Q +
      gam K Q n d * (Q * (1 / (1 / t) + 2 * Q * (10 * s * ℓ * t ^ 2)) + E1v C₁ B₁ n d)) =
      (2 * Q ^ 3 * (10 * ℓ * (s * t)) + Q * (E1v C₁ B₁ n d * (1 / t)) +
        gam K Q n d * (Q * (1 + 2 * Q * (10 * ℓ * (s * t))) + E1v C₁ B₁ n d * (1 / t))) / 2 := by
    field_simp <;> ring
  rw [e]
  have h1 : 10 * ℓ * (s * t) ≤ 10 * P := by
    have := mul_le_mul hℓP hstt (by positivity) hP0; linarith
  have hQ3 : Q ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hQ0 hQP 3
  have a1 : 2 * Q ^ 3 * (10 * ℓ * (s * t)) ≤ 2 * P ^ 3 * (10 * P) := by gcongr
  have a2 : Q * (E1v C₁ B₁ n d * (1 / t)) ≤ P * (2 * P) := by
    apply mul_le_mul hQP hE1t2 (by positivity) hP0
  have a3 : Q * (1 + 2 * Q * (10 * ℓ * (s * t))) + E1v C₁ B₁ n d * (1 / t) ≤
      P * (1 + 2 * P * (10 * P)) + 2 * P := by
    have : Q * (1 + 2 * Q * (10 * ℓ * (s * t))) ≤ P * (1 + 2 * P * (10 * P)) := by gcongr
    linarith
  have a4 : gam K Q n d * (Q * (1 + 2 * Q * (10 * ℓ * (s * t))) + E1v C₁ B₁ n d * (1 / t)) ≤
      300 * P ^ 5 * (P * (1 + 2 * P * (10 * P)) + 2 * P) :=
    mul_le_mul hgam1 a3 (by positivity) (by positivity)
  have hP2 : P ^ 2 ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP4 : P ^ 4 ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by norm_num)
  have hP6 : P ^ 6 ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by norm_num)
  have e2 : 2 * P ^ 3 * (10 * P) + P * (2 * P) + 300 * P ^ 5 * (P * (1 + 2 * P * (10 * P)) + 2 * P) =
      20 * P ^ 4 + 2 * P ^ 2 + 900 * P ^ 6 + 6000 * P ^ 8 := by ring
  have : (2 * P ^ 3 * (10 * P) + P * (2 * P) + 300 * P ^ 5 * (P * (1 + 2 * P * (10 * P)) + 2 * P))
      / 2 ≤ 3500 * P ^ 8 := by
    have : 0 ≤ P ^ 8 := by positivity
    rw [e2]; linarith
  have := add_le_add (add_le_add a1 a2) a4
  linarith
lemma hUM0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 ≤ UMd K Q C₁ B₁ n d := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hAb0 := c.hAb0
  have hBt0 := c.hBt0
  have hdm0 := c.hdm0
  have hds0 := c.hds0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  unfold UMd; positivity
lemma hSU (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    SUd K Q C₁ B₁ (q ^ 2) n d ≤ 64000 * P ^ 10 * (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2) := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hAb0 := c.hAb0
  have hBt0 := c.hBt0
  have hdm0 := c.hdm0
  have hds0 := c.hds0
  have hUM0 := c.hUM0
  have hℓ := c.hℓ
  have hK := c.hK
  have hC := c.hC
  have hKP := c.hKP
  have hP0P := c.hP0P
  have hs0 := c.hs0
  have hKP' := c.hKP'
  have ht1 := c.ht1
  have hE1t := c.hE1t
  have hP0 := c.hP0
  have hP1 := c.hP1
  have hQ0 := c.hQ0
  have hQP := c.hQP
  have hd := c.hd
  have hgam2 := c.hgam2
  have hn := c.hn
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hrho := c.hrho
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hst := c.hst
  have hstt := c.hstt
  have ht0 := c.ht0
  have hℓP := c.hℓP
  unfold SUd; rw [hd, hrho, hn]
  have e : 1 / t / 2 * (2 * Q * (10 * s * ℓ * t ^ 2) * (3 * Q ^ 2 * (K * (q ^ 2) ^ 2 * s ^ 2)) +
      E1v C₁ B₁ n d * (2 * Q * (K * q ^ 2 * s ^ 2)) +
      gam K Q n d * (2 * Q * (K * q ^ 2 * s ^ 2) * (1 / (1 / t) + 2 * Q * (10 * s * ℓ * t ^ 2)) +
        s ^ 2 * E1v C₁ B₁ n d)) =
      (60 * Q ^ 3 * K * ℓ * q ^ 4 * s ^ 3 * t + 2 * Q * K * q ^ 2 * s ^ 2 * (E1v C₁ B₁ n d * (1 / t)) +
        gam K Q n d * (2 * Q * K * q ^ 2 * s ^ 2 * (1 + 2 * Q * (10 * ℓ * (s * t))) +
          s ^ 2 * (E1v C₁ B₁ n d * (1 / t)))) / 2 := by
    field_simp <;> ring
  rw [e]
  have hQ3 : Q ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hQ0 hQP 3
  have hq4 : q ^ 4 ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1 (by norm_num)
  have a1 : 60 * Q ^ 3 * K * ℓ * q ^ 4 * s ^ 3 * t ≤ 60 * P ^ 10 * (q ^ 2 * s ^ 3 * t) := by
    have h1 : 60 * Q ^ 3 * K * ℓ ≤ 60 * P ^ 3 * P * P := by gcongr
    have h2 : 60 * P ^ 3 * P * P ≤ 60 * P ^ 10 := by
      have : P ^ 5 ≤ P ^ 10 := pow_le_pow_right₀ hP1 (by norm_num)
      have e : 60 * P ^ 3 * P * P = 60 * P ^ 5 := by ring
      linarith
    have h3 : q ^ 4 * s ^ 3 * t ≤ q ^ 2 * s ^ 3 * t := by
      have := mul_le_mul_of_nonneg_right hq4 (show 0 ≤ s ^ 3 * t by positivity)
      calc q ^ 4 * s ^ 3 * t = q ^ 4 * (s ^ 3 * t) := by ring
        _ ≤ q ^ 2 * (s ^ 3 * t) := this
        _ = _ := by ring
    calc 60 * Q ^ 3 * K * ℓ * q ^ 4 * s ^ 3 * t = (60 * Q ^ 3 * K * ℓ) * (q ^ 4 * s ^ 3 * t) := by
          ring
      _ ≤ (60 * P ^ 10) * (q ^ 2 * s ^ 3 * t) :=
          mul_le_mul (le_trans h1 h2) h3 (by positivity) (by positivity)
      _ = _ := by ring
  have a2 : 2 * Q * K * q ^ 2 * s ^ 2 * (E1v C₁ B₁ n d * (1 / t)) ≤
      4 * P ^ 10 * (q ^ 2 * s ^ 3 * t) := by
    have h1 : 2 * Q * K * q ^ 2 * s ^ 2 * (E1v C₁ B₁ n d * (1 / t)) ≤
        2 * P * P * q ^ 2 * s ^ 2 * (P * (s ^ 2 * t ^ 2 + t)) := by gcongr
    have h2 : s ^ 2 * t ^ 2 + t ≤ 2 * (s * t) := by
      have : s ^ 2 * t ^ 2 ≤ s * t := by
        rw [show s ^ 2 * t ^ 2 = (s * t) * (s * t) by ring]
        exact mul_le_of_le_one_left (by positivity) hstt
      have : t ≤ s * t := le_mul_of_one_le_left ht0 hs
      linarith
    have h3 : 2 * P * P * q ^ 2 * s ^ 2 * (P * (s ^ 2 * t ^ 2 + t)) ≤
        2 * P * P * q ^ 2 * s ^ 2 * (P * (2 * (s * t))) := by gcongr
    have h4 : 2 * P * P * q ^ 2 * s ^ 2 * (P * (2 * (s * t))) = 4 * P ^ 3 * (q ^ 2 * s ^ 3 * t) := by
      ring
    have h5 : P ^ 3 ≤ P ^ 10 := pow_le_pow_right₀ hP1 (by norm_num)
    have h6 : 4 * P ^ 3 * (q ^ 2 * s ^ 3 * t) ≤ 4 * P ^ 10 * (q ^ 2 * s ^ 3 * t) := by
      gcongr
    linarith
  have a3 : gam K Q n d * (2 * Q * K * q ^ 2 * s ^ 2 * (1 + 2 * Q * (10 * ℓ * (s * t))) +
        s ^ 2 * (E1v C₁ B₁ n d * (1 / t))) ≤
      126000 * P ^ 10 * (q ^ 2 * s ^ 3 * t) + 6000 * P ^ 10 * (s ^ 3 * t ^ 2) := by
    have h1 : 10 * ℓ * (s * t) ≤ 10 * P := by
      have := mul_le_mul hℓP hstt (by positivity) hP0; linarith
    have h2 : 2 * Q * K * q ^ 2 * s ^ 2 * (1 + 2 * Q * (10 * ℓ * (s * t))) ≤
        2 * P * P * q ^ 2 * s ^ 2 * (1 + 2 * P * (10 * P)) := by gcongr
    have h3 : 1 + 2 * P * (10 * P) ≤ 21 * P ^ 2 := by
      have b : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
      have e : 2 * P * (10 * P) = 20 * P ^ 2 := by ring
      linarith
    have h4 : s ^ 2 * (E1v C₁ B₁ n d * (1 / t)) ≤ s ^ 2 * (P * (s ^ 2 * t ^ 2 + t)) :=
      mul_le_mul_of_nonneg_left hE1t (by positivity)
    have h5 : 2 * Q * K * q ^ 2 * s ^ 2 * (1 + 2 * Q * (10 * ℓ * (s * t))) +
        s ^ 2 * (E1v C₁ B₁ n d * (1 / t)) ≤
        2 * P * P * q ^ 2 * s ^ 2 * (21 * P ^ 2) + s ^ 2 * (P * (s ^ 2 * t ^ 2 + t)) := by
      have : 2 * P * P * q ^ 2 * s ^ 2 * (1 + 2 * P * (10 * P)) ≤
          2 * P * P * q ^ 2 * s ^ 2 * (21 * P ^ 2) := by gcongr
      linarith
    have h6 := mul_le_mul hgam2 h5 (by positivity) (by positivity)
    have e : 3000 * P ^ 6 * (s * t) * (2 * P * P * q ^ 2 * s ^ 2 * (21 * P ^ 2) +
        s ^ 2 * (P * (s ^ 2 * t ^ 2 + t))) =
        126000 * P ^ 10 * (q ^ 2 * s ^ 3 * t) + 3000 * P ^ 7 * (s ^ 5 * t ^ 3 + s ^ 3 * t ^ 2) := by
      ring
    have h7 : s ^ 5 * t ^ 3 ≤ s ^ 3 * t ^ 2 := by
      have := mono hs ht0 hst hq0 hq1 5 3 0 3 2 0 (by norm_num) (by norm_num) (by norm_num)
      simpa using this
    have h8 : P ^ 7 ≤ P ^ 10 := pow_le_pow_right₀ hP1 (by norm_num)
    have h9 : 3000 * P ^ 7 * (s ^ 5 * t ^ 3 + s ^ 3 * t ^ 2) ≤ 6000 * P ^ 10 * (s ^ 3 * t ^ 2) := by
      have : s ^ 5 * t ^ 3 + s ^ 3 * t ^ 2 ≤ 2 * (s ^ 3 * t ^ 2) := by linarith
      have h10 := mul_le_mul h8 this (by positivity) (by positivity)
      linarith
    linarith
  have hY1 : 0 ≤ q ^ 2 * s ^ 3 * t := by positivity
  have hY2 : 0 ≤ s ^ 3 * t ^ 2 := by positivity
  have z1 : 0 ≤ P ^ 10 * (q ^ 2 * s ^ 3 * t) := by positivity
  have z2 : 0 ≤ P ^ 10 * (s ^ 3 * t ^ 2) := by positivity
  linarith
lemma hSU0 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    0 ≤ SUd K Q C₁ B₁ (q ^ 2) n d := by
  have hst3 := c.hst3
  have hE1' := c.hE1'
  have hE2' := c.hE2'
  have hE1c := c.hE1c
  have hE2c := c.hE2c
  have hE1t := c.hE1t
  have hE1t2 := c.hE1t2
  have hgam1 := c.hgam1
  have hgam2 := c.hgam2
  have hrr1 := c.hrr1
  have hrr2 := c.hrr2
  have hE10 := c.hE10
  have hE20 := c.hE20
  have hrr0 := c.hrr0
  have hgam0 := c.hgam0
  have hEb0 := c.hEb0
  have hTm0 := c.hTm0
  have hGR0 := c.hGR0
  have hsB0 := c.hsB0
  have hAb0 := c.hAb0
  have hBt0 := c.hBt0
  have hdm0 := c.hdm0
  have hds0 := c.hds0
  have hUM0 := c.hUM0
  have hs := c.hs
  have ht := c.ht
  have hrho0 := rho_nonneg n d
  have hℓ := c.hℓ
  have hK := c.hK
  have hQ0 := c.hQ0
  have hC := c.hC
  have hQP := c.hQP
  have hKP := c.hKP
  have hℓP := c.hℓP
  have hP0P := c.hP0P
  have hP1 := c.hP1
  have hq0 := c.hq0
  have hq1 := c.hq1
  have hst := c.hst
  have hs0 := c.hs0
  have ht0 := c.ht0
  have hP0 := c.hP0
  have hKP' := c.hKP'
  have hstt := c.hstt
  have ht1 := c.ht1
  unfold SUd; positivity
lemma hSUY (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    s ^ 2 * t ^ 2 * (SUd K Q C₁ B₁ (q ^ 2) n d) ≤ 64000 * P ^ 10 * (2 * (s ^ 5 * t ^ 3)) := by
  have h := mul_le_mul_of_nonneg_left c.hSU (show 0 ≤ s ^ 2 * t ^ 2 by positivity)
  have m := mY1 c.hs c.ht0 c.hst c.hq0 c.hq1
  have hP : 0 ≤ 64000 * P ^ 10 := by have := c.hP0; positivity
  calc _ ≤ s ^ 2 * t ^ 2 * (64000 * P ^ 10 * (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2)) := h
    _ = 64000 * P ^ 10 * (s ^ 2 * t ^ 2 * (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left m hP
lemma hSUY2 (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    s ^ 2 * t ^ 2 * (SUd K Q C₁ B₁ (q ^ 2) n d) ^ 2 ≤
      64000 ^ 2 * P ^ 20 * (2 * (s ^ 6 * t ^ 3 * q ^ 4) + 2 * (s ^ 5 * t ^ 3)) := by
  have h2 : (SUd K Q C₁ B₁ (q ^ 2) n d) ^ 2 ≤ (64000 * P ^ 10 * (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2)) ^ 2 :=
    pow_le_pow_left₀ c.hSU0 c.hSU 2
  have h := mul_le_mul_of_nonneg_left h2 (show 0 ≤ s ^ 2 * t ^ 2 by positivity)
  have m := mY2 c.hs c.ht0 c.hst c.hq0 c.hq1
  have hP : 0 ≤ 64000 ^ 2 * P ^ 20 := by have := c.hP0; positivity
  calc _ ≤ s ^ 2 * t ^ 2 * (64000 * P ^ 10 * (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2)) ^ 2 := h
    _ = 64000 ^ 2 * P ^ 20 * (s ^ 2 * t ^ 2 * (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left m hP
lemma hSUAb (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    s ^ 2 * t ^ 2 * (SUd K Q C₁ B₁ (q ^ 2) n d) * Abd K Q (q ^ 2) n ≤
      64000 * P ^ 10 * (3 / 2 * P ^ 4) * (s ^ 6 * t ^ 3 * q ^ 4 + s ^ 5 * t ^ 3) := by
  have hP0 := c.hP0
  have h1 : s ^ 2 * t ^ 2 * (SUd K Q C₁ B₁ (q ^ 2) n d) * Abd K Q (q ^ 2) n ≤
      s ^ 2 * t ^ 2 * (64000 * P ^ 10 * (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2)) *
        (3 / 2 * P ^ 4 * (q ^ 2 * s)) := by
    have := c.hSU; have := c.hAb; have := c.hSU0; have := c.hAb0
    have := c.hs0; have := c.ht0; have := c.hq0
    gcongr
  have m := mY3 c.hs c.ht0 c.hst c.hq0 c.hq1
  have hP : 0 ≤ 64000 * P ^ 10 * (3 / 2 * P ^ 4) := by positivity
  calc _ ≤ _ := h1
    _ = 64000 * P ^ 10 * (3 / 2 * P ^ 4) *
        (s ^ 2 * t ^ 2 * (q ^ 2 * s) * (q ^ 2 * s ^ 3 * t + s ^ 3 * t ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left m hP
lemma hdsAb (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    s ^ 2 * dsd Q C₁ B₁ n d * (Abd K Q (q ^ 2) n ^ 2 + Btd K Q (q ^ 2) n) ≤
      529 * P ^ 6 * (9 / 4 * P ^ 8 + 3 / 4 * P ^ 5) *
        (s ^ 5 * t ^ 3 + s ^ 3 * t ^ 2 * q) := by
  have hP0 := c.hP0
  have hs0 := c.hs0
  have hAb2 : Abd K Q (q ^ 2) n ^ 2 ≤ (3 / 2 * P ^ 4 * (q ^ 2 * s)) ^ 2 :=
    pow_le_pow_left₀ c.hAb0 c.hAb 2
  have hsum : Abd K Q (q ^ 2) n ^ 2 + Btd K Q (q ^ 2) n ≤
      (9 / 4 * P ^ 8 + 3 / 4 * P ^ 5) * (q ^ 4 * s ^ 2) := by
    have := c.hBt
    have e : (3 / 2 * P ^ 4 * (q ^ 2 * s)) ^ 2 = 9 / 4 * P ^ 8 * (q ^ 4 * s ^ 2) := by ring
    nlinarith
  have hsum0 : 0 ≤ Abd K Q (q ^ 2) n ^ 2 + Btd K Q (q ^ 2) n := by
    have := c.hBt0; positivity
  have h1 : s ^ 2 * dsd Q C₁ B₁ n d * (Abd K Q (q ^ 2) n ^ 2 + Btd K Q (q ^ 2) n) =
      s * (s * dsd Q C₁ B₁ n d) * (Abd K Q (q ^ 2) n ^ 2 + Btd K Q (q ^ 2) n) := by ring
  have h2 : s * (s * dsd Q C₁ B₁ n d) * (Abd K Q (q ^ 2) n ^ 2 + Btd K Q (q ^ 2) n) ≤
      s * (529 * P ^ 6 * (s ^ 2 * t ^ 3 + t ^ 2)) *
        ((9 / 4 * P ^ 8 + 3 / 4 * P ^ 5) * (q ^ 4 * s ^ 2)) := by
    have := c.hds_f; have := c.hds0; have := c.ht0
    gcongr
  have m := mF c.hs c.ht0 c.hst c.hq0 c.hq1
  have hP : 0 ≤ 529 * P ^ 6 * (9 / 4 * P ^ 8 + 3 / 4 * P ^ 5) := by positivity
  rw [h1]
  calc _ ≤ _ := h2
    _ = 529 * P ^ 6 * (9 / 4 * P ^ 8 + 3 / 4 * P ^ 5) *
        (q ^ 4 * (s ^ 5 * t ^ 3) + q ^ 4 * (s ^ 3 * t ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left m hP
end Sc
lemma Dl_le (Dd SU UM Ab Bt sB Q s : ℝ) (hDd : 0 ≤ Dd) (hsB : 0 ≤ sB) :
    s ^ 2 * (2 * Dd * ((Ab + SU) ^ 2 + 2 * Bt + 2 * UM * SU) +
      2 * sB * (SU * (2 * Ab + SU) + (UM + Q ^ 2) * SU)) ≤
    4 * (s ^ 2 * Dd * (Ab ^ 2 + Bt)) + 4 * (s ^ 2 * Dd) * SU ^ 2 + 4 * (s ^ 2 * Dd) * UM * SU +
      4 * sB * (s ^ 2 * SU * Ab) + 2 * sB * (s ^ 2 * SU ^ 2) + 2 * sB * (UM + Q ^ 2) * (s ^ 2 * SU) := by
  have h1 : (Ab + SU) ^ 2 ≤ 2 * Ab ^ 2 + 2 * SU ^ 2 := by nlinarith [sq_nonneg (Ab - SU)]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * s ^ 2 * Dd by positivity)
  have e1 : s ^ 2 * (2 * Dd * ((Ab + SU) ^ 2 + 2 * Bt + 2 * UM * SU) +
      2 * sB * (SU * (2 * Ab + SU) + (UM + Q ^ 2) * SU)) =
      2 * s ^ 2 * Dd * (Ab + SU) ^ 2 + (4 * (s ^ 2 * Dd * Bt) + 4 * (s ^ 2 * Dd) * UM * SU +
      4 * sB * (s ^ 2 * SU * Ab) + 2 * sB * (s ^ 2 * SU ^ 2) + 2 * sB * (UM + Q ^ 2) * (s ^ 2 * SU)) := by
    ring
  have e2 : 4 * (s ^ 2 * Dd * (Ab ^ 2 + Bt)) + 4 * (s ^ 2 * Dd) * SU ^ 2 + 4 * (s ^ 2 * Dd) * UM * SU +
      4 * sB * (s ^ 2 * SU * Ab) + 2 * sB * (s ^ 2 * SU ^ 2) + 2 * sB * (UM + Q ^ 2) * (s ^ 2 * SU) =
      2 * s ^ 2 * Dd * (2 * Ab ^ 2 + 2 * SU ^ 2) + (4 * (s ^ 2 * Dd * Bt) +
      4 * (s ^ 2 * Dd) * UM * SU + 4 * sB * (s ^ 2 * SU * Ab) + 2 * sB * (s ^ 2 * SU ^ 2) +
      2 * sB * (UM + Q ^ 2) * (s ^ 2 * SU)) := by ring
  rw [e1, e2]; linarith
set_option maxHeartbeats 1000000 in
lemma err_le (K Q C₁ : ℝ) (B₁ : ℕ) (n d : ℕ) (s t q ℓ P P0 : ℝ)
    (c : Sc K Q C₁ B₁ n d s t q ℓ P P0) :
    d / 4 * Q * (n * (Ebd Q C₁ B₁ n d * Tmd K Q C₁ B₁ (q ^ 2) n d)) +
        d / 4 * (n * (n * (GR K Q n d * Ebd Q C₁ B₁ n d ^ 2))) +
        n * Dlt K Q C₁ B₁ (q ^ 2) n d ≤
      10 ^ 15 * P ^ 30 * (s ^ 3 * t ^ 2 * q + s ^ 5 * t ^ 3 + s ^ 6 * t ^ 3 * q ^ 4) := by
  have hP1 := c.hP1
  have hP0 := c.hP0
  have hQ0 := c.hQ0
  have hQP := c.hQP
  have hT1 := c.hT1
  have hT2 := c.hT2
  set X1 := s ^ 3 * t ^ 2 * q with hX1
  set X2 := s ^ 5 * t ^ 3 with hX2
  set X3 := s ^ 6 * t ^ 3 * q ^ 4 with hX3
  have hX10 : 0 ≤ X1 := by have := c.hq0; have := c.ht0; have := c.hs0; positivity
  have hX20 : 0 ≤ X2 := by have := c.ht0; have := c.hs0; positivity
  have hX30 : 0 ≤ X3 := by have := c.ht0; have := c.hs0; positivity
  have hDl : n * Dlt K Q C₁ B₁ (q ^ 2) n d ≤
      4 * (s ^ 2 * dsd Q C₁ B₁ n d * (Abd K Q (q ^ 2) n ^ 2 + Btd K Q (q ^ 2) n)) +
      4 * (s ^ 2 * dsd Q C₁ B₁ n d) * SUd K Q C₁ B₁ (q ^ 2) n d ^ 2 +
      4 * (s ^ 2 * dsd Q C₁ B₁ n d) * UMd K Q C₁ B₁ n d * SUd K Q C₁ B₁ (q ^ 2) n d +
      4 * sBd Q d * (s ^ 2 * SUd K Q C₁ B₁ (q ^ 2) n d * Abd K Q (q ^ 2) n) +
      2 * sBd Q d * (s ^ 2 * SUd K Q C₁ B₁ (q ^ 2) n d ^ 2) +
      2 * sBd Q d * (UMd K Q C₁ B₁ n d + Q ^ 2) * (s ^ 2 * SUd K Q C₁ B₁ (q ^ 2) n d) := by
    unfold Dlt; rw [c.hn]
    exact Dl_le _ _ _ _ _ _ Q s c.hds0 c.hsB0
  have hds_c := c.hds_c
  have hsB := c.hsB
  have hUM := c.hUM
  have hSU0 := c.hSU0
  have hUM0 := c.hUM0
  have hsB0 := c.hsB0
  have hds0 := c.hds0
  have k1 := c.hdsAb
  have hY1 := c.hSUY
  have hY2 := c.hSUY2
  have hY3 := c.hSUAb
  set SU := SUd K Q C₁ B₁ (q ^ 2) n d
  set UM := UMd K Q C₁ B₁ n d
  set Dd := dsd Q C₁ B₁ n d
  set sB := sBd Q d
  have hDd : s ^ 2 * Dd ≤ 530 * P ^ 6 * (s ^ 2 * t ^ 2) := by
    have := mul_le_mul_of_nonneg_left hds_c (show 0 ≤ s ^ 2 by positivity)
    linarith
  have k2 : 4 * (s ^ 2 * Dd) * SU ^ 2 ≤ 4 * (530 * P ^ 6) *
      (64000 ^ 2 * P ^ 20 * (2 * X3 + 2 * X2)) := by
    have h := mul_le_mul_of_nonneg_right hDd (sq_nonneg SU)
    have e : 530 * P ^ 6 * (s ^ 2 * t ^ 2) * SU ^ 2 = 530 * P ^ 6 * (s ^ 2 * t ^ 2 * SU ^ 2) := by ring
    have h2 := mul_le_mul_of_nonneg_left hY2 (show 0 ≤ 530 * P ^ 6 by positivity)
    linarith
  have k3 : 4 * (s ^ 2 * Dd) * UM * SU ≤ 4 * (530 * P ^ 6) * (3500 * P ^ 8) *
      (64000 * P ^ 10 * (2 * X2)) := by
    have h := mul_le_mul_of_nonneg_right hDd (show 0 ≤ UM * SU by positivity)
    have h2 : s ^ 2 * t ^ 2 * SU * UM ≤ 64000 * P ^ 10 * (2 * X2) * (3500 * P ^ 8) :=
      mul_le_mul hY1 hUM hUM0 (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 530 * P ^ 6 by positivity)
    linarith
  have k4 : 4 * sB * (s ^ 2 * SU * Abd K Q (q ^ 2) n) ≤ 4 * (3 * P ^ 2) *
      (64000 * P ^ 10 * (3 / 2 * P ^ 4) * (X3 + X2)) := by
    have h : sB * (s ^ 2 * SU * Abd K Q (q ^ 2) n) ≤ 3 * P ^ 2 *
        (s ^ 2 * t ^ 2 * SU * Abd K Q (q ^ 2) n) := by
      have := mul_le_mul_of_nonneg_right hsB (show 0 ≤ s ^ 2 * SU * Abd K Q (q ^ 2) n by
        have := c.hAb0; positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_left hY3 (show 0 ≤ 3 * P ^ 2 by positivity)
    linarith
  have k5 : 2 * sB * (s ^ 2 * SU ^ 2) ≤ 2 * (3 * P ^ 2) *
      (64000 ^ 2 * P ^ 20 * (2 * X3 + 2 * X2)) := by
    have h : sB * (s ^ 2 * SU ^ 2) ≤ 3 * P ^ 2 * (s ^ 2 * t ^ 2 * SU ^ 2) := by
      have := mul_le_mul_of_nonneg_right hsB (show 0 ≤ s ^ 2 * SU ^ 2 by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_left hY2 (show 0 ≤ 3 * P ^ 2 by positivity)
    linarith
  have k6 : 2 * sB * (UM + Q ^ 2) * (s ^ 2 * SU) ≤ 2 * (3 * P ^ 2) * (3501 * P ^ 8) *
      (64000 * P ^ 10 * (2 * X2)) := by
    have hUQ : UM + Q ^ 2 ≤ 3501 * P ^ 8 := by
      have : Q ^ 2 ≤ P ^ 8 :=
        le_trans (pow_le_pow_left₀ hQ0 hQP 2) (pow_le_pow_right₀ hP1 (by norm_num))
      linarith
    have h : sB * (UM + Q ^ 2) * (s ^ 2 * SU) ≤ 3 * P ^ 2 * (3501 * P ^ 8) *
        (s ^ 2 * t ^ 2 * SU) := by
      have a := mul_le_mul hsB hUQ (by positivity) (by positivity)
      have b := mul_le_mul_of_nonneg_right a (show 0 ≤ s ^ 2 * SU by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_left hY1 (show 0 ≤ 3 * P ^ 2 * (3501 * P ^ 8) by positivity)
    linarith
  have p30 : ∀ a : ℕ, a ≤ 30 → P ^ a ≤ P ^ 30 := fun a ha => pP hP1 ha
  have hS0 : 0 ≤ X1 + X2 + X3 := by positivity
  have pa : ∀ a : ℕ, a ≤ 30 → P ^ a * (X1 + X2 + X3) ≤ P ^ 30 * (X1 + X2 + X3) :=
    fun a ha => mul_le_mul_of_nonneg_right (p30 a ha) hS0
  have q8 := pa 8 (by norm_num)
  have q15 := pa 15 (by norm_num)
  have q14 := pa 14 (by norm_num)
  have q11 := pa 11 (by norm_num)
  have q26 := pa 26 (by norm_num)
  have q24 := pa 24 (by norm_num)
  have q16 := pa 16 (by norm_num)
  have q22 := pa 22 (by norm_num)
  have q20 := pa 20 (by norm_num)
  have hPS : 0 ≤ P ^ 30 * (X1 + X2 + X3) := by positivity
  have r1 : P ^ 8 * (X1 + X2) ≤ P ^ 8 * (X1 + X2 + X3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have r2 : P ^ 15 * X2 ≤ P ^ 15 * (X1 + X2 + X3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have r3 : P ^ 14 * (X2 + X1) ≤ P ^ 14 * (X1 + X2 + X3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have r4 : P ^ 11 * (X2 + X1) ≤ P ^ 11 * (X1 + X2 + X3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have r5 : P ^ 26 * (2 * X3 + 2 * X2) ≤ 2 * (P ^ 26 * (X1 + X2 + X3)) := by
    have := mul_le_mul_of_nonneg_left (show 2 * X3 + 2 * X2 ≤ 2 * (X1 + X2 + X3) by linarith)
      (show 0 ≤ P ^ 26 by positivity)
    linarith
  have r6 : P ^ 24 * (2 * X2) ≤ 2 * (P ^ 24 * (X1 + X2 + X3)) := by
    have := mul_le_mul_of_nonneg_left (show 2 * X2 ≤ 2 * (X1 + X2 + X3) by linarith)
      (show 0 ≤ P ^ 24 by positivity)
    linarith
  have r7 : P ^ 16 * (X3 + X2) ≤ P ^ 16 * (X1 + X2 + X3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have r8 : P ^ 22 * (2 * X3 + 2 * X2) ≤ 2 * (P ^ 22 * (X1 + X2 + X3)) := by
    have := mul_le_mul_of_nonneg_left (show 2 * X3 + 2 * X2 ≤ 2 * (X1 + X2 + X3) by linarith)
      (show 0 ≤ P ^ 22 by positivity)
    linarith
  have r9 : P ^ 20 * (2 * X2) ≤ 2 * (P ^ 20 * (X1 + X2 + X3)) := by
    have := mul_le_mul_of_nonneg_left (show 2 * X2 ≤ 2 * (X1 + X2 + X3) by linarith)
      (show 0 ≤ P ^ 20 by positivity)
    linarith
  have k1' : 4 * (s ^ 2 * Dd * (Abd K Q (q ^ 2) n ^ 2 + Btd K Q (q ^ 2) n)) ≤
      4 * 529 * (9 / 4) * (P ^ 14 * (X2 + X1)) + 4 * 529 * (3 / 4) * (P ^ 11 * (X2 + X1)) := by
    have e : 529 * P ^ 6 * (9 / 4 * P ^ 8 + 3 / 4 * P ^ 5) * (X2 + X1) =
        529 * (9 / 4) * (P ^ 14 * (X2 + X1)) + 529 * (3 / 4) * (P ^ 11 * (X2 + X1)) := by ring
    linarith
  have k2' : 4 * (530 * P ^ 6) * (64000 ^ 2 * P ^ 20 * (2 * X3 + 2 * X2)) =
      4 * 530 * 64000 ^ 2 * (P ^ 26 * (2 * X3 + 2 * X2)) := by ring
  have k3' : 4 * (530 * P ^ 6) * (3500 * P ^ 8) * (64000 * P ^ 10 * (2 * X2)) =
      4 * 530 * 3500 * 64000 * (P ^ 24 * (2 * X2)) := by ring
  have k4' : 4 * (3 * P ^ 2) * (64000 * P ^ 10 * (3 / 2 * P ^ 4) * (X3 + X2)) =
      4 * 3 * 64000 * (3 / 2) * (P ^ 16 * (X3 + X2)) := by ring
  have k5' : 2 * (3 * P ^ 2) * (64000 ^ 2 * P ^ 20 * (2 * X3 + 2 * X2)) =
      2 * 3 * 64000 ^ 2 * (P ^ 22 * (2 * X3 + 2 * X2)) := by ring
  have k6' : 2 * (3 * P ^ 2) * (3501 * P ^ 8) * (64000 * P ^ 10 * (2 * X2)) =
      2 * 3 * 3501 * 64000 * (P ^ 20 * (2 * X2)) := by ring
  have e30 : (10 : ℝ) ^ 15 * P ^ 30 * (X1 + X2 + X3) = 10 ^ 15 * (P ^ 30 * (X1 + X2 + X3)) := by
    ring
  rw [e30]
  linarith
end RBH
open RBH RGGThreshold in
theorem solution : ∀ (K Q C₁ : ℝ) (B₁ n d : ℕ) (s t q ℓ P P0 : ℝ),
    let p : ℝ := q ^ 2
    let rr : ℝ := Real.sqrt d * (10 * Real.sqrt (n * Real.log n) / d)
    let rho : ℝ := 10 * Real.sqrt (n * Real.log n) / d
    let E1 : ℝ := C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d)
    let E2 : ℝ := C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n / (d * Real.sqrt d)
    let gam : ℝ := 300 * Q ^ 4 * (K + 2) * rr
    let GR : ℝ := gam * (gam + 2 * Q) + 10 * (2 * Q + 1) ^ 3 * rr
    let Ebd : ℝ := (1 + Q * Q) / d + E2
    let Tmd : ℝ := (2 * Q * (K * Real.sqrt (p * n * Real.log n) + p) +
      Q * (4 * Q ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p))) / d +
      E2 * (2 * Q * (K * p * n))
    let SUd : ℝ := Real.sqrt d / 2 * (2 * Q * rho * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
      E1 * (2 * Q * (K * p * n)) +
      gam * (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho) + n * E1))
    let UMd : ℝ := Real.sqrt d / 2 * (2 * Q * rho * (Q * Q) + E1 * Q +
      gam * (Q * (1 / Real.sqrt d + 2 * Q * rho) + E1))
    let Abd : ℝ := 3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n))
    let dmd : ℝ := Q * (2 * Q * rho) + E1
    let dsd : ℝ := E2 + dmd * (2 * Q / Real.sqrt d + dmd)
    let Btd : ℝ := 3 / 4 * Q ^ 4 * (K * p ^ 2 * n)
    let sBd : ℝ := (1 + Q * (2 * Q)) / d
    let Dlt : ℝ := 2 * dsd * ((Abd + SUd) ^ 2 + 2 * Btd + 2 * UMd * SUd) +
      2 * sBd * (SUd * (2 * Abd + SUd) + (UMd + Q ^ 2) * SUd)
    1 ≤ s → 0 < t → s ^ 2 * t ≤ 1 → 0 ≤ q → q ≤ 1 → 1 ≤ ℓ → 10 * s * ℓ * t ≤ 1 →
    0 ≤ K → 0 ≤ Q → 0 ≤ C₁ → Q ≤ P → K + 2 ≤ P → ℓ ≤ P → P0 ≤ P → 1 ≤ P →
    (n : ℝ) = s ^ 2 → Real.sqrt d = 1 / t → (d : ℝ) = 1 / t ^ 2 →
    Real.sqrt (n * Real.log n) = s * ℓ → Real.sqrt (q ^ 2 * n * Real.log n) = q * s * ℓ →
    Real.sqrt ((q ^ 2) ^ 2 * n * Real.log n) = q ^ 2 * s * ℓ →
    E1 ≤ P0 * (s ^ 2 * t ^ 3 + t ^ 2) → E2 * s ≤ P0 * (s ^ 2 * t ^ 3 + t ^ 2) →
    d / 4 * Q * (n * (Ebd * Tmd)) + d / 4 * (n * (n * (GR * Ebd ^ 2))) + n * Dlt ≤
      10 ^ 15 * P ^ 30 * (s ^ 3 * t ^ 2 * q + s ^ 5 * t ^ 3 + s ^ 6 * t ^ 3 * q ^ 4) := by
  intro K Q C₁ B₁ n d s t q ℓ P P0
  intro p rr rho E1 E2 gam GR Ebd Tmd SUd UMd Abd dmd dsd Btd sBd Dlt
  intro hs ht hst hq0 hq1 hℓ hr1 hK hQ0 hC hQP hKP hℓP hP0P hP1 hn hd hd' hsnl hspnl hsp2 hE1 hE2
  exact err_le K Q C₁ B₁ n d s t q ℓ P P0
    ⟨hs, ht, hst, hq0, hq1, hℓ, hr1, hK, hQ0, hC, hQP, hKP, hℓP, hP0P, hP1, hn, hd, hd', hsnl, hspnl,
      hsp2, hE1, hE2⟩
