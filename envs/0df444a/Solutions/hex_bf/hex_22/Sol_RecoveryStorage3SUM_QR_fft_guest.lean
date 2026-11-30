-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.fft_guest
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:26:14.936961+00:00
-- url     : https://prove2.me/submissions/53467f5f-71a6-4adf-9c03-6b4f21a6078c

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2
import Theorems.hex_9a.hex_8c.Thm_RecoveryStorage3SUM_FFT_congPipeline_correct

set_option autoImplicit false

namespace RS3_QR5G

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT RS3_RR RecoveryStorage3SUM.QR

theorem pow_mono (H kp bF n : ℕ) (hbF : bFF H kp ≤ bF) :
    2 ^ (wordWidth (200 + 32 * (Nat.log 2 (max H 2) + 1) + 32 * max kp 5) n - 1)
      ≤ 2 ^ (wordWidth bF n - 1) := by
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.sub_le_sub_right
  unfold wordWidth
  apply Nat.mul_le_mul_right
  unfold bFF at hbF
  omega

theorem poly_mono (H kp n : ℕ) (x : ℤ) (h : PolyBounded H kp n x) :
    |x| ≤ ((max H 2 : ℕ) : ℤ) * ((n : ℤ) + 2) ^ max kp 5 := by
  unfold PolyBounded at h
  refine le_trans h (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact_mod_cast le_max_left H 2
  · exact pow_le_pow_right₀ (by linarith [show (0 : ℤ) ≤ n by positivity]) (le_max_left _ _)

end RS3_QR5G

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT RS3_RR RecoveryStorage3SUM.QR in
theorem solution (H kp bF : ℕ) (hbF : bFF H kp ≤ bF) (n p : ℕ) (as bs : List ℤ) (hp : 1 ≤ p)
    (hpH : p ≤ max H 2 * (n + 2) ^ max kp 5) (ha : as.length ≤ n) (hb : bs.length ≤ n)
    (has : as.Nodup) (hbs : bs.Nodup)
    (hA : ∀ a ∈ as, PolyBounded H kp n a) (hB : ∀ b ∈ bs, PolyBounded H kp n b)
    (N : ℕ) (f : ℕ → ℕ) (ω : Coins) :
    ∃ m, oexec N f mainHS.prog ω (mainCost p as.length bs.length + 1) 0 0
        (loadWords (wordWidth bF n)
          ((p : ℤ) :: (as.length : ℤ) :: (bs.length : ℤ) :: (as ++ bs))) = some m ∧
      ∀ r < p, (m (r : ℤ)).toNat = congCount as.toFinset bs.toFinset p r := by
  obtain ⟨hw0, hR0, hHn0, hoff0⟩ :=
    width_facts (max H 2) (max kp 5) n p as.length bs.length hp hpH ha hb
  have hpw := RS3_QR5G.pow_mono H kp bF n hbF
  set w := wordWidth bF n with hwdef
  have hw : 0 < w := by
    rw [hwdef]; unfold wordWidth; unfold bFF at hbF
    exact Nat.mul_pos (by omega) (by omega)
  have hR := lt_of_lt_of_le hR0 hpw
  have hHn := lt_of_lt_of_le hHn0 hpw
  have hoff := lt_of_lt_of_le hoff0 hpw
  set ws : List ℤ := (p : ℤ) :: (as.length : ℤ) :: (bs.length : ℤ) :: (as ++ bs) with hws
  have hbig : ((max H 2 : ℕ) : ℤ) * ((n : ℤ) + 2) ^ max kp 5 < 2 ^ (w - 1) := by exact_mod_cast hHn
  have hoffz : ((3 + as.length + bs.length : ℕ) : ℤ) < 2 ^ (w - 1) := by exact_mod_cast hoff
  have hpos : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  have hpz : (p : ℤ) ≤ ((max H 2 : ℕ) : ℤ) * ((n : ℤ) + 2) ^ max kp 5 := by exact_mod_cast hpH
  have hws_b : ∀ x ∈ ws, |x| < 2 ^ (w - 1) := by
    intro x hx
    simp only [hws, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | rfl | hx | hx
    · rw [abs_of_nonneg (by positivity)]; linarith
    · rw [abs_of_nonneg (by positivity)]; push_cast at hoffz; linarith [show (0 : ℤ) ≤ bs.length by positivity]
    · rw [abs_of_nonneg (by positivity)]; push_cast at hoffz; linarith [show (0 : ℤ) ≤ as.length by positivity]
    · exact lt_of_le_of_lt (RS3_QR5G.poly_mono H kp n x (hA x hx)) hbig
    · exact lt_of_le_of_lt (RS3_QR5G.poly_mono H kp n x (hB x hx)) hbig
  let E : Env := ⟨N, f, ω⟩
  let Z0 : ZS := ⟨fun _ => 0, fun _ _ => 0, fun i => (loadWords w ws i).toInt⟩
  have hemb : Z0.emb w = St.init (loadWords w ws) := by
    simp only [ZS.emb, St.init, Z0, iv_zero, iv_toInt]
  have hZe : ∀ i : ℕ, Z0.e i = ws.getD i 0 := by
    intro i
    show (loadWords w ws (i : ℤ)).toInt = _
    rw [loadWords_nat]
    have := abs_lt.mp (getD_bound ws _ hpos hws_b i)
    exact toInt_iv' hw (by linarith) this.2
  have hxb : ∀ (xs : List ℤ), (∀ x ∈ xs, PolyBounded H kp n x) → ∀ i < xs.length,
      |xs.getD i 0| < 2 ^ (w - 1) := by
    intro xs hxs i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact lt_of_le_of_lt (RS3_QR5G.poly_mono H kp n _ (hxs _ (List.getElem_mem hi))) hbig
  have Hm := main_runs (E := E) hw p as bs hp Z0 (fun _ _ => rfl)
    (by rw [hZe]; rfl) (by rw [hZe]; rfl) (by rw [hZe]; rfl)
    (fun i hi => by
      rw [hZe, hws, show 3 + i = i + 1 + 1 + 1 by omega]
      simp only [List.getD_cons_succ]
      exact List.getD_append _ _ _ _ hi)
    (fun i hi => by
      rw [hZe, hws, show 3 + as.length + i = (as.length + i) + 1 + 1 + 1 by omega]
      simp only [List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      congr 1; omega)
    (hxb as hA) (hxb bs hB) hoffz (by exact_mod_cast hR)
  have HR := Hm 0
  rw [hemb] at HR
  obtain ⟨m', A', c', ⟨-, Z', hA', hpost⟩, R, hrun⟩ := HR.run_le hw (loadWords w ws) (Rep.loadWords w ws)
  refine ⟨m', hrun _ le_rfl, ?_⟩
  intro r hr
  have h1 := R.2.2 r
  rw [h1, hA']
  obtain ⟨he, hlt⟩ := hpost r hr
  show (iv w (Z'.e r)).toNat = _
  rw [he, toNat_iv (le_max_right _ _) (lt_of_lt_of_le hlt
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1))), max_toNat,
    congPipeline_correct (max as.length bs.length) p as bs hp has hbs (le_max_left _ _)
      (le_max_right _ _) r hr]
  simp
