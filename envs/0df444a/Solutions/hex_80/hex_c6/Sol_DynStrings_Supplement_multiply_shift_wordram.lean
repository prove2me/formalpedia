-- Prove2me | solution 1 for DynStrings.Supplement.multiply_shift_wordram
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T23:03:12.670302+00:00
-- url     : https://prove2.me/submissions/8a97f3a2-79e8-4b89-b30f-74965ef224d0

import Definitions.hex_fc.hex_79.Def_DynStrings_Supplement_MultiplyShift
import Mathlib.Data.Nat.Factorization.Basic

namespace DynStrings.Supplement

private theorem bucket_displacement {M D u v r : ℕ}
    (hM : 0 < M) (hD : 0 < D) (hu : u < M) (hv : v < M) (hr : r < M)
    (hmod : (u + r) % M = v) (hquot : u / D = v / D) :
    r < D ∨ M - r < D := by
  have hdu := Nat.mod_add_div u D
  have hdv := Nat.mod_add_div v D
  rw [hquot] at hdu
  have hur := Nat.mod_lt u hD
  have hvr := Nat.mod_lt v hD
  by_cases hwrap : u + r < M
  · rw [Nat.mod_eq_of_lt hwrap] at hmod
    exact Or.inl (by omega)
  · have hg : M ≤ u + r := by omega
    have hrest : u + r - M < M := by omega
    rw [Nat.mod_eq_sub_mod hg, Nat.mod_eq_of_lt hrest] at hmod
    exact Or.inr (by omega)

private theorem odd_residue {n R : ℕ} (hn : Odd n) (hR : 2 ∣ R) :
    (n % R) % 2 = 1 := by
  rw [Nat.mod_mod_of_dvd _ hR]
  obtain ⟨k, hk⟩ := hn
  omega

private theorem seed_injective_quotient {C o : ℕ} (hC : 0 < C) (hcop : (2 * C).Coprime o)
    {a b : ℕ} (hq : a / C = b / C)
    (he : ((2 * a + 1) * o) % (2 * C) = ((2 * b + 1) * o) % (2 * C)) : a = b := by
  have hmod : (2 * a + 1) ≡ (2 * b + 1) [MOD 2 * C] :=
    Nat.ModEq.cancel_right_of_coprime hcop he
  have hr (x : ℕ) : (2 * x + 1) % (2 * C) = 2 * (x % C) + 1 := by
    have heq : 2 * x + 1 ≡ 2 * (x % C) + 1 [MOD 2 * C] :=
      ((Nat.mod_modEq x C).symm.mul_left' 2).add_right 1
    change (2 * x + 1) % (2 * C) = (2 * (x % C) + 1) % (2 * C) at heq
    have hmodLt := Nat.mod_lt x hC
    exact heq.trans (Nat.mod_eq_of_lt (by omega : 2 * (x % C) + 1 < 2 * C))
  change (2 * a + 1) % (2 * C) = (2 * b + 1) % (2 * C) at hmod
  rw [hr a, hr b] at hmod
  have ha := Nat.mod_add_div a C
  have hb := Nat.mod_add_div b C
  rw [hq] at ha
  omega

private def endSlot (R P z : ℕ) : ℕ :=
  if z < P then z / 2 else P / 2 + (R - z) / 2

private theorem endSlot_bound {R P z : ℕ} (hP : P % 2 = 0)
    (hne : z < P ∨ R - z < P) : endSlot R P z < P := by
  unfold endSlot
  split <;> omega

private theorem endSlot_injective {R P a b : ℕ} (hP : P % 2 = 0)
    (hR : R % 2 = 0) (haR : a < R) (hbR : b < R)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (he : endSlot R P a = endSlot R P b) : a = b := by
  unfold endSlot at he
  split at he <;> split at he <;> omega

set_option maxHeartbeats 950000 in
private theorem collision_count_lt (w b x y : ℕ) (hb : 1 ≤ b) (hbw : b ≤ w)
    (hxy : x < y) (hy : y < 2 ^ w) :
    (Fintype.card {a : Fin (2 ^ (w - 1)) //
      multiplyShiftBucket w b a x = multiplyShiftBucket w b a y}) ≤ 2 ^ (w - b) := by
  let M : ℕ := 2 ^ w
  let L : ℕ := 2 ^ (w - b)
  let Seeds := {a : Fin (2 ^ (w - 1)) //
      multiplyShiftBucket w b a x = multiplyShiftBucket w b a y}
  obtain ⟨j, oddPart, hodd, hfactor⟩ :=
    Nat.exists_eq_two_pow_mul_odd (show y - x ≠ 0 by omega)
  have hoddPos : 0 < oddPart := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hpj : 2 ^ j ≤ y - x := by rw [hfactor]; exact Nat.le_mul_of_pos_right _ hoddPos
  have hj : j < w := by
    by_contra! hh
    have hpow : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hh
    omega
  let k := w - j
  let S := 2 ^ j
  let R := 2 ^ k
  let C := 2 ^ (k - 1)
  have hk : 0 < k := by dsimp [k]; omega
  have hM : M = S * R := by dsimp [M, S, R, k]; rw [← pow_add]; congr 1; omega
  have hR : R = 2 * C := by
    change 2 ^ k = 2 * 2 ^ (k - 1)
    rw [← pow_succ']
    congr 1
    omega
  have hsize : 2 ^ (w - 1) = C * S := by
    dsimp [C, S, k]
    rw [← pow_add]
    congr 1
    omega
  have hC : 0 < C := by dsimp [C]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hR2 : R % 2 = 0 := by rw [hR]; omega
  have hMr : 0 < M := by dsimp [M]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hCo : (2 * C).Coprime oddPart := by
    rw [← hR]
    exact hodd.coprime_two_left.pow_left _
  let residue (a : Seeds) := ((2 * (a.val : ℕ) + 1) * oddPart) % R
  have hres_lt (a : Seeds) : residue a < R := Nat.mod_lt _ hRpos
  have hres_odd (a : Seeds) : residue a % 2 = 1 := by
    apply odd_residue _ (Nat.dvd_of_mod_eq_zero hR2)
    exact (show Odd (2 * (a.val : ℕ) + 1) from
      ⟨a.val, by omega⟩).mul hodd
  have hclose (a : Seeds) : S * residue a < L ∨ S * (R - residue a) < L := by
    let A : ℕ := 2 * (a.val : ℕ) + 1
    let u := (A * x) % M
    let v := (A * y) % M
    have hres : (A * (y - x)) % M = S * residue a := by
      rw [hfactor, hM]
      change (A * (S * oddPart)) % (S * R) = S * ((A * oddPart) % R)
      rw [show A * (S * oddPart) = S * (A * oddPart) by ac_rfl, Nat.mul_mod_mul_left]
    have hquot : u / L = v / L := a.property
    have hdu : (u + S * residue a) % M = v := by
      rw [← hres]
      change (((A * x) % M + (A * (y - x)) % M) % M) = (A * y) % M
      rw [← Nat.add_mod, ← Nat.mul_add, Nat.add_sub_of_le hxy.le]
    have hresM : S * residue a < M := by rw [hM]; exact Nat.mul_lt_mul_of_pos_left (hres_lt a) hS
    rcases bucket_displacement hMr hL (Nat.mod_lt _ hMr) (Nat.mod_lt _ hMr) hresM hdu hquot with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [hM, Nat.mul_sub] using h)
  change Fintype.card Seeds ≤ L
  by_cases hjL : j < w - b
  · let P : ℕ := 2 ^ (w - b - j)
    have hP : P % 2 = 0 := by
      have hn : 0 < w - b - j := by omega
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp [P, hq, pow_succ]
    have hL' : L = S * P := by
      dsimp [L, S, P]
      rw [← pow_add]
      congr 1
      omega
    have haClose (a : Seeds) : residue a < P ∨ R - residue a < P := by
      rcases hclose a with h | h
      · exact Or.inl (lt_of_mul_lt_mul_left (hL' ▸ h) (Nat.zero_le _))
      · exact Or.inr (lt_of_mul_lt_mul_left (hL' ▸ h) (Nat.zero_le _))
    let f (a : Seeds) : Fin S × Fin P :=
      (⟨(a.val : ℕ) / C, (Nat.div_lt_iff_lt_mul hC).mpr (by simpa [hsize, Nat.mul_comm S C] using a.val.isLt)⟩,
        ⟨endSlot R P (residue a), endSlot_bound hP (haClose a)⟩)
    have hf : Function.Injective f := by
      intro a b he
      have hq : (a.val : ℕ) / C = (b.val : ℕ) / C := congrArg (fun x => x.1.val) he
      have hs : endSlot R P (residue a) = endSlot R P (residue b) := congrArg (fun x => x.2.val) he
      have hresEq : residue a = residue b :=
        endSlot_injective hP hR2 (hres_lt a) (hres_lt b) (hres_odd a) (hres_odd b) hs
      apply Subtype.ext
      apply Fin.ext
      apply seed_injective_quotient hC hCo hq
      simpa only [residue, hR] using hresEq
    rw [hL']
    simpa using Fintype.card_le_of_injective f hf
  · have hLS : L ≤ S := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    have hn (a : Seeds) : False := by
      have hs₁ : 0 < residue a := by have := hres_odd a; omega
      have hs₂ : 0 < R - residue a := by have := hres_lt a; omega
      rcases hclose a with h | h
      · exact (Nat.not_lt_of_ge (hLS.trans (Nat.le_mul_of_pos_right _ hs₁))) h
      · exact (Nat.not_lt_of_ge (hLS.trans (Nat.le_mul_of_pos_right _ hs₂))) h
    haveI : IsEmpty Seeds := ⟨hn⟩
    simp

/-- The multiply-shift collision event contains at most `2^(w-b)`
of the `2^(w-1)` odd word seeds. This is the finite counting form
of the pairwise collision bound in Fact A.5. -/
theorem multiply_shift_collision_count (w b x y : ℕ) (hb : 1 ≤ b) (hbw : b ≤ w)
    (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hneq : x ≠ y) :
    (Fintype.card {a : Fin (2 ^ (w - 1)) //
      multiplyShiftBucket w b a x = multiplyShiftBucket w b a y}) ≤ 2 ^ (w - b) := by
  rcases lt_or_gt_of_ne hneq with hxy | hyx
  · exact collision_count_lt w b x y hb hbw hxy hy
  · let swap : {a : Fin (2 ^ (w - 1)) // multiplyShiftBucket w b a x = multiplyShiftBucket w b a y} ≃
        {a : Fin (2 ^ (w - 1)) // multiplyShiftBucket w b a y = multiplyShiftBucket w b a x} :=
      ⟨fun a => ⟨a.val, a.property.symm⟩, fun a => ⟨a.val, a.property.symm⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr swap]
    exact collision_count_lt w b y x hb hbw hyx hx

theorem multiply_shift_collision_fraction (w b x y : ℕ) (hb : 1 ≤ b) (hbw : b ≤ w)
    (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hneq : x ≠ y) :
    (Fintype.card {a : Fin (2 ^ (w - 1)) //
      multiplyShiftBucket w b a x = multiplyShiftBucket w b a y} : ℝ) /
      (2 ^ (w - 1) : ℕ) ≤ 2 / (2 ^ b : ℕ) := by
  have hc := multiply_shift_collision_count w b x y hb hbw hx hy hneq
  have hw : 1 ≤ w := hb.trans hbw
  have hpower : 2 ^ (w - b) * 2 ^ b = 2 * (2 ^ (w - 1)) := by
    rw [← pow_add, Nat.sub_add_cancel hbw, ← pow_succ', Nat.sub_add_cancel hw]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast (Nat.mul_le_mul_right (2 ^ b) hc).trans_eq hpower

theorem multiply_shift_execution (w b x : ℕ) (hb : 1 ≤ b) (hbw : b ≤ w) (hx : x < 2 ^ w)
    (a : Fin (2 ^ (w - 1))) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    let start := ((m.setReg 0 (.word (BitVec.ofNat w x))).setReg 1
      (.word (BitVec.ofNat w (2 * (a : ℕ) + 1)))).setReg 2 (.word (BitVec.ofNat w (w - b)))
    let f := run junk multiplyShiftCode ω ⟨0, start, .running⟩ 3
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (multiplyShiftBucket w b a x)) ∧
      f.mem.heap = m.heap ∧ f.mem.coin = m.coin ∧ f.mem.next = m.next := by
  have hw : 1 ≤ w := hb.trans hbw
  have hpower : 2 ^ w = 2 * (2 ^ (w - 1)) := by rw [← pow_succ', Nat.sub_add_cancel hw]
  have ha : 2 * (a : ℕ) + 1 < 2 ^ w := by rw [hpower]; have := a.isLt; omega
  have hbfit : w - b < 2 ^ w := (Nat.sub_le _ _).trans_lt Nat.lt_two_pow_self
  have hr : multiplyShiftBucket w b a x < 2 ^ w := by
    apply (Nat.div_le_self _ _).trans_lt
    exact Nat.mod_lt _ (by positivity)
  have hresult :
      ((BitVec.ofNat w x * BitVec.ofNat w (2 * (a : ℕ) + 1)) >>>
        (BitVec.ofNat w (w - b)).toNat) = BitVec.ofNat w (multiplyShiftBucket w b a x) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hbfit, Nat.mod_eq_of_lt hr]
    rw [multiplyShiftBucket, Nat.mul_comm x]
  have hresult' : ((BitVec.ofNat w x * BitVec.ofNat w (2 * (a : ℕ) + 1)) >>> (w - b)) =
      BitVec.ofNat w (multiplyShiftBucket w b a x) := by
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbfit] using hresult
  simp [run, Function.iterate_succ_apply', step, multiplyShiftCode, Mem.setReg, Function.update,
    BinOp.eval, Nat.mod_eq_of_lt hbfit, hresult']

end DynStrings.Supplement

open DynStrings.Supplement

theorem solution :
    (∀ (w b x y : ℕ) (hb : 1 ≤ b) (hbw : b ≤ w)
    (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hneq : x ≠ y),
    (Fintype.card {a : Fin (2 ^ (w - 1)) //
      multiplyShiftBucket w b a x = multiplyShiftBucket w b a y} : ℝ) /
      (2 ^ (w - 1) : ℕ) ≤ 2 / (2 ^ b : ℕ)) ∧
    (∀ (w b x : ℕ) (hb : 1 ≤ b) (hbw : b ≤ w) (hx : x < 2 ^ w)
    (a : Fin (2 ^ (w - 1))) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w),
    let start := ((m.setReg 0 (.word (BitVec.ofNat w x))).setReg 1
      (.word (BitVec.ofNat w (2 * (a : ℕ) + 1)))).setReg 2 (.word (BitVec.ofNat w (w - b)))
    let f := run junk multiplyShiftCode ω ⟨0, start, .running⟩ 3
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (multiplyShiftBucket w b a x)) ∧
      f.mem.heap = m.heap ∧ f.mem.coin = m.coin ∧ f.mem.next = m.next) := by
  exact ⟨multiply_shift_collision_fraction, multiply_shift_execution⟩
