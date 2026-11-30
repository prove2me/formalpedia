-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.t1a
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:25:46.842724+00:00
-- url     : https://prove2.me/submissions/7a8e95ab-5ac5-400e-9ed5-1ceab05903b0

import Mathlib
import Definitions.hex_0d.hex_6d.Def_RecoveryStorage3SUM_I1U3
import Theorems.hex_a4.hex_e7.Thm_RecoveryStorage3SUM_QR_t_pm
import Theorems.hex_40.hex_2e.Thm_RecoveryStorage3SUM_QR_t1a_cf
import Theorems.hex_ef.hex_d1.Thm_RecoveryStorage3SUM_QR_t1a_fit
import Theorems.hex_f2.hex_5d.Thm_RecoveryStorage3SUM_QR_t1a_w
import Theorems.hex_6b.hex_46.Thm_RecoveryStorage3SUM_QR_t1a_lay

set_option autoImplicit false


namespace RS3_QT1C

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR

/-! ## Cells -/

theorem ub_pos (X : QCtx) : 0 < X.ub := by unfold QCtx.ub; omega

theorem cell_inj (X : QCtx) (k m m' : ℕ) (h : X.cell k m = X.cell k m') : m = m' := by
  unfold QCtx.cell at h
  exact Nat.eq_of_mul_eq_mul_left (ub_pos X) (by omega)

theorem cell_ne (X : QCtx) {k k' : ℕ} (m m' : ℕ) (hk : k < X.ub) (hk' : k' < X.ub) (h : k ≠ k') :
    X.cell k m ≠ X.cell k' m' := by
  unfold QCtx.cell; intro heq
  have h1 : k + X.ub * m = k' + X.ub * m' := by omega
  have h2 := congrArg (· % X.ub) h1
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h2
  exact h h2

theorem cell_ge (X : QCtx) (k m : ℕ) : X.gb ≤ X.cell k m := by unfold QCtx.cell; omega

theorem cell_cast (X : QCtx) (k m : ℕ) :
    ((X.cell k m : ℕ) : ℤ) = (m : ℤ) * X.ub + (X.gb + k) := by
  unfold QCtx.cell; push_cast; ring

theorem gRun_lt (X : QCtx) {j : ℕ} (hj : j < X.JJ) : X.gRun j + 2 ≤ X.ub := by
  unfold QCtx.gRun QCtx.ub
  have : j * (2 + X.cs.length * X.KK * X.LL) + (2 + X.cs.length * X.KK * X.LL) ≤
      X.JJ * (2 + X.cs.length * X.KK * X.LL) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  omega

/-- The marks region of every target is a valid region id. -/
theorem tg0_lt (X : QCtx) {j i : ℕ} (hj : j < X.JJ) (hi : i < X.cs.length) :
    tg0 X j i + X.KK * X.LL < X.ub := by
  unfold tg0 QCtx.gRun QCtx.ub
  have h1 : i * X.KK * X.LL + X.KK * X.LL ≤ X.cs.length * X.KK * X.LL := by
    have : (i + 1) * X.KK * X.LL ≤ X.cs.length * X.KK * X.LL :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)
    rw [Nat.succ_mul, Nat.add_mul] at this; exact this
  have : j * (2 + X.cs.length * X.KK * X.LL) + (2 + X.cs.length * X.KK * X.LL) ≤
      X.JJ * (2 + X.cs.length * X.KK * X.LL) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  omega

theorem tg0_ge (X : QCtx) (j i : ℕ) : X.gRun j + 2 ≤ tg0 X j i := by unfold tg0; omega

theorem gRun_ge (X : QCtx) (j : ℕ) : 4 ≤ X.gRun j := by unfold QCtx.gRun; omega

/-! ## Linked lists -/

theorem llist_frame (e e' : ℕ → ℤ) (nx : ℕ → ℕ) : ∀ f h,
    (∀ u ∈ llist e nx h f, e' (nx u) = e (nx u)) → llist e' nx h f = llist e nx h f := by
  intro f
  induction f with
  | zero => intro h _; rfl
  | succ f ih =>
    intro h hf
    simp only [llist] at hf ⊢
    split_ifs with h0
    · rfl
    · rw [if_neg h0] at hf
      have h1 := hf _ List.mem_cons_self
      rw [h1, ih _ (fun u hu => hf u (List.mem_cons_of_mem _ hu))]

/-! ## Frames -/

section frames

variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem varsOK_fr (g : ℕ) {Z Z' : ZS} (h : VarsOK X Rl g Z)
    (hv : ∀ y : Fin NV, (y : ℕ) < 14 → Z'.v y = Z.v y) (hg : Z'.v vGK = g) : VarsOK X Rl g Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ := h
  exact ⟨by rw [hv vN (by decide)]; exact h1, by rw [hv vW (by decide)]; exact h2,
    by rw [hv vQB (by decide)]; exact h3, by rw [hv vNA (by decide)]; exact h4,
    by rw [hv vNB (by decide)]; exact h5, by rw [hv vNC (by decide)]; exact h6,
    by rw [hv vJJ (by decide)]; exact h7, by rw [hv vKK (by decide)]; exact h8,
    by rw [hv vLL (by decide)]; exact h9, by rw [hv vTT (by decide)]; exact h10,
    by rw [hv vSS (by decide)]; exact h11, by rw [hv vMX (by decide)]; exact h12,
    by rw [hv vGB (by decide)]; exact h13, by rw [hv vUB (by decide)]; exact h14, hg⟩

/-- `MemOK` depends on the stored region, regions `0..2`, the regions `≥ g` and three arrays. -/
theorem memOK_fr (g : ℕ) {e e' : ℕ → ℤ} {a a' : Fin NA → ℕ → ℤ}
    (h : MemOK X Rl runs dr g e a)
    (hlo : ∀ q, q < X.gb → e' q = e q)
    (hreg : ∀ k m, (k < 3 ∨ g ≤ k) → e' (X.cell k m) = e (X.cell k m))
    (ha0 : a' aOFFP = a aOFFP) (ha1 : a' aOFFT = a aOFFT) (ha2 : a' aPR = a aPR) :
    MemOK X Rl runs dr g e' a' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun k hk hk' => (hlo k hk').trans (h1 k hk hk'), fun j => by rw [ha2]; exact h2 j,
    fun j k i => by rw [ha0, ha1]; exact h3 j k i, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    fun k hk hk' m => by rw [hreg k m (Or.inr hk)]; exact h7 k hk hk' m, h8⟩
  · rw [hreg 0 _ (Or.inl (by decide))]; exact h4 v hv
  · rw [hreg 1 _ (Or.inl (by decide))]; exact h5 v hv
  · rw [hreg 2 _ (Or.inl (by decide))]; exact h6 v hv

theorem memOK_mono {g g' : ℕ} {e : ℕ → ℤ} {a : Fin NA → ℕ → ℤ} (h : MemOK X Rl runs dr g e a)
    (hg : g ≤ g') (hg' : g' ≤ X.ub) : MemOK X Rl runs dr g' e a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun k hk hk' m => h7 k (by omega) hk' m, hg'⟩

theorem bitOK_fr {e e' : ℕ → ℤ} (h : BitOK X Rl e)
    (hreg : ∀ k m, k < 3 → e' (X.cell k m) = e (X.cell k m)) : BitOK X Rl e' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun v hv => by rw [hreg 0 _ (by decide)]; exact h1 v hv,
    fun v hv => by rw [hreg 1 _ (by decide)]; exact h2 v hv,
    fun v hv => by rw [hreg 2 _ (by decide)]; exact h3 v hv⟩

theorem bk_fr (j : ℕ) {e e' : ℕ → ℤ} (h : Bk X runs j e)
    (hreg : ∀ m, e' (X.cell (X.gRun j) m) = e (X.cell (X.gRun j) m)) : Bk X runs j e' := by
  intro hj ρ hρ
  obtain ⟨h1, h2⟩ := h hj ρ hρ
  refine ⟨?_, by rw [hreg]; exact h2⟩
  rw [hreg, llist_frame e e' _ _ _ (fun u _ => hreg _)]
  exact h1

theorem cg_fr (j : ℕ) {e e' : ℕ → ℤ} (h : Cg X runs j e)
    (hreg : ∀ m, e' (X.cell (X.gRun j + 1) m) = e (X.cell (X.gRun j + 1) m)) : Cg X runs j e' :=
  fun hj r hr => by rw [hreg]; exact h hj r hr

theorem stampBd_fr (s : ℕ) {e e' : ℕ → ℤ} (h : StampBd X s e)
    (hreg : ∀ m, e' (X.cell 3 m) = e (X.cell 3 m)) : StampBd X s e' :=
  fun m => by rw [hreg]; exact h m

/-- The variables read by `TCom`. -/
def TV (y : Fin NV) : Prop :=
  (y : ℕ) = 17 ∨ (y : ℕ) = 19 ∨ (y : ℕ) = 20 ∨ (y : ℕ) = 22 ∨ (y : ℕ) = 23 ∨ (y : ℕ) = 24 ∨
    (y : ℕ) = 25 ∨ (y : ℕ) = 31 ∨ (y : ℕ) = 32 ∨ (y : ℕ) = 39

/-- `TCom` depends on the `TV` variables, `ANS`, and regions `0..3`, `gRun j`, `gRun j + 1`. -/
theorem tcom_fr (j : Fin X.JJ) (i : ℕ) {Z Z' : ZS} (h : TCom X Rl runs dr j i Z)
    (hv : ∀ y : Fin NV, TV y → Z'.v y = Z.v y)
    (hreg : ∀ k m, (k < 4 ∨ k = X.gRun j ∨ k = X.gRun j + 1) → Z'.e (X.cell k m) = Z.e (X.cell k m))
    (ha : Z'.a aANS = Z.a aANS) : TCom X Rl runs dr j i Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have v : ∀ y : Fin NV, TV y → Z'.v y = Z.v y := hv
  refine ⟨stampBd_fr X _ h1 (fun m => hreg 3 m (Or.inl (by decide))),
    fun i' hi' => by rw [ha]; exact h2 i' hi',
    by rw [v vJ (by unfold TV; decide)]; exact h3, by rw [v vONE (by unfold TV; decide)]; exact h4,
    bk_fr X runs j h5 (fun m => hreg _ m (Or.inr (Or.inl rfl))),
    cg_fr X runs j h6 (fun m => hreg _ m (Or.inr (Or.inr rfl))),
    by rw [v vI (by unfold TV; decide)]; exact h7, by rw [v vONE2 (by unfold TV; decide)]; exact h8,
    bitOK_fr X Rl h9 (fun k m hk => hreg k m (Or.inl (by omega))),
    by rw [v vC (by unfold TV; decide)]; exact h10, by rw [v vP (by unfold TV; decide)]; exact h11,
    by rw [v vR (by unfold TV; decide)]; exact h12, by rw [v vGW (by unfold TV; decide)]; exact h13,
    by rw [v vMW (by unfold TV; decide)]; exact h14, by rw [v vKL (by unfold TV; decide)]; exact h15⟩

theorem discList_fr (D : Finset ℤ) {Z Z' : ZS} (h : DiscList D Z) (hv : Z'.v vND = Z.v vND)
    (ha : ∀ t, Z'.a aDISC t = Z.a aDISC t) : DiscList D Z' := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1, h2, by rw [hv]; exact h3, fun t ht => by rw [ha]; exact h4 t ht⟩

theorem marks_fr (g : ℕ) (D : Finset ℤ) {e e' : ℕ → ℤ} (h : Marks X g D e)
    (hreg : ∀ m, e' (X.cell g m) = e (X.cell g m)) : Marks X g D e' :=
  fun m => by rw [hreg]; exact h m

theorem freshTo_fr (g g₁ : ℕ) {e e' : ℕ → ℤ} (h : FreshTo X g g₁ e)
    (hreg : ∀ k m, g ≤ k → k < g₁ → e' (X.cell k m) = e (X.cell k m)) : FreshTo X g g₁ e' :=
  fun k hk hk' m => by rw [hreg k m hk hk']; exact h k hk hk' m

end frames

end RS3_QT1C


namespace RS3_QT_t1a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RecoveryStorage3SUM.QR RS3_QT1C

/-! ## The guest memory -/

noncomputable def mPg (wg : ℕ) (tl : List ℤ) : ℤ → BitVec wg := fun a =>
  if a = 0 then BitVec.ofNat wg (tl.length * wg) else BitVec.ofInt wg (tl.getD (a.toNat - 1) 0)

theorem storedWords_mul (W w : ℕ) (hw : 0 < w) : storedWords w (W * w) = W := by
  unfold storedWords
  have : W * w + w - 1 = (w - 1) + w * W := by
    rw [Nat.mul_comm]; omega
  rw [this, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by omega)]; simp

theorem bmod_mod (v : ℤ) {w wg : ℕ} (h : wg ≤ w) :
    (BitVec.ofInt w v).toInt % 2 ^ wg = v % 2 ^ wg := by
  rw [BitVec.toInt_ofInt]
  have hd : (2:ℤ) ^ wg ∣ ((2 ^ w : ℕ) : ℤ) := by push_cast; exact pow_dvd_pow 2 h
  rw [← Int.emod_emod_of_dvd _ hd, Int.bmod_emod, Int.emod_emod_of_dvd _ hd]

theorem mPg_zero (wg : ℕ) (tl : List ℤ) : mPg wg tl 0 = BitVec.ofNat wg (tl.length * wg) := if_pos rfl

theorem mPg_succ (wg : ℕ) (tl : List ℤ) (a : ℤ) (ha : a ≠ 0) :
    mPg wg tl a = BitVec.ofInt wg (tl.getD (a.toNat - 1) 0) := if_neg ha

theorem storedAs_mPg (wg : ℕ) (tl : List ℤ) (hfit : tl.length * wg < 2 ^ wg) :
    StoredAs tl (mPg wg tl) := by
  refine ⟨?_, fun a _ => ?_⟩
  · rw [mPg_zero, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hfit
  · rw [mPg_succ _ _ _ (by omega)]; congr 2

theorem zig_pos (z : ℤ) (hz : 0 ≤ z) : (zig z : ℤ) = 2 * z := by
  rw [RS3_RR.N.A.zig_int, if_pos hz]

theorem zig_neg (z : ℤ) (hz : z < 0) : (zig z : ℤ) = -2 * z - 1 := by
  rw [RS3_RR.N.A.zig_int, if_neg (by omega)]

section qm
variable (wg : ℕ) (tl : List ℤ) (r : ℕ) (hwg : 2 ≤ wg) (hfit : tl.length * wg < 2 ^ wg)
include hwg hfit

theorem qm_sl : storedWords wg (storedLength (mPg wg tl)) = tl.length := by
  unfold storedLength
  rw [(storedAs_mPg wg tl hfit).1]
  exact storedWords_mul _ _ (by omega)

theorem qm_neg (z : ℤ) (hz : z < 0) : queryMemory wg (mPg wg tl) [(r : ℤ)] z = 0 := by
  unfold queryMemory; rw [if_pos hz]

theorem qm_zero : (queryMemory wg (mPg wg tl) [(r : ℤ)] 0).toNat = tl.length * wg := by
  unfold queryMemory
  rw [if_neg (lt_irrefl 0), if_pos rfl, mPg_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hfit

theorem qm_mid (z : ℤ) (h1 : 1 ≤ z) (h2 : z ≤ tl.length) :
    ((queryMemory wg (mPg wg tl) [(r : ℤ)] z).toNat : ℤ) = tl.getD (z.toNat - 1) 0 % 2 ^ wg := by
  have hsl := qm_sl wg tl hwg hfit
  unfold queryMemory
  rw [if_neg (by omega), if_neg (by omega), hsl, if_pos (by omega), mPg_succ _ _ _ (by omega)]
  have hL0 : storedLength (mPg wg tl) = tl.length * wg := (storedAs_mPg wg tl hfit).1
  have hlt : (BitVec.ofInt wg (tl.getD (z.toNat - 1) 0)).toNat <
      2 ^ (storedLength (mPg wg tl) - (z.toNat - 1) * wg) := by
    refine lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hL0]
    have : (z.toNat - 1 + 1) * wg ≤ tl.length * wg := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (BitVec.isLt _), BitVec.toNat_ofInt]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem qm_y : ((queryMemory wg (mPg wg tl) [(r : ℤ)] ((tl.length : ℤ) + 1)).toNat : ℤ) =
    (r : ℤ) % 2 ^ wg := by
  have hsl := qm_sl wg tl hwg hfit
  unfold queryMemory
  rw [if_neg (by omega), if_neg (by omega), hsl, if_neg (by omega)]
  have : (((tl.length : ℤ) + 1).toNat - 1 - tl.length) = 0 := by omega
  rw [this, List.getD_cons_zero, BitVec.toNat_ofInt]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem qm_hi (z : ℤ) (h : (tl.length : ℤ) + 1 < z) :
    (queryMemory wg (mPg wg tl) [(r : ℤ)] z).toNat = 0 := by
  have hsl := qm_sl wg tl hwg hfit
  unfold queryMemory
  rw [if_neg (by omega), if_neg (by omega), hsl, if_neg (by omega),
    List.getD_eq_default _ _ (by simp; omega)]
  simp

end qm

/-- The copy-on-write image of the freshly set up call region is the guest's query memory. -/
theorem img0 (wg S0 LN B0 U : ℕ) (Zs : ZS) (tl : List ℤ) (r : ℕ) (hLN : tl.length = LN)
    (hwg : 2 ≤ wg) (hfit : LN * wg < 2 ^ wg) (hr : r < 2 ^ (wg - 1))
    (hst : ∀ z : ℕ, 1 ≤ z → z ≤ LN → Zs.e (S0 + z - 1) % 2 ^ wg = tl.getD (z - 1) 0 % 2 ^ wg)
    (hB0 : Zs.e B0 = LN * wg) (hY : Zs.e (B0 + U * (2 * LN + 2)) = r)
    (hz : ∀ m, m ≠ 0 → m ≠ 2 * LN + 2 → Zs.e (B0 + U * m) = 0) (z : ℤ) :
    RS3_RR.N.A.cowImg wg S0 LN B0 U Zs z =
      ((queryMemory wg (mPg wg tl) [(r : ℤ)] z).toNat : ℤ) := by
  subst hLN
  have hpw : (0 : ℤ) < 2 ^ wg := by positivity
  have hr' : (r : ℤ) < 2 ^ wg := by
    have : (2:ℤ) ^ (wg - 1) ≤ 2 ^ wg := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (show (r:ℤ) < 2 ^ (wg - 1) by exact_mod_cast hr).trans_le this
  unfold RS3_RR.N.A.cowImg RS3_RR.N.A.cowS
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · have hzg := zig_neg z hneg
    rw [hz (zig z) (by omega) (by omega), if_neg (by omega), qm_neg wg tl r hwg hfit z hneg]
    simp
  · rw [if_neg (by omega), qm_zero wg tl r hwg hfit]
    simp only [show zig 0 = 0 by rfl, mul_zero, add_zero, hB0]
    push_cast
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hfit)
  · have hzg := zig_pos z hpos.le
    by_cases h1 : z ≤ tl.length
    · rw [if_pos ⟨by omega, h1⟩, hz (zig z) (by omega) (by omega)]
      rw [if_pos (by simp), qm_mid wg tl r hwg hfit z (by omega) h1]
      have h2 := hst z.toNat (by omega) (by omega)
      exact h2
    · rw [if_neg (by omega)]
      by_cases h2 : z = tl.length + 1
      · subst h2
        have : zig ((tl.length : ℤ) + 1) = 2 * tl.length + 2 := by
          have := zig_pos ((tl.length : ℤ) + 1) (by omega); omega
        rw [this, hY, qm_y wg tl r hwg hfit]
      · rw [hz (zig z) (by omega) (by omega), qm_hi wg tl r hwg hfit z (by omega)]
        simp

/-! ## The evaluation block -/

def evB (pm : HS) : HS :=
  .ite 58 (.setc 53 0) (.seq (.add 63 24 24) (.seq (.sub 63 58 63) (.ite 63 pm (.setc 53 0))))

theorem evB_free (pm : HS) (h1 : pm.CoinFree) (h2 : pm.EvalFree) :
    (evB pm).CoinFree ∧ (evB pm).EvalFree := by
  simp [evB, HS.CoinFree, HS.EvalFree, h1, h2]

theorem evB_runs (E : Env) (w : ℕ) (hw : 0 < w) (pm : HS) (kpm : ℕ) (P : ℤ) (Z : ZS) (x : ℤ)
    (hx58 : Z.v 58 = x) (hP : Z.v 24 = P) (hxr : |x| < 2 ^ (w - 1)) (hP0 : 0 ≤ P)
    (h2P : 2 * P < 2 ^ (w - 2)) (val : ℤ)
    (hpmZ : ∀ Z1 : ZS, (∀ y : Fin NV, (y : ℕ) < 56 → Z1.v y = Z.v y) → Z1.a = Z.a → Z1.e = Z.e →
      Z1.v 58 = x → 0 ≤ x → x < 2 * P → ZRuns E w pm Z1 kpm (fun Z' => Z'.v 53 = val ∧
        (∀ y : Fin NV, (y : ℕ) < 56 → y ≠ 53 → Z'.v y = Z1.v y) ∧ Z'.a = Z1.a ∧ Z'.e = Z1.e)) :
    ZRuns E w (evB pm) Z (kpm + 20) (fun Z' => Z'.v 53 = (if 0 ≤ x ∧ x < 2 * P then val else 0) ∧
      (∀ y : Fin NV, (y : ℕ) < 56 → y ≠ 53 → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧ Z'.e = Z.e) := by
  have hxr' := abs_lt.mp hxr
  have h4 : (2:ℤ) ^ (w - 2) ≤ 2 ^ (w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfr53 : ∀ (Z' : ZS) (u : ℤ), (∀ y : Fin NV, (y : ℕ) < 56 → y ≠ 53 →
      (Z'.setv 53 u).v y = Z'.v y) := fun Z' u y _ hy => by simp [ZS.setv_v, hy]
  refine ZRuns.mono (k := max (zcost (.setc 53 0 : HS)) (1 + (1 + (max kpm (zcost (.setc 53 0 : HS))
    + 5))) + 5) ?_ ?_ (fun _ h => h)
  · refine ZRuns.ite (by rw [hx58]; exact toInt_iv' hw (by linarith) hxr'.2) (fun hneg => ?_)
      (fun hnn => ?_)
    · rw [hx58] at hneg
      refine zsl_runs (E := E) (w := w) _ Z (by simp [zok]) ?_
      refine ⟨?_, fun y hy hy' => by simp [zsl, ZS.setv_v, hy'], by simp [zsl],
        by simp [zsl]⟩
      · rw [if_neg (by omega)]; simp [zsl]
    · rw [hx58] at hnn
      set Z1 := (Z.setv 63 (Z.v 24 + Z.v 24)) with hZ1
      set Z2 := Z1.setv 63 (Z1.v 58 - Z1.v 63) with hZ2
      have h2v : Z2.v 63 = x - 2 * P := by
        simp [hZ2, hZ1, ZS.setv_v, hx58, hP]; ring
      have hZ2v : ∀ y : Fin NV, (y : ℕ) < 56 → Z2.v y = Z.v y := fun y hy => by
        have : y ≠ 63 := by rintro rfl; exact absurd hy (by decide)
        simp [hZ2, hZ1, ZS.setv_v, this]
      refine ZRuns.seq (zsl_runs (E := E) (w := w) (.add 63 24 24) Z (by simp [zok]) (P := fun Z' => Z' = Z1) rfl)
        (fun Z1' hZ1' => ?_)
      subst hZ1'
      refine ZRuns.seq (zsl_runs (E := E) (w := w) (.sub 63 58 63) _ (by simp [zok]) (P := fun Z' => Z' = Z2) rfl)
        (fun Z2' hZ2' => ?_)
      subst hZ2'
      refine ZRuns.ite (by rw [h2v]; exact toInt_iv' hw (by linarith) (by linarith))
        (fun hlt => ?_) (fun hge => ?_)
      · rw [h2v] at hlt
        have h58 : Z2.v 58 = x := by simp [hZ2, hZ1, ZS.setv_v, hx58]
        refine (hpmZ Z2 hZ2v (by simp [hZ2, hZ1]) (by simp [hZ2, hZ1]) h58 (by omega)
          (by omega)).mono le_rfl ?_
        rintro Z' ⟨h1, h2, h3, h4⟩
        refine ⟨by rw [h1, if_pos ⟨by omega, by omega⟩], fun y hy hy' => (h2 y hy hy').trans
          (hZ2v y hy), by rw [h3]; simp [hZ2, hZ1], by rw [h4]; simp [hZ2, hZ1]⟩
      · rw [h2v] at hge
        refine (zsl_runs (E := E) (w := w) _ Z2 (by simp [zok]) ?_).mono le_rfl (fun _ h => h)
        refine ⟨?_, fun y hy hy' => by simp only [zsl]; rw [hfr53 Z2 0 y hy hy']; exact hZ2v y hy,
          by simp [zsl, hZ2, hZ1], by simp [zsl, hZ2, hZ1]⟩
        rw [if_neg (by omega)]; simp [zsl]
  · simp only [zcost, cC_0]; omega

/-! ## Code -/

def pre1 : HS := seqs [.mul 38 vJ vKL, .add 38 38 vU, .aget vOP aOFFP 38, .aget 33 aOFFT 38,
  .eget 35 33, .add 34 33 vONE, .add 36 vGB vGK, .mul 38 35 vGW, .eset 36 38, .add 38 35 vONE,
  .add 38 38 38, .mul 38 38 vUB, .add 38 38 36, .eset 38 vR]

def blk (pm : HS) : RS3_RR.N.A.Blk :=
  ⟨RS3_RR.N.A.cowR 34 35 36 13, RS3_RR.N.A.cowW 35 36 13, evB pm, RS3_RR.N.A.cnZero⟩

def post1 : HS := .seq (.add vGK vGK vONE) (.eget 38 36)
def post3 : HS := .seq (.add 38 33 33) (.seq (.sub 38 38 vMW) (.ite 38 .skip (.setc 33 (-1))))
def postC : HS := .seq post1 (.seq (.umod 33 38 vMW) post3)

def code (pm : HS) (Q : List OInstr) : HS :=
  .seq pre1 (.seq (RS3_RR.N.A.interpA (blk pm) Q) postC)

theorem code_free (pm : HS) (Q : List OInstr) (h1 : pm.CoinFree) (h2 : pm.EvalFree) :
    (code pm Q).CoinFree ∧ (code pm Q).EvalFree := by
  obtain ⟨c1, c2, c3, c4⟩ := RS3_RR.N.A.cow_free 34 35 36 13
  obtain ⟨e1, e2⟩ := evB_free pm h1 h2
  obtain ⟨n1, n2⟩ := RS3_RR.N.A.cnZero_free
  refine ⟨?_, ?_⟩
  · simp only [code, HS.CoinFree]
    refine ⟨by simp [pre1, seqs, HS.CoinFree], RS3_RR.N.A.interpA_coinFree _ _ c1 c3 e1 n1,
      by simp [postC, post1, post3, HS.CoinFree]⟩
  · simp only [code, HS.EvalFree]
    refine ⟨by simp [pre1, seqs, HS.EvalFree], RS3_RR.N.A.interpA_evalFree _ _ c2 c4 e2 n2,
      by simp [postC, post1, post3, HS.EvalFree]⟩

theorem pre1_spec (E : Env) (w : ℕ) (Z : ZS) (j KL u OT LN B0 ub wg r : ℕ) (OP : ℤ)
    (hJ : Z.v vJ = j) (hKL : Z.v vKL = KL) (hU : Z.v vU = u)
    (hFw : Win w (j * KL + u)) (hFb : ((j * KL + u : ℕ) : ℤ) < 2 ^ (w - 1))
    (hOP : Z.a aOFFP (j * KL + u) = OP) (hOT : Z.a aOFFT (j * KL + u) = OT)
    (hOTb : (OT : ℤ) < 2 ^ (w - 1))
    (hLN : Z.e OT = LN) (hONE : Z.v vONE = 1) (hB : Z.v vGB + Z.v vGK = B0)
    (hGW : Z.v vGW = wg) (hUB : Z.v vUB = ub) (hR : Z.v vR = r)
    (hBb : ((B0 + ub * (2 * LN + 2) : ℕ) : ℤ) < 2 ^ (w - 1)) :
    ZRuns E w pre1 Z (zcost pre1) (fun Z1 =>
      (∀ y : Fin NV, ((y : ℕ) < 33 ∨ 38 < (y : ℕ)) → Z1.v y = Z.v y) ∧
      Z1.v 33 = OT ∧ Z1.v 34 = OT + 1 ∧ Z1.v 35 = LN ∧ Z1.v 36 = B0 ∧ Z1.v vOP = OP ∧
      Z1.a = Z.a ∧ ∀ q, Z1.e q = if q = B0 + ub * (2 * LN + 2) then (r : ℤ) else
        if q = B0 then ((LN * wg : ℕ) : ℤ) else Z.e q) := by
  have hB0 : (B0 : ℤ) < 2 ^ (w - 1) := lt_of_le_of_lt (by push_cast; nlinarith) hBb
  simp only [vJ, vKL, vU, vOP, vONE, vGB, vGK, vGW, vUB, vR, aOFFP, aOFFT] at *
  have hF : ((j : ℤ) * KL + u).toNat = j * KL + u := by omega
  have hq : ((LN : ℤ) + 1 + (LN + 1)) * ub + B0 = ((B0 + ub * (2 * LN + 2) : ℕ) : ℤ) := by
    push_cast; ring
  have hq2 : ((B0 : ℤ) + ub * (2 * LN + 2)).toNat = B0 + ub * (2 * LN + 2) := by
    rw [show ((B0 : ℤ) + ub * (2 * LN + 2)) = ((B0 + ub * (2 * LN + 2) : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  refine zsl_runs _ _ ?_ ?_
  · simp only [pre1, seqs, zok, zsl, vJ, vKL, vU, vOP, vONE, vGB, vGK, vGW, vUB, vR, aOFFP, aOFFT, ZS.setv_v, ZS.setv_a, ZS.setv_e, ZS.sete_v, ZS.sete_a]
    simp [hJ, hKL, hU, hF, hOT, hLN, hONE, hB, hUB, hq]
    push_cast at hFb hBb ⊢
    exact ⟨⟨by positivity, hFb, hFw⟩, hOTb, hB0, by positivity, hBb⟩
  · simp only [pre1, seqs, zsl, vJ, vKL, vU, vOP, vONE, vGB, vGK, vGW, vUB, vR, aOFFP, aOFFT, ZS.setv_v, ZS.setv_a, ZS.setv_e, ZS.sete_v, ZS.sete_a, ZS.sete_e]
    refine ⟨fun y hy => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q => ?_⟩
    · have h1 : y ≠ 33 := by rintro rfl; exact absurd hy (by decide)
      have h2 : y ≠ 34 := by rintro rfl; exact absurd hy (by decide)
      have h3 : y ≠ 35 := by rintro rfl; exact absurd hy (by decide)
      have h4 : y ≠ 36 := by rintro rfl; exact absurd hy (by decide)
      have h5 : y ≠ 37 := by rintro rfl; exact absurd hy (by decide)
      have h6 : y ≠ 38 := by rintro rfl; exact absurd hy (by decide)
      simp [h1, h2, h3, h4, h5, h6]
    all_goals simp [hJ, hKL, hU, hF, hOT, hLN, hONE, hB, hUB, hGW, hOP, hR, hq, hq2]

theorem dec_val (wg : ℕ) (m : ℤ → BitVec wg) :
    (if 2 * ((m 0).toNat : ℤ) - 2 ^ wg < 0 then ((m 0).toNat : ℤ) else -1) =
      encA (decodeAnswer m) := by
  have hlt := (m 0).isLt
  unfold decodeAnswer
  rw [BitVec.toInt_eq_toNat_cond]
  have hc : ((2 : ℤ) ^ wg) = ((2 ^ wg : ℕ) : ℤ) := by push_cast; rfl
  by_cases h : 2 * (m 0).toNat < 2 ^ wg
  · have h1 : 2 * ((m 0).toNat : ℤ) - 2 ^ wg < 0 := by rw [hc]; omega
    rw [if_pos h1, if_pos h, if_neg (by omega)]; rfl
  · have h1 : ¬ (2 * ((m 0).toNat : ℤ) - 2 ^ wg < 0) := by rw [hc]; omega
    rw [if_neg h1, if_neg h, if_pos (by omega)]; rfl

theorem post3_zsl (w wg : ℕ) (hw : wg + 2 ≤ w) (Z : ZS) (v : ℕ) (hv : v < 2 ^ wg)
    (h33 : Z.v 33 = v) (hMW : Z.v vMW = 2 ^ wg) :
    zok w post3 Z ∧ (∀ y : Fin NV, y ≠ 33 → y ≠ 38 → (zsl post3 Z).v y = Z.v y) ∧
      (zsl post3 Z).v 33 = (if 2 * (v : ℤ) - 2 ^ wg < 0 then (v : ℤ) else -1) ∧
      (zsl post3 Z).a = Z.a ∧ (zsl post3 Z).e = Z.e := by
  have hpw : (2 : ℤ) ^ wg ≤ 2 ^ (w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlt : (v : ℤ) < 2 ^ wg := by exact_mod_cast hv
  simp only [vMW] at hMW
  have hc : (v : ℤ) + v - 2 ^ wg = 2 * (v : ℤ) - 2 ^ wg := by ring
  have hz : zok w post3 Z := by
    have ht := toInt_iv' (w := w) (x := 2 * (v : ℤ) - 2 ^ wg) (by omega) (by linarith) (by linarith)
    simp [post3, zok, zsl, vMW, h33, hMW, hc]
    simpa using ht
  set Zm := (Z.setv 38 (Z.v 33 + Z.v 33)).setv 38 (Z.v 33 + Z.v 33 - Z.v 32) with hZm
  have hres : zsl post3 Z = if 2 * (v : ℤ) - 2 ^ wg < 0 then Zm else Zm.setv 33 (-1) := by
    by_cases hcnd : 2 * (v : ℤ) - 2 ^ wg < 0
    · have h' : (v : ℤ) + v < 2 ^ wg := by linarith
      rw [if_pos hcnd]; simp [post3, zsl, vMW, hZm, h33, hMW, h']
    · have h' : ¬ ((v : ℤ) + v < 2 ^ wg) := by intro hh; apply hcnd; linarith
      rw [if_neg hcnd]; simp [post3, zsl, vMW, hZm, h33, hMW, h']
  rw [hres]
  refine ⟨hz, fun y h1 h2 => ?_, ?_, ?_, ?_⟩
  · split_ifs <;> simp [hZm, h1, h2]
  · split_ifs <;> simp [hZm, h33]
  · split_ifs <;> simp [hZm]
  · split_ifs <;> simp [hZm]

theorem post_spec (E : Env) (w wg : ℕ) (hw : wg + 2 ≤ w) (Z : ZS) (B0 : ℕ)
    (m : ℤ → BitVec wg) (h36 : Z.v 36 = B0) (hB0 : (B0 : ℤ) < 2 ^ (w - 1))
    (hMW : Z.v vMW = 2 ^ wg) (hONE : Z.v vONE = 1) (he : Z.e B0 % 2 ^ wg = (m 0).toNat) :
    ZRuns E w postC Z 20 (fun Z' =>
      (∀ y : Fin NV, y ≠ vGK → y ≠ 33 → y ≠ 38 → Z'.v y = Z.v y) ∧ Z'.v vGK = Z.v vGK + 1 ∧
      Z'.v 33 = encA (decodeAnswer m) ∧ Z'.a = Z.a ∧ Z'.e = Z.e) := by
  have hw1 : wg < w := by omega
  simp only [vGK, vMW, vONE] at *
  set Z1 := zsl post1 Z with hZ1
  have h1v : ∀ y : Fin NV, y ≠ 14 → y ≠ 38 → Z1.v y = Z.v y := by
    intro y h1 h2; simp [hZ1, post1, zsl, vGK, vONE, h1, h2]
  have h114 : Z1.v 14 = Z.v 14 + 1 := by simp [hZ1, post1, zsl, vGK, vONE, hONE]
  have h138 : Z1.v 38 = Z.e B0 := by simp [hZ1, post1, zsl, vGK, vONE, h36]
  have h1a : Z1.a = Z.a := by simp [hZ1, post1, zsl]
  have h1e : Z1.e = Z.e := by simp [hZ1, post1, zsl]
  set Z2 := Z1.setv 33 (Z1.v 38 % 2 ^ wg) with hZ2
  have h2v : ∀ y : Fin NV, y ≠ 14 → y ≠ 33 → y ≠ 38 → Z2.v y = Z.v y := by
    intro y h1 h2 h3; rw [hZ2, ZS.setv_v, if_neg h2]; exact h1v y h1 h3
  have h233 : Z2.v 33 = (m 0).toNat := by rw [hZ2, ZS.setv_v, if_pos rfl, h138, he]
  have h232 : Z2.v vMW = 2 ^ wg := by
    rw [h2v 32 (by decide) (by decide) (by decide)]; exact hMW
  obtain ⟨p1, p2, p3, p4, p5⟩ := post3_zsl w wg hw Z2 _ (m 0).isLt h233 h232
  refine ZRuns.mono (ZRuns.seq (zsl_runs (E := E) (w := w) post1 Z
    (by simp [post1, zok, zsl, vGK, vONE, h36, hB0]) (P := fun Z' => Z' = Z1) rfl)
    (fun Z1' hZ1' => ZRuns.seq (RS3_RR.N.A.zumodM (E := E) hw1 33 38 32 Z1' (by
      subst hZ1'; rw [h1v 32 (by decide) (by decide)]; exact hMW))
      (fun Z2' hZ2' => zsl_runs (E := E) (w := w) post3 Z2' ?_ ?_))) ?_ (fun _ h => h)
  · subst hZ1' hZ2'; exact p1
  · subst hZ1' hZ2'
    refine ⟨fun y h1 h2 h3 => by rw [p2 y h2 h3]; exact h2v y h1 h2 h3, ?_, ?_, ?_, ?_⟩
    · rw [p2 14 (by decide) (by decide), hZ2, ZS.setv_v, if_neg (by decide), h114]
    · rw [p3, dec_val]
    · rw [p4, hZ2, ZS.setv_a, h1a]
    · rw [p5, hZ2, ZS.setv_e, h1e]
  · simp [post1, post3, zcost, cC_m1]

/-! ## Frame to `CInv` -/

section fr
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem memOK_fr' (g : ℕ) {e e' : ℕ → ℤ} {a a' : Fin NA → ℕ → ℤ}
    (h : MemOK X Rl runs dr g e a) (hlo : ∀ q, q < X.gb → e' q = e q)
    (hreg : ∀ k m, (k < 3 ∨ (g ≤ k ∧ k < X.ub)) → e' (X.cell k m) = e (X.cell k m))
    (ha0 : a' aOFFP = a aOFFP) (ha1 : a' aOFFT = a aOFFT) (ha2 : a' aPR = a aPR) :
    MemOK X Rl runs dr g e' a' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun k hk hk' => (hlo k hk').trans (h1 k hk hk'), fun j => by rw [ha2]; exact h2 j,
    fun j k i => by rw [ha0, ha1]; exact h3 j k i, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    fun k hk hk' m => by rw [hreg k m (Or.inr ⟨hk, hk'⟩)]; exact h7 k hk hk' m, h8⟩
  · rw [hreg 0 _ (Or.inl (by decide))]; exact h4 v hv
  · rw [hreg 1 _ (Or.inl (by decide))]; exact h5 v hv
  · rw [hreg 2 _ (Or.inl (by decide))]; exact h6 v hv

theorem varsOK_set (g g' : ℕ) {Z Z' : ZS} (h : VarsOK X Rl g Z)
    (hv : ∀ y : Fin NV, (y : ℕ) < 14 → Z'.v y = Z.v y) (hg : Z'.v vGK = g') : VarsOK X Rl g' Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ := h
  exact ⟨by rw [hv vN (by decide)]; exact h1, by rw [hv vW (by decide)]; exact h2,
    by rw [hv vQB (by decide)]; exact h3, by rw [hv vNA (by decide)]; exact h4,
    by rw [hv vNB (by decide)]; exact h5, by rw [hv vNC (by decide)]; exact h6,
    by rw [hv vJJ (by decide)]; exact h7, by rw [hv vKK (by decide)]; exact h8,
    by rw [hv vLL (by decide)]; exact h9, by rw [hv vTT (by decide)]; exact h10,
    by rw [hv vSS (by decide)]; exact h11, by rw [hv vMX (by decide)]; exact h12,
    by rw [hv vGB (by decide)]; exact h13, by rw [hv vUB (by decide)]; exact h14, hg⟩

theorem cinv_of (j : Fin X.JJ) (i u : ℕ) (hi : i < X.cs.length) (hu : u < X.KK * X.LL) (Z Z' : ZS)
    (hD : DInv X Rl runs dr j i u Z) (hU : Z.v vU = u) (hO3 : Z.v vONE3 = 1)
    (hv : ∀ y : Fin NV, ((y : ℕ) < 33 ∨ (y : ℕ) = 39) → y ≠ vGK → Z'.v y = Z.v y)
    (hgk : Z'.v vGK = Z.v vGK + 1) (ha : ∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Z.a t)
    (he : ∀ q, (∀ m, q ≠ X.cell (tg0 X j i + u) m) → Z'.e q = Z.e q)
    (hans : ∀ (k : Fin X.KK) (i' : Fin X.LL), (k : ℕ) * X.LL + i' = u →
      Z'.v vANS2 = encA (RecoveryStorage3SUM.Variant.invOf X.cfg X.as.length X.bs.toFinset
        Rl.toFinset runs dr j k i' (residue (runs j).1 (X.cs.getD i 0)))) :
    CInv X Rl runs dr j i u Z' := by
  obtain ⟨hV, hM, hF, hMk, hDL, hT⟩ := hD
  have hlt := tg0_lt X j.2 hi
  have hge := tg0_ge X j i
  have hg4 := gRun_ge X j
  have hgl := gRun_lt X j.2
  have hreg : ∀ k m, k < X.ub → k ≠ tg0 X j i + u → Z'.e (X.cell k m) = Z.e (X.cell k m) :=
    fun k m hk hne => he _ (fun m' => cell_ne X m m' hk (by omega) hne)
  have hlo : ∀ q, q < X.gb → Z'.e q = Z.e q := fun q hq => he q (fun m' h => by
    have := cell_ge X (tg0 X j i + u) m'; omega)
  have hGK := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold CInv
  refine ⟨varsOK_set X Rl _ _ hV (fun y hy => hv y (Or.inl (by omega)) (by
      rintro rfl; exact absurd hy (by decide))) (by rw [hgk, hGK]; push_cast; ring), ?_, ?_, ?_,
    discList_fr _ hDL (hv vND (Or.inl (by decide)) (by decide)) (fun t => by rw [ha aDISC (by decide)]),
    ?_, by rw [hv vU (Or.inl (by decide)) (by decide), hU],
    by rw [hv vONE3 (Or.inl (by decide)) (by decide), hO3], hans⟩
  · refine memOK_fr' X Rl runs dr _ hM hlo (fun k m hk => hreg k m ?_ ?_) (ha 0 (by decide))
      (ha 1 (by decide)) (ha 2 (by decide))
    · rcases hk with hk | ⟨_, hk⟩ <;> omega
    · rcases hk with hk | ⟨hk, _⟩ <;> omega
  · exact fun k hk hk' m => by rw [hreg k m (by omega) (by omega)]; exact hF k (by omega) hk' m
  · exact marks_fr X _ _ hMk (fun m => hreg _ m (by omega) (by omega))
  · refine tcom_fr X Rl runs dr j i hT (fun y hy => hv y ?_ ?_) (fun k m hk => hreg k m ?_ ?_)
      (ha 3 (by decide))
    · unfold TV at hy; omega
    · rintro rfl; revert hy; unfold TV; decide
    · rcases hk with hk | hk | hk <;> omega
    · rcases hk with hk | hk | hk <;> omega

end fr

/-! ## Auxiliary facts -/

theorem storedWords_eq (X : QCtx) (hw : 0 < X.w) :
    storedWords X.w (storedLength X.mP) = X.W := by
  have hL : storedLength X.mP = X.W * X.w := X.hsto.1
  rw [hL]; unfold storedWords
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; omega
  · rw [Nat.succ_mul]; omega

theorem z0e_stored (X : QCtx) (hw : 0 < X.w) (a : ℕ) (ha : a < X.W) :
    X.Z0.e (a + 1) = (iv X.w (X.ws.getD a 0)).toInt := by
  show (X.m0 ((a + 1 : ℕ) : ℤ)).toInt = _
  congr 1
  have hW := storedWords_eq X hw
  have hL : storedLength X.mP = X.W * X.w := X.hsto.1
  unfold QCtx.m0 queryMemory
  push_cast
  rw [if_neg (by omega), if_neg (by omega), if_pos (by rw [hW]; omega)]
  have ht : ((a : ℤ) + 1).toNat - 1 = a := by omega
  have h2 : X.mP ((a : ℤ) + 1) = iv X.w (X.ws.getD a 0) := X.hsto.2 a ha
  rw [ht, h2]
  have hlt : (BitVec.ofInt X.w (X.ws.getD a 0)).toNat < 2 ^ (storedLength X.mP - a * X.w) := by
    refine lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hL]
    have : (a + 1) * X.w ≤ X.W * X.w := Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at this
    omega
  rw [Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem zrc_runs {E : Env} {w : ℕ} {s : HS} {Z : ZS} {k : ℕ} {P : ZS → Prop}
    (h : ∀ c, ZRC E w s Z c k (fun Z' c' => c' = c ∧ P Z')) : ZRuns E w s Z k P := by
  intro c
  exact Runs.mono (h c) le_rfl (by rintro A' c' ⟨Z', rfl, hc, hP⟩; exact ⟨hc, Z', rfl, hP⟩)

theorem pm_lt (A B R : Finset ℤ) (p x : ℕ) (hp : 0 < p) : paddedMap A B R p x < 2 * p := by
  have hx := Nat.mod_lt x hp
  unfold paddedMap
  split
  · split_ifs
    all_goals first
    | omega
    | (unfold residue
       rename_i ab _ _
       have h1 := Int.emod_lt_of_pos (ab.1 + ab.2) (show (0 : ℤ) < p by exact_mod_cast hp)
       have h2 := Int.emod_nonneg (ab.1 + ab.2) (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne')
       omega)
  · omega

theorem flat_lt (X : QCtx) (j u : ℕ) (hj : j < X.JJ) (hu : u < X.KK * X.LL) (hc : 1 ≤ X.cs.length) :
    j * (X.KK * X.LL) + u + 5 ≤ X.ub := by
  unfold QCtx.ub
  have h1 : j * (X.KK * X.LL) + u < (j + 1) * (X.KK * X.LL) := by rw [Nat.succ_mul]; omega
  have h2 : (j + 1) * (X.KK * X.LL) ≤ X.JJ * (X.KK * X.LL) := Nat.mul_le_mul_right _ hj
  have h3 : X.KK * X.LL ≤ 2 + X.cs.length * X.KK * X.LL := by
    have : X.KK * X.LL ≤ X.cs.length * (X.KK * X.LL) := Nat.le_mul_of_pos_left _ hc
    rw [← Nat.mul_assoc] at this; omega
  have h4 : X.JJ * (X.KK * X.LL) ≤ X.JJ * (2 + X.cs.length * X.KK * X.LL) := Nat.mul_le_mul_left _ h3
  omega

theorem cost_bd (A B Q bQ wg lgn kpm t F : ℕ) (hA : A ≤ 100) (hQ : Q ≤ bQ)
    (hwg : wg ≤ bQ * (8 * lgn)) (hl : 1 ≤ lgn) (ht : t ≤ F)
    (hB : B ≤ (Q + 1) * (10 * (wg + Q) + 200)) :
    A + ((B + (t * (3 * 48 + (kpm + 20) + 2 + 245) + 5)) + 20) ≤
      ((bQ + 1) * (90 * bQ + 200) + kpm + 700) * (F + lgn + 1) := by
  have h1 : (Q + 1) * (10 * (wg + Q) + 200) ≤ (bQ + 1) * (10 * (bQ * (8 * lgn) + bQ) + 200) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : 10 * (bQ * (8 * lgn) + bQ) + 200 ≤ (90 * bQ + 200) * lgn := by nlinarith
  have h3 : (bQ + 1) * (10 * (bQ * (8 * lgn) + bQ) + 200) ≤ (bQ + 1) * (90 * bQ + 200) * lgn := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2
  have h4 : t * (3 * 48 + (kpm + 20) + 2 + 245) ≤ F * (kpm + 411) := by
    rw [show 3 * 48 + (kpm + 20) + 2 + 245 = kpm + 411 by ring]; exact Nat.mul_le_mul_right _ ht
  have e : ((bQ + 1) * (90 * bQ + 200) + kpm + 700) * (F + lgn + 1) =
      (bQ + 1) * (90 * bQ + 200) * lgn + (bQ + 1) * (90 * bQ + 200) * (F + 1) +
        F * (kpm + 411) + (kpm + 700) * (lgn + 1) + 289 * F := by ring
  rw [e]
  have : 0 ≤ (bQ + 1) * (90 * bQ + 200) * (F + 1) := Nat.zero_le _
  have : 1 ≤ (kpm + 700) * (lgn + 1) := by nlinarith
  have : 700 ≤ (kpm + 700) * (lgn + 1) := by nlinarith
  omega

/-! ## The call block -/

noncomputable def cst (S : QSt) (kpm : ℕ) : ℕ := (S.G.bQ + 1) * (90 * S.G.bQ + 200) + kpm + 700

theorem main (X : QCtx) (hS : X.S.OK) (hQL : X.S.G.Qfn.length ≤ X.S.G.bQ) (pm : HS) (kpm : ℕ)
    (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr)
    (hpm : ∀ (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) (Z : ZS),
      (∀ q, 1 ≤ q → q < X.gb → Z.e q = X.Z0.e q) → BitOK X Rl Z.e →
      Z.v vN = X.n → Z.v vMX = X.Mx → Z.v vGB = X.gb → Z.v vUB = X.ub → Z.v vP = (runs j).1 →
      Z.v vOP = 1 + partStart X Rl runs dr j k i →
      ∀ x : ℕ, (x : ℤ) < 2 ^ (X.w - 2) → Z.v vPMI = x →
      ZRuns E X.w pm Z kpm (fun Z' => Z'.v vPMO =
          (paddedMap (part ((runs j).2 k) i) X.bs.toFinset Rl.toFinset (runs j).1 x : ℤ) ∧
        (∀ y : Fin NV, (y : ℕ) < 56 → y ≠ vPMO → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧ Z'.e = Z.e))
    (j : Fin X.JJ) (i : ℕ) (hi : i < X.cs.length) (u : ℕ) (hu : u < X.KK * X.LL) (Z : ZS)
    (hD : DInv X Rl runs dr j i u Z) (hU : Z.v vU = u) (hO3 : Z.v vONE3 = 1) :
    ZRuns E X.w (code pm X.S.G.Qfn) Z (cst X.S kpm * shCall X) (CInv X Rl runs dr j i u) := by
  -- indices
  have hLL : 0 < X.LL := Nat.pos_of_ne_zero (by rintro h; rw [h, Nat.mul_zero] at hu; omega)
  have hkF : u / X.LL < X.KK := (Nat.div_lt_iff_lt_mul hLL).2 hu
  have hiF : u % X.LL < X.LL := Nat.mod_lt _ hLL
  have hku : u / X.LL * X.LL + u % X.LL = u := Nat.div_add_mod' u X.LL
  have hflat : flat X j ⟨u / X.LL, hkF⟩ ⟨u % X.LL, hiF⟩ = j * (X.KK * X.LL) + u := by
    unfold flat
    show ((j : ℕ) * X.KK + u / X.LL) * X.LL + u % X.LL = _
    calc ((j : ℕ) * X.KK + u / X.LL) * X.LL + u % X.LL
        = j * (X.KK * X.LL) + (u / X.LL * X.LL + u % X.LL) := by ring
      _ = j * (X.KK * X.LL) + u := by rw [hku]
  -- widths and layout
  obtain ⟨hw2, hwW, hgbA, h2p, hT1, hTp, hwin, hwgb, hceil⟩ := t1a_w X.S hS hQL X rfl Rl runs dr hst j
  set p := (runs j).1 with hp
  set wg := wgQ X.S p with hwgd
  obtain ⟨hlay1, hlay2, hlay3⟩ := t1a_lay X Rl runs dr hst j ⟨u / X.LL, hkF⟩ ⟨u % X.LL, hiF⟩
  set kF : Fin X.KK := ⟨u / X.LL, hkF⟩ with hkFd
  set iF : Fin X.LL := ⟨u % X.LL, hiF⟩ with hiFd
  set tl := tbl X Rl runs dr j kF iF with htl
  set TS := tabStart X Rl runs dr j kF iF with hTS
  set fg := RecoveryStorage3SUM.Variant.gMap X.bs.toFinset Rl.toFinset (runs j) kF iF with hfg
  have hp0 : 0 < p := by omega
  have hself : IsSelfMap (2 * p) fg := fun x _ => pm_lt _ _ _ p x hp0
  have hfit : tl.length * wg < 2 ^ wg := t1a_fit X.S hS (2 * p) X.TT fg (dr (j, kF, iF)) (by omega)
    hT1 (by omega) hself
  have hbQ : X.S.G.bQ ≤ wg := by
    rw [hwgd]; unfold wgQ wordWidth; exact Nat.le_mul_of_pos_right _ (by omega)
  have hwg5 : 5 ≤ wg := by
    have := hS.2.2.2.2.1; unfold bFit at this; omega
  have hgbW : X.W + 4 ≤ X.gb := by unfold QCtx.gb; omega
  -- DInv pieces
  have hV := hD.1
  have hM := hD.2.1
  have hT := hD.2.2.2.2.2
  have hglt := tg0_lt X j.2 hi
  have hg0 := tg0_ge X j i
  have hgR := gRun_ge X j
  set g := tg0 X j i + u with hgd
  set B0 := X.gb + g with hB0d
  have hub := ub_pos X
  -- values in Z
  have hZN : Z.v vN = X.n := hV.1
  have hZMX : Z.v vMX = X.Mx := hV.2.2.2.2.2.2.2.2.2.2.2.1
  have hZGB : Z.v vGB = X.gb := hV.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hZUB : Z.v vUB = X.ub := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hZGK : Z.v vGK = (g : ℕ) := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hZJ : Z.v vJ = ((j : ℕ) : ℤ) := hT.2.2.1
  have hZONE : Z.v vONE = 1 := hT.2.2.2.1
  have hZBit : BitOK X Rl Z.e := hT.2.2.2.2.2.2.2.2.1
  have hZP : Z.v vP = (p : ℤ) := hT.2.2.2.2.2.2.2.2.2.2.1
  have hZR : Z.v vR = (residue p (X.cs.getD i 0) : ℤ) := hT.2.2.2.2.2.2.2.2.2.2.2.1
  have hZGW : Z.v vGW = (wg : ℤ) := hT.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hZMW : Z.v vMW = 2 ^ wg := hT.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hZKL : Z.v vKL = ((X.KK * X.LL : ℕ) : ℤ) := by rw [hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; push_cast; ring
  have hoff := hM.2.2.1 j kF iF
  -- numeric bounds
  have h32 : 32 ≤ 2 ^ wg := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hwg5)
  have h32u : X.ub * 32 ≤ X.ub * 2 ^ wg := Nat.mul_le_mul_left _ h32
  have hcs : 1 ≤ X.cs.length := by omega
  have hFl := flat_lt X j u j.2 hu hcs
  have hpw : 2 ^ wg = 2 * 2 ^ (wg - 1) := by rw [← pow_succ']; congr 1; omega
  have hLN2 : 2 * tl.length + 2 ≤ 2 ^ wg := by
    have : 2 * tl.length ≤ tl.length * wg := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hBhi : B0 + X.ub * (2 * tl.length + 2) < 2 ^ (X.w - 1) := by
    have := Nat.mul_le_mul_left X.ub hLN2
    omega
  have hLNe : Z.e (1 + TS) = (tl.length : ℤ) := by
    rw [Nat.add_comm, hM.1 _ (by omega) (by omega), z0e_stored X (by omega) TS (by omega), hlay2]
    have h0 : (0 : ℤ) ≤ 2 ^ (X.w - 1) := by positivity
    exact toInt_iv' (by omega) (by omega)
      (by exact_mod_cast (show tl.length < 2 ^ (X.w - 1) by omega))
  have hops : ∀ I ∈ X.S.G.Qfn, OpsOK wg I := by
    intro I hI
    apply OpsOK_of_opsz
    have h1 : opAbsQ I ≤ (X.S.G.Qfn.map opAbsQ).sum := List.le_sum_of_mem (List.mem_map_of_mem hI)
    have h2 : opsz I = opAbsQ I := by
      rcases I with I | ⟨i, j⟩
      · cases I <;> rfl
      · rfl
    have h3 := hS.2.2.2.2.2.1; unfold opBoundQ at h3; omega
  set tt := ⌈X.S.G.CQ * Real.log (((2 * p : ℕ) : ℝ) + 2) ^ X.S.G.eQ * (X.TT : ℝ)⌉₊ with htt
  refine ZRuns.mono (ZRuns.seq
    (k2 := RS3_RR.N.setupNCost wg X.S.G.Qfn + (tt * (3 * 48 + (kpm + 20) + 2 + 245) + 5) + 20)
    (pre1_spec E X.w Z j (X.KK * X.LL) u (1 + TS) tl.length B0 X.ub wg
    (residue p (X.cs.getD i 0)) (1 + partStart X Rl runs dr j kF iF) hZJ hZKL hU
    (by unfold Win; omega) (by exact_mod_cast (show j * (X.KK * X.LL) + u < 2 ^ (X.w - 1) by omega))
    (by rw [← hflat]; exact hoff.1) (by rw [← hflat, hoff.2]; push_cast; ring)
    (by exact_mod_cast (show 1 + TS < 2 ^ (X.w - 1) by omega)) hLNe hZONE
    (by rw [hZGB, hZGK, hB0d]; push_cast; ring) hZGW hZUB hZR (by exact_mod_cast hBhi))
    (fun Z1 hZ1 => ?_)) ?_ (fun _ h => h)
  · obtain ⟨h1v, h133, h134, h135, h136, h137, h1a, h1e⟩ := hZ1
    set r := residue p (X.cs.getD i 0) with hr
    set LN := tl.length with hLNd
    set S0 := TS + 2 with hS0
    have hrp : r < p := by
      rw [hr]; unfold residue
      have h1 := Int.emod_lt_of_pos (X.cs.getD i 0) (show (0 : ℤ) < p by exact_mod_cast hp0)
      have h2 := Int.emod_nonneg (X.cs.getD i 0) (show (p : ℤ) ≠ 0 by exact_mod_cast hp0.ne')
      omega
    have hcow : ∀ k mm, k < X.ub → k ≠ g → ∀ m', X.cell k mm ≠ B0 + X.ub * m' :=
      fun k mm hk hne m' => by
        have := cell_ne X mm m' hk (show g < X.ub by omega) hne
        unfold QCtx.cell at this ⊢; rw [hB0d]; omega
    have hlo : ∀ q, q < X.gb → ∀ m', q ≠ B0 + X.ub * m' := fun q hq m' => by rw [hB0d]; omega
    have h1nc : ∀ q, (∀ m, q ≠ B0 + X.ub * m) → Z1.e q = Z.e q := fun q hq => by
      rw [h1e, if_neg (hq _), if_neg (by simpa using hq 0)]
    let Jc : ZS → Prop := fun Z' => (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z1.v y) ∧
      (∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Z1.a t) ∧
      (∀ q, (∀ m, q ≠ B0 + X.ub * m) → Z'.e q = Z1.e q)
    have hLNa : (LN : ℤ) < 2 ^ (wg - 1) := by exact_mod_cast (show LN < 2 ^ (wg - 1) by omega)
    have hSB : S0 + LN ≤ B0 := by omega
    have hA : (B0 : ℤ) + X.ub * 2 ^ wg < 2 ^ (X.w - 1) := by
      exact_mod_cast (show B0 + X.ub * 2 ^ wg < 2 ^ (X.w - 1) by omega)
    have hJp : ∀ Z', Jc Z' → Z'.v 34 = S0 ∧ Z'.v 35 = LN ∧ Z'.v 36 = B0 ∧ Z'.v 13 = X.ub :=
      fun Z' hJ => ⟨by rw [hJ.1 34 (by decide), h134, hS0]; push_cast; ring,
        by rw [hJ.1 35 (by decide), h135], by rw [hJ.1 36 (by decide), h136],
        by rw [hJ.1 13 (by decide), h1v 13 (by decide)]; exact hZUB⟩
    have jframe : ∀ Z Z', Jc Z → (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) →
        (∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Z.a t) → Z'.e = Z.e → Jc Z' :=
      fun Z Z' hJ hv ha he => ⟨fun y hy => (hv y hy).trans (hJ.1 y hy),
        fun t ht => (ha t ht).trans (hJ.2.1 t ht), fun q hq => by rw [he]; exact hJ.2.2 q hq⟩
    have hJw : ∀ Z Z' z (u : ℤ), Jc Z → InGr wg z → (∀ y : Fin NV, (y : ℕ) < 56 → Z'.v y = Z.v y) →
        Z'.a = Z.a → (∀ p, Z'.e p = if p = RS3_RR.N.A.cowS B0 X.ub z then u else Z.e p) → Jc Z' :=
      fun Z Z' z u hJ _ hv ha he => ⟨fun y hy => (hv y (by omega)).trans (hJ.1 y hy),
        fun t ht => by rw [ha]; exact hJ.2.1 t ht,
        fun q hq => by rw [he q, if_neg (by unfold RS3_RR.N.A.cowS; exact hq _)]; exact hJ.2.2 q hq⟩
    have ev : ∀ Z' x, Jc Z' → InGr wg x → Z'.v EIN = x → Z'.v MV = 2 ^ wg →
        ZRuns E X.w (evB pm) Z' (kpm + 20) (fun Z'' =>
          Z''.v EOUT = ((evalV (2 * p) fg x % 2 ^ wg : ℕ) : ℤ) ∧
          (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ EOUT → Z''.v y = Z'.v y) ∧
          (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z''.a t = Z'.a t) ∧
          (∀ z, InGr wg z → RS3_RR.N.A.cowImg wg S0 LN B0 X.ub Z'' z =
            RS3_RR.N.A.cowImg wg S0 LN B0 X.ub Z' z) ∧ Jc Z'') := by
      intro Z' x hJ hx hE _
      have hpw1 : (2 : ℤ) ^ (wg - 1) ≤ 2 ^ (X.w - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpw2 : (2 : ℤ) ^ (X.w - 2) ≤ 2 ^ (X.w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2pz : (2 * p : ℤ) + 2 ≤ 2 ^ (wg - 1) := by exact_mod_cast h2p
      have hpw3 : (2 : ℤ) ^ (X.w - 2) < 2 ^ (X.w - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have hP24 : Z'.v 24 = (p : ℤ) := by rw [hJ.1 24 (by decide), h1v 24 (by decide)]; exact hZP
      have hx1 := hx.1
      have hx2 := hx.2
      refine (evB_runs E X.w (by omega) pm kpm p Z' x hE hP24
        (abs_lt.2 ⟨by linarith, by linarith⟩) (by positivity) (by linarith)
        (paddedMap (part ((runs j).2 kF) iF) X.bs.toFinset Rl.toFinset p x.toNat) ?_).mono le_rfl ?_
      · intro Z2 hv2 ha2 he2 h58 hx0 hxp
        have hq : ∀ q, 1 ≤ q → q < X.gb → Z2.e q = X.Z0.e q := fun q hq1 hq2 => by
          rw [he2, hJ.2.2 q (hlo q hq2), h1nc q (hlo q hq2)]; exact hM.1 q hq1 hq2
        have hbit : BitOK X Rl Z2.e := bitOK_fr X Rl hZBit (fun k mm hk => by
          rw [he2, hJ.2.2 _ (hcow k mm (by omega) (by omega)), h1nc _ (hcow k mm (by omega) (by omega))])
        have hvv : ∀ y : Fin NV, (y : ℕ) < 33 → Z2.v y = Z.v y := fun y hy => by
          rw [hv2 y (by omega), hJ.1 y (by omega), h1v y (Or.inl hy)]
        exact hpm j kF iF Z2 hq hbit (by rw [hvv vN (by decide)]; exact hZN)
          (by rw [hvv vMX (by decide)]; exact hZMX) (by rw [hvv vGB (by decide)]; exact hZGB)
          (by rw [hvv vUB (by decide)]; exact hZUB) (by rw [hvv vP (by decide)]; exact hZP)
          (by rw [hv2 vOP (by decide), hJ.1 vOP (by decide)]; exact h137) x.toNat
          (by rw [Int.toNat_of_nonneg hx0]; linarith)
          (by show Z2.v 58 = _; rw [h58, Int.toNat_of_nonneg hx0])
      · rintro Z'' ⟨h53, hfr, ha'', he''⟩
        refine ⟨?_, fun y h1 h2 h3 => hfr y h2 h3, fun t _ => by rw [ha''],
          fun z _ => by rw [RS3_RR.N.A.cowImg_fr wg S0 LN B0 X.ub Z' Z'' he''],
          ⟨fun y hy => by
            rw [hfr y (by omega) (by rintro rfl; exact absurd hy (by decide)), hJ.1 y hy],
           fun t ht => by rw [ha'']; exact hJ.2.1 t ht, fun q hq => by rw [he'']; exact hJ.2.2 q hq⟩⟩
        show Z''.v 53 = _
        rw [h53]
        by_cases hc : 0 ≤ x ∧ x < 2 * (p : ℤ)
        · rw [if_pos hc, evalV, if_pos (by push_cast; exact hc),
            Nat.mod_eq_of_lt (lt_of_lt_of_le (show fg x.toNat < 2 * p from pm_lt _ _ _ p x.toNat hp0)
              (by omega))]
          try rfl
        · rw [if_neg hc, evalV, if_neg (by push_cast; exact hc)]; simp
    have cn := RS3_RR.N.A.cnZero_cn (E := E) (wh := X.w) (wg := wg) (wa := wg)
      (RS3_RR.N.A.cowImg wg S0 LN B0 X.ub) Jc
      (fun Z Z' _ he => RS3_RR.N.A.cowImg_fr wg S0 LN B0 X.ub Z Z' he)
      (fun Z Z' hJ hv ha he => jframe Z Z' hJ hv (fun t _ => by rw [ha]) he)
    let K := RS3_RR.N.A.cowCtx E X.w wg wg Jc 34 35 36 13 S0 LN B0 X.ub (evB pm) (kpm + 20)
      RS3_RR.N.A.cnZero 2 (fun _ => 0) (2 * p) fg (by omega) le_rfl hwW hub (by decide) hLNa hSB hA
      hJp jframe hJw ev cn
    have hwf := X.hwf
    rw [hst] at hwf
    obtain ⟨m, hm, hdec⟩ := hS.2.2.2.1.2.2 (2 * p) X.TT fg (by omega) hT1 (by omega) hself
      (dr (j, kF, iF)) (fun t => hwf.2.2.2.2.2 (j, kF, iF) t) (mPg wg tl) (storedAs_mPg wg tl hfit)
      r (by omega) (fun _ => 0)
    have hJ1 : Jc Z1 := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have hst' : ∀ z : ℕ, 1 ≤ z → z ≤ LN →
        Z1.e (S0 + z - 1) % 2 ^ wg = tl.getD (z - 1) 0 % 2 ^ wg := by
      intro z hz1 hz2
      have hq : S0 + z - 1 < X.gb := by omega
      rw [h1nc _ (hlo _ hq), hM.1 _ (by omega) hq, show S0 + z - 1 = (TS + z) + 1 by omega,
        z0e_stored X (by omega) (TS + z) (by omega), show TS + z = TS + 1 + (z - 1) by omega,
        hlay3 (z - 1) (by omega)]
      exact bmod_mod _ (by omega)
    have hpos : 0 < X.ub * (2 * LN + 2) := Nat.mul_pos hub (by omega)
    have hB0' : Z1.e B0 = LN * wg := by
      rw [h1e, if_neg (by omega), if_pos rfl]; push_cast; ring
    have hY : Z1.e (B0 + X.ub * (2 * LN + 2)) = r := by rw [h1e, if_pos rfl]
    have hz : ∀ mm, mm ≠ 0 → mm ≠ 2 * LN + 2 → Z1.e (B0 + X.ub * mm) = 0 := by
      intro mm h0 h2
      have hm0 : 0 < X.ub * mm := Nat.mul_pos hub (Nat.pos_of_ne_zero h0)
      rw [h1e, if_neg (fun h => h2 (Nat.eq_of_mul_eq_mul_left hub (by omega))), if_neg (by omega)]
      have := hD.2.2.1 g le_rfl (by omega) mm
      unfold QCtx.cell at this; rw [hB0d]; exact this
    have hG : ∀ z, InGr wg z → RS3_RR.N.A.cowImg wg S0 LN B0 X.ub Z1 z =
        ((queryMemory wg (mPg wg tl) [(r : ℤ)] z).toNat : ℤ) := fun z _ =>
      img0 wg S0 LN B0 X.ub Z1 tl r rfl hw2 hfit (by omega) hst' hB0' hY hz z
    have hI := zrc_runs (E := E) (w := X.w) (s := RS3_RR.N.A.interpA (blk pm) X.S.G.Qfn) (Z := Z1)
      (k := RS3_RR.N.setupNCost wg X.S.G.Qfn + (tt * (3 * 48 + (kpm + 20) + 2 + 245) + 5))
      (P := fun Z' => (∀ z, InGr wg z → RS3_RR.N.A.cowImg wg S0 LN B0 X.ub Z' z =
        ((m z).toNat : ℤ)) ∧ Jc Z')
      (fun c => RecoveryStorage3SUM.QR.t1a_cf K X.S.G.Qfn hops hwin hS.2.2.2.1.2.1 hm hJ1 hG
        (by show Z1.v 39 = (wg : ℤ); rw [h1v 39 (by decide)]; exact hZGW) c)
    refine ZRuns.seq hI (fun Z2 hZ2 => ?_)
    obtain ⟨hG2, hJ2⟩ := hZ2
    have hIn0 : InGr wg 0 := ⟨neg_nonpos.mpr (by positivity), by positivity⟩
    have h0 := hG2 0 hIn0
    have hcs0 : RS3_RR.N.A.cowS B0 X.ub 0 = B0 := by simp [RS3_RR.N.A.cowS, zig]
    simp [RS3_RR.N.A.cowImg, hcs0] at h0
    have h236 : Z2.v 36 = B0 := by rw [hJ2.1 36 (by decide), h136]
    have h2MW : Z2.v vMW = 2 ^ wg := by rw [hJ2.1 vMW (by decide), h1v vMW (by decide)]; exact hZMW
    have h2ONE : Z2.v vONE = 1 := by rw [hJ2.1 vONE (by decide), h1v vONE (by decide)]; exact hZONE
    refine (post_spec E X.w wg (by omega) Z2 B0 m h236
      (by exact_mod_cast (show B0 < 2 ^ (X.w - 1) by omega)) h2MW h2ONE h0).mono le_rfl ?_
    rintro Z3 ⟨h3v, h3gk, h333, h3a, h3e⟩
    refine cinv_of X Rl runs dr j i u hi hu Z Z3 hD hU hO3 (fun y hy hne => ?_) ?_ (fun t ht => ?_)
      (fun q hq => ?_) (fun k i' hki => ?_)
    · have hy33 : y ≠ 33 := by rintro rfl; revert hy; decide
      have hy38 : y ≠ 38 := by rintro rfl; revert hy; decide
      rw [h3v y hne hy33 hy38, hJ2.1 y (by omega), h1v y (by omega)]
    · rw [h3gk, hJ2.1 vGK (by decide), h1v vGK (by decide)]
    · rw [h3a, hJ2.2.1 t ht, h1a]
    · have hq' : ∀ mm, q ≠ B0 + X.ub * mm := fun mm => by
        have := hq mm; unfold QCtx.cell at this; rw [hB0d]; exact this
      rw [h3e, hJ2.2.2 q hq', h1nc q hq']
    · have hk : u / X.LL = k := by
        rw [← hki, Nat.add_comm, Nat.add_mul_div_right _ _ hLL, Nat.div_eq_of_lt i'.2, Nat.zero_add]
      have hi' : u % X.LL = i' := by
        rw [← hki, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i'.2]
      have e1 : k = kF := Fin.ext hk.symm
      have e2 : i' = iF := Fin.ext hi'.symm
      subst e1 e2
      show Z3.v 33 = _
      rw [h333]
      exact congrArg encA hdec
  · have hA0 : zcost pre1 ≤ 100 := by
      simp only [pre1, seqs, zcost]; have := cA_le aOFFP; have := cA_le aOFFT; linarith
    have hB := RS3_RR.N.A.setupA_cost wg wg le_rfl X.S.G.Qfn hops
    have hl : 1 ≤ X.lgn := by unfold QCtx.lgn; omega
    have := cost_bd (zcost pre1) (RS3_RR.N.setupNCost wg X.S.G.Qfn) X.S.G.Qfn.length X.S.G.bQ wg
      X.lgn kpm tt (fnSteps X) hA0 hQL hwgb hl hceil hB
    unfold cst shCall; linarith

end RS3_QT_t1a

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) (hQL : S.G.Qfn.length ≤ S.G.bQ) :
    ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ (j : Fin X.JJ) (i : ℕ), i < X.cs.length → ∀ u < X.KK * X.LL, ∀ Z : ZS,
      DInv X Rl runs dr j i u Z → Z.v vU = u → Z.v vONE3 = 1 →
      ZRuns E X.w ph Z (k₀ * shCall X) (CInv X Rl runs dr j i u) := by
  obtain ⟨pm, hc, he, kpm, hpm⟩ := RecoveryStorage3SUM.QR.t_pm S hS
  obtain ⟨c1, c2⟩ := RS3_QT_t1a.code_free pm S.G.Qfn hc he
  refine ⟨RS3_QT_t1a.code pm S.G.Qfn, c1, c2, RS3_QT_t1a.cst S kpm, ?_⟩
  intro X hXS E Rl runs dr hst j i hi u hu Z hD hU hO3
  subst hXS
  exact RS3_QT_t1a.main X hS hQL pm kpm E Rl runs dr hst
    (fun j k i Z => hpm X rfl E Rl runs dr hst j k i Z) j i hi u hu Z hD hU hO3

