-- Prove2me | solution 1 for Q772.Poly.finTail_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:37:03.5742+00:00
-- url     : https://prove2.me/submissions/e9196f2b-a5f4-4103-b8d6-9edd10b2f254

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_fa.hex_db.Thm_Q772_Poly_ap_q809l
import Theorems.hex_a9.hex_ae.Thm_Q772_Poly_at_add_q809l
import Theorems.hex_5b.hex_e3.Thm_Q772_Poly_carry32_q809l
import Theorems.hex_10.hex_e8.Thm_Q772_Poly_code_wrote_q809l
import Theorems.hex_8a.hex_50.Thm_Q772_Poly_ex_ret_q809l
import Theorems.hex_08.hex_5c.Thm_Q772_Poly_f_adc64_q809l
import Theorems.hex_3c.hex_04.Thm_Q772_Poly_f_add32lsr_q809l
import Theorems.hex_32.hex_7b.Thm_Q772_Poly_f_add64_q809l
import Theorems.hex_30.hex_2e.Thm_Q772_Poly_f_addi32_q809l
import Theorems.hex_55.hex_31.Thm_Q772_Poly_f_adds32_q809l
import Theorems.hex_fb.hex_a1.Thm_Q772_Poly_f_and32_q809l
import Theorems.hex_67.hex_67.Thm_Q772_Poly_f_lsr32_q809l
import Theorems.hex_e6.hex_2c.Thm_Q772_Poly_f_orr32w_q809l
import Theorems.hex_f6.hex_07.Thm_Q772_Poly_f_orri32_q809l
import Theorems.hex_3b.hex_9d.Thm_Q772_Poly_f_sbfm31_q809l
import Theorems.hex_30.hex_d3.Thm_Q772_Poly_f_subi32_q809l
import Theorems.hex_05.hex_c1.Thm_Q772_Poly_f_ubfm32_q809l
import Theorems.hex_c8.hex_5b.Thm_Q772_Poly_fin_words_q809l
import Theorems.hex_da.hex_3b.Thm_Q772_Poly_inR_inv_q809l
import Theorems.hex_11.hex_d2.Thm_Q772_Poly_inR_q809l
import Theorems.hex_69.hex_74.Thm_Q772_Poly_kblk_q809l
import Theorems.hex_ec.hex_33.Thm_Q772_Poly_kldpPost_q809l
import Theorems.hex_fd.hex_c3.Thm_Q772_Poly_kldpW_q809l
import Theorems.hex_19.hex_5f.Thm_Q772_Poly_kldpX_sp_q809l
import Theorems.hex_3f.hex_ef.Thm_Q772_Poly_kldrW_q809l
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
import Theorems.hex_d3.hex_a6.Thm_Q772_Poly_kstpW_q809l
import Theorems.hex_06.hex_df.Thm_Q772_Poly_kstr_q809l
import Theorems.hex_83.hex_1f.Thm_Q772_Poly_lo32_zx_q809l
import Theorems.hex_9d.hex_80.Thm_Q772_Poly_mk1_q809l
import Theorems.hex_fc.hex_0b.Thm_Q772_Poly_mk26_q809l
import Theorems.hex_51.hex_2b.Thm_Q772_Poly_mk5_q809l
import Theorems.hex_f9.hex_18.Thm_Q772_Poly_mkfc_q809l
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l
import Theorems.hex_60.hex_74.Thm_Q772_Poly_s_add32_q809l
import Theorems.hex_76.hex_51.Thm_Q772_Poly_s_addlsr_q809l
import Theorems.hex_46.hex_f3.Thm_Q772_Poly_s_andi32_q809l
import Theorems.hex_ea.hex_e7.Thm_Q772_Wrote_refl_q809l
import Theorems.hex_15.hex_73.Thm_Q772_Wrote_rwN_q809l
import Theorems.hex_cc.hex_d9.Thm_Q772_Wrote_trans_q809l
import Theorems.hex_3c.hex_f9.Thm_Q772_Wrote_w32_q809l
import Theorems.hex_bc.hex_a5.Thm_Q772_canRead_rw_q809l
import Theorems.hex_7f.hex_4f.Thm_Q772_read32_write32_apart_q809l
import Theorems.hex_24.hex_b4.Thm_Q772_read32_write32_same_q809l
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l

section
-- module Solutions.Q809L.Q772.PolyFinT
/-!
# q772 Poly1305: executing the final reduction of `finish`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

set_option maxHeartbeats 8000000 in
theorem finTail_q809l_oai {E : Bool → State} (hR : Run E s₀) (B X T ret : BitVec 64)
    (g19 g20 g29 : Bool → BitVec 64) (h : Bool → L5) (K0 K1 K2 K3 : Bool → BitVec 32)
    (V : Bool → Vw)
    (hV : ∀ b, TailIn (V b) B X T ret (g19 b) (g20 b) (g29 b) (h b) (K0 b) (K1 b) (K2 b) (K3 b))
    (hra : ∀ (pc : BitVec 64), 0x1006000 ≤ pc.toNat → ∀ b, pc ≠ (s₀ b).regs.read 30)
    (cont : ∀ W : Bool → Vw, (∀ b, TailOut (V b) (W b) B X T ret (g19 b) (g20 b) (g29 b)
      (tagNum (h b) (K0 b) (K1 b) (K2 b) (K3 b))) →
      Reach k s₀ (fun b => mk (E b) (W b) ret) Q)
    (hTS : ∀ b, (T + 32#64).toNat ≤ (s₀ b).sp.toNat) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x10065bc#64) Q := by
  have bb : B.toNat + 96 < 2 ^ 64 := (hV false).bb
  have xx : X.toNat + 16 ≤ 2 ^ 64 := (hV false).xx
  have al : (T &&& 0b1111#64) = 0#64 := (hV false).al
  obtain ⟨A, hA⟩ : ∃ A : BitVec 64 → Prop, A = fun x => InRange (at_ B 36) 20 x ∨ InRange X 16 x :=
    ⟨_, rfl⟩
  have rwA : ∀ b x, A x → IsRw (V b).m x := fun b x hx => by
    rw [hA] at hx
    rcases hx with hx | hx
    · obtain ⟨j, hj, e⟩ := inR_inv_q809l B x bb 36 20 (by omega) hx
      rw [e]
      have := (hV b).rwB (36 + j) (by omega)
      rwa [at_add_q809l, Nat.zero_add] at this
    · unfold InRange at hx
      have e : x = at_ X (x.toNat - X.toNat) := by
        apply BitVec.eq_of_toNat_eq
        have := x.isLt
        show _ = (X + BitVec.ofNat 64 _).toNat
        rw [toNat_add_of_q809l X _ (by omega)]; omega
      have := (hV b).rwX (x.toNat - X.toNat) (by omega)
      rw [at_add_q809l, Nat.zero_add] at this
      rwa [← e] at this
  have wV : ∀ b, Wrote A (V b).m (V b).m := fun b => Wrote.refl_q809l _ _
  have cdW : ∀ b (m : Memory), Wrote A (V b).m m → Code m := fun b m w =>
    code_wrote_q809l (hV b).code w (rwA b)
  have rwB : ∀ b (m : Memory), Wrote A (V b).m m → ∀ c, c + 4 ≤ 96 → RwN m (at_ B c) 4 :=
    fun b m w c hc => w.rwN_q809l (fun i hi => by
      rw [at_add_q809l]
      have := (hV b).rwB (c + i) (by omega)
      rwa [at_add_q809l, Nat.zero_add] at this)
  have rwX : ∀ b (m : Memory), Wrote A (V b).m m → ∀ c, c + 4 ≤ 16 → RwN m (at_ X c) 4 :=
    fun b m w c hc => w.rwN_q809l (fun i hi => by
      rw [at_add_q809l]
      have := (hV b).rwX (c + i) (by omega)
      rwa [at_add_q809l, Nat.zero_add] at this)
  have rdB : ∀ b (m : Memory), Wrote A (V b).m m → ∀ c, c + 4 ≤ 96 → m.canRead (at_ B c) 4 = true :=
    fun b m w c hc => canRead_rw_q809l (rwB b m w c hc)
  have inB : ∀ b c, 36 ≤ c → c + 4 ≤ 56 → InSet A (at_ B c) 4 ∧ RwN (V b).m (at_ B c) 4 :=
    fun b c h1 h2 => ⟨fun i hi => by
      rw [hA, at_add_q809l]
      left
      have := inR_q809l B bb 36 20 (c - 36 + i) (by omega) (by omega)
      rwa [show 36 + (c - 36 + i) = c + i by omega] at this, rwB b _ (wV b) c (by omega)⟩
  have inB : ∀ b c, 36 ≤ c ∧ c + 4 ≤ 56 → InSet A (at_ B c) 4 ∧ RwN (V b).m (at_ B c) 4 :=
    fun b c h => inB b c h.1 h.2
  have inX : ∀ b c, c + 4 ≤ 16 → InSet A (at_ X c) 4 ∧ RwN (V b).m (at_ X c) 4 :=
    fun b c h => ⟨fun i hi => by
      rw [hA, at_add_q809l]
      right
      show InRange X 16 (X + BitVec.ofNat 64 (c + i))
      unfold InRange
      rw [toNat_add_of_q809l X _ (by omega)]; omega, rwX b _ (wV b) c h⟩
  have wA : ∀ b (m : Memory) (a : BitVec 64) (v : BitVec 32), Wrote A (V b).m m →
      InSet A a 4 ∧ RwN (V b).m a 4 → Wrote A (V b).m (m.write32 a v) := fun b m a v w h =>
    w.trans_q809l (Wrote.w32_q809l v h.1 (w.rwN_q809l h.2))
  have ead4 : ∀ c : Nat, at_ B c + 4#64 = at_ B (c + 4) := fun c => at_add_q809l B c 4
  have hraL : ∀ (o n len : Nat), 0x5000 ≤ o → n < len → o + 4 * len ≤ 0x6000 → ∀ b,
      BitVec.ofNat 64 (0x1001000 + o) + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30 := by
    intro o n len h1 h2 h3 b
    refine hra _ ?_ b
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨h0, eh0⟩ : ∃ y : Bool → BitVec 32, y = fun b => BitVec.ofNat 32 (h b).l0 := ⟨_, rfl⟩
  obtain ⟨h1, eh1⟩ : ∃ y : Bool → BitVec 32, y = fun b => BitVec.ofNat 32 (h b).l1 := ⟨_, rfl⟩
  obtain ⟨h2, eh2⟩ : ∃ y : Bool → BitVec 32, y = fun b => BitVec.ofNat 32 (h b).l2 := ⟨_, rfl⟩
  obtain ⟨h3, eh3⟩ : ∃ y : Bool → BitVec 32, y = fun b => BitVec.ofNat 32 (h b).l3 := ⟨_, rfl⟩
  obtain ⟨h4, eh4⟩ : ∃ y : Bool → BitVec 32, y = fun b => BitVec.ofNat 32 (h b).l4 := ⟨_, rfl⟩
  obtain ⟨k0, ek0⟩ : ∃ y : Bool → BitVec 32, y = K0 := ⟨_, rfl⟩
  obtain ⟨k1, ek1⟩ : ∃ y : Bool → BitVec 32, y = K1 := ⟨_, rfl⟩
  obtain ⟨k2, ek2⟩ : ∃ y : Bool → BitVec 32, y = K2 := ⟨_, rfl⟩
  obtain ⟨k3, ek3⟩ : ∃ y : Bool → BitVec 32, y = K3 := ⟨_, rfl⟩
  obtain ⟨x1, dx1⟩ : ∃ y : Bool → BitVec 32, y = fun b => h1 b + h0 b >>> 26 := ⟨_, rfl⟩
  have e1 : ∀ b, x1 b = h1 b + h0 b >>> 26 := fun b => by rw [dx1]
  obtain ⟨x2, dx2⟩ : ∃ y : Bool → BitVec 32, y = fun b => h0 b &&& m26 := ⟨_, rfl⟩
  have e2 : ∀ b, x2 b = h0 b &&& m26 := fun b => by rw [dx2]
  obtain ⟨x3, dx3⟩ : ∃ y : Bool → BitVec 32, y = fun b => h2 b + x1 b >>> 26 := ⟨_, rfl⟩
  have e3 : ∀ b, x3 b = h2 b + x1 b >>> 26 := fun b => by rw [dx3]
  obtain ⟨x4, dx4⟩ : ∃ y : Bool → BitVec 32, y = fun b => x1 b &&& m26 := ⟨_, rfl⟩
  have e4 : ∀ b, x4 b = x1 b &&& m26 := fun b => by rw [dx4]
  obtain ⟨x5, dx5⟩ : ∃ y : Bool → BitVec 32, y = fun b => h3 b + x3 b >>> 26 := ⟨_, rfl⟩
  have e5 : ∀ b, x5 b = h3 b + x3 b >>> 26 := fun b => by rw [dx5]
  obtain ⟨x6, dx6⟩ : ∃ y : Bool → BitVec 32, y = fun b => x3 b &&& m26 := ⟨_, rfl⟩
  have e6 : ∀ b, x6 b = x3 b &&& m26 := fun b => by rw [dx6]
  obtain ⟨x7, dx7⟩ : ∃ y : Bool → BitVec 32, y = fun b => h4 b + x5 b >>> 26 := ⟨_, rfl⟩
  have e7 : ∀ b, x7 b = h4 b + x5 b >>> 26 := fun b => by rw [dx7]
  obtain ⟨x8, dx8⟩ : ∃ y : Bool → BitVec 32, y = fun b => x5 b &&& m26 := ⟨_, rfl⟩
  have e8 : ∀ b, x8 b = x5 b &&& m26 := fun b => by rw [dx8]
  obtain ⟨x9, dx9⟩ : ∃ y : Bool → BitVec 32, y = fun b => x7 b >>> 26 := ⟨_, rfl⟩
  have e9 : ∀ b, x9 b = x7 b >>> 26 := fun b => by rw [dx9]
  obtain ⟨x10, dx10⟩ : ∃ y : Bool → BitVec 32, y = fun b => x7 b ||| 0xfc000000#32 := ⟨_, rfl⟩
  have e10 : ∀ b, x10 b = x7 b ||| 0xfc000000#32 := fun b => by rw [dx10]
  obtain ⟨x11, dx11⟩ : ∃ y : Bool → BitVec 32, y = fun b => x9 b + x9 b <<< 2 := ⟨_, rfl⟩
  have e11 : ∀ b, x11 b = x9 b + x9 b <<< 2 := fun b => by rw [dx11]
  obtain ⟨x12, dx12⟩ : ∃ y : Bool → BitVec 32, y = fun b => x11 b + x2 b := ⟨_, rfl⟩
  have e12 : ∀ b, x12 b = x11 b + x2 b := fun b => by rw [dx12]
  obtain ⟨x13, dx13⟩ : ∃ y : Bool → BitVec 32, y = fun b => x12 b &&& m26 := ⟨_, rfl⟩
  have e13 : ∀ b, x13 b = x12 b &&& m26 := fun b => by rw [dx13]
  obtain ⟨x14, dx14⟩ : ∃ y : Bool → BitVec 32, y = fun b => x4 b + x12 b >>> 26 := ⟨_, rfl⟩
  have e14 : ∀ b, x14 b = x4 b + x12 b >>> 26 := fun b => by rw [dx14]
  obtain ⟨x15, dx15⟩ : ∃ y : Bool → BitVec 32, y = fun b => x13 b + 5#32 := ⟨_, rfl⟩
  have e15 : ∀ b, x15 b = x13 b + 5#32 := fun b => by rw [dx15]
  obtain ⟨x16, dx16⟩ : ∃ y : Bool → BitVec 32, y = fun b => x14 b + x15 b >>> 26 := ⟨_, rfl⟩
  have e16 : ∀ b, x16 b = x14 b + x15 b >>> 26 := fun b => by rw [dx16]
  obtain ⟨x17, dx17⟩ : ∃ y : Bool → BitVec 32, y = fun b => x6 b + x16 b >>> 26 := ⟨_, rfl⟩
  have e17 : ∀ b, x17 b = x6 b + x16 b >>> 26 := fun b => by rw [dx17]
  obtain ⟨x18, dx18⟩ : ∃ y : Bool → BitVec 32, y = fun b => x8 b + x17 b >>> 26 := ⟨_, rfl⟩
  have e18 : ∀ b, x18 b = x8 b + x17 b >>> 26 := fun b => by rw [dx18]
  obtain ⟨x19, dx19⟩ : ∃ y : Bool → BitVec 32, y = fun b => x10 b + x18 b >>> 26 := ⟨_, rfl⟩
  have e19 : ∀ b, x19 b = x10 b + x18 b >>> 26 := fun b => by rw [dx19]
  obtain ⟨x20, dx20⟩ : ∃ y : Bool → BitVec 32, y = fun b => x19 b >>> 31 := ⟨_, rfl⟩
  have e20 : ∀ b, x20 b = x19 b >>> 31 := fun b => by rw [dx20]
  obtain ⟨x21, dx21⟩ : ∃ y : Bool → BitVec 32, y = fun b => (x19 b).sshiftRight 31 := ⟨_, rfl⟩
  have e21 : ∀ b, x21 b = (x19 b).sshiftRight 31 := fun b => by rw [dx21]
  obtain ⟨x22, dx22⟩ : ∃ y : Bool → BitVec 32, y = fun b => x20 b - 1#32 := ⟨_, rfl⟩
  have e22 : ∀ b, x22 b = x20 b - 1#32 := fun b => by rw [dx22]
  obtain ⟨x23, dx23⟩ : ∃ y : Bool → BitVec 32, y = fun b => x21 b &&& x14 b := ⟨_, rfl⟩
  have e23 : ∀ b, x23 b = x21 b &&& x14 b := fun b => by rw [dx23]
  obtain ⟨x24, dx24⟩ : ∃ y : Bool → BitVec 32, y = fun b => x21 b &&& x6 b := ⟨_, rfl⟩
  have e24 : ∀ b, x24 b = x21 b &&& x6 b := fun b => by rw [dx24]
  obtain ⟨x25, dx25⟩ : ∃ y : Bool → BitVec 32, y = fun b => x22 b &&& m26 := ⟨_, rfl⟩
  have e25 : ∀ b, x25 b = x22 b &&& m26 := fun b => by rw [dx25]
  obtain ⟨x26, dx26⟩ : ∃ y : Bool → BitVec 32, y = fun b => x21 b &&& x13 b := ⟨_, rfl⟩
  have e26 : ∀ b, x26 b = x21 b &&& x13 b := fun b => by rw [dx26]
  obtain ⟨x27, dx27⟩ : ∃ y : Bool → BitVec 32, y = fun b => x21 b &&& x8 b := ⟨_, rfl⟩
  have e27 : ∀ b, x27 b = x21 b &&& x8 b := fun b => by rw [dx27]
  obtain ⟨x28, dx28⟩ : ∃ y : Bool → BitVec 32, y = fun b => x25 b &&& x16 b := ⟨_, rfl⟩
  have e28 : ∀ b, x28 b = x25 b &&& x16 b := fun b => by rw [dx28]
  obtain ⟨x29, dx29⟩ : ∃ y : Bool → BitVec 32, y = fun b => x25 b &&& x17 b := ⟨_, rfl⟩
  have e29 : ∀ b, x29 b = x25 b &&& x17 b := fun b => by rw [dx29]
  obtain ⟨x30, dx30⟩ : ∃ y : Bool → BitVec 32, y = fun b => x25 b &&& x15 b := ⟨_, rfl⟩
  have e30 : ∀ b, x30 b = x25 b &&& x15 b := fun b => by rw [dx30]
  obtain ⟨x31, dx31⟩ : ∃ y : Bool → BitVec 32, y = fun b => x25 b &&& x18 b := ⟨_, rfl⟩
  have e31 : ∀ b, x31 b = x25 b &&& x18 b := fun b => by rw [dx31]
  obtain ⟨x32, dx32⟩ : ∃ y : Bool → BitVec 32, y = fun b => x24 b ||| x29 b := ⟨_, rfl⟩
  have e32 : ∀ b, x32 b = x24 b ||| x29 b := fun b => by rw [dx32]
  obtain ⟨x33, dx33⟩ : ∃ y : Bool → BitVec 32, y = fun b => x23 b ||| x28 b := ⟨_, rfl⟩
  have e33 : ∀ b, x33 b = x23 b ||| x28 b := fun b => by rw [dx33]
  obtain ⟨x34, dx34⟩ : ∃ y : Bool → BitVec 32, y = fun b => x7 b &&& x21 b := ⟨_, rfl⟩
  have e34 : ∀ b, x34 b = x7 b &&& x21 b := fun b => by rw [dx34]
  obtain ⟨x35, dx35⟩ : ∃ y : Bool → BitVec 32, y = fun b => x26 b ||| x30 b := ⟨_, rfl⟩
  have e35 : ∀ b, x35 b = x26 b ||| x30 b := fun b => by rw [dx35]
  obtain ⟨x36, dx36⟩ : ∃ y : Bool → BitVec 32, y = fun b => x32 b >>> 12 := ⟨_, rfl⟩
  have e36 : ∀ b, x36 b = x32 b >>> 12 := fun b => by rw [dx36]
  obtain ⟨x37, dx37⟩ : ∃ y : Bool → BitVec 32, y = fun b => x27 b ||| x31 b := ⟨_, rfl⟩
  have e37 : ∀ b, x37 b = x27 b ||| x31 b := fun b => by rw [dx37]
  obtain ⟨x38, dx38⟩ : ∃ y : Bool → BitVec 32, y = fun b => x33 b >>> 6 := ⟨_, rfl⟩
  have e38 : ∀ b, x38 b = x33 b >>> 6 := fun b => by rw [dx38]
  obtain ⟨x39, dx39⟩ : ∃ y : Bool → BitVec 32, y = fun b => x22 b &&& x19 b := ⟨_, rfl⟩
  have e39 : ∀ b, x39 b = x22 b &&& x19 b := fun b => by rw [dx39]
  obtain ⟨x40, dx40⟩ : ∃ y : Bool → BitVec 32, y = fun b => x35 b ||| x33 b <<< 26 := ⟨_, rfl⟩
  have e40 : ∀ b, x40 b = x35 b ||| x33 b <<< 26 := fun b => by rw [dx40]
  obtain ⟨x41, dx41⟩ : ∃ y : Bool → BitVec 32, y = fun b => x36 b ||| x37 b <<< 14 := ⟨_, rfl⟩
  have e41 : ∀ b, x41 b = x36 b ||| x37 b <<< 14 := fun b => by rw [dx41]
  obtain ⟨x42, dx42⟩ : ∃ y : Bool → BitVec 32, y = fun b => x38 b ||| x32 b <<< 20 := ⟨_, rfl⟩
  have e42 : ∀ b, x42 b = x38 b ||| x32 b <<< 20 := fun b => by rw [dx42]
  obtain ⟨x43, dx43⟩ : ∃ y : Bool → BitVec 32, y = fun b => x34 b &&& m26 := ⟨_, rfl⟩
  have e43 : ∀ b, x43 b = x34 b &&& m26 := fun b => by rw [dx43]
  obtain ⟨x44, dx44⟩ : ∃ y : Bool → BitVec 32, y = fun b => x40 b + k0 b := ⟨_, rfl⟩
  have e44 : ∀ b, x44 b = x40 b + k0 b := fun b => by rw [dx44]
  obtain ⟨x45, dx45⟩ : ∃ y : Bool → BitVec 64, y = fun b => zx (x41 b) + zx (k2 b) := ⟨_, rfl⟩
  have e45 : ∀ b, x45 b = zx (x41 b) + zx (k2 b) := fun b => by rw [dx45]
  obtain ⟨x46, dx46⟩ : ∃ y : Bool → BitVec 32, y = fun b => x37 b >>> 18 := ⟨_, rfl⟩
  have e46 : ∀ b, x46 b = x37 b >>> 18 := fun b => by rw [dx46]
  obtain ⟨C, eC⟩ : ∃ y : Bool → Bool, y = fun b => decide (2 ^ 32 ≤ (x40 b).toNat + (k0 b).toNat) := ⟨_, rfl⟩
  obtain ⟨x47, dx47⟩ : ∃ y : Bool → BitVec 64, y = fun b => zx (x42 b) + zx (k1 b) + (if C b then 1#64 else 0#64) := ⟨_, rfl⟩
  have e47 : ∀ b, x47 b = zx (x42 b) + zx (k1 b) + (if C b then 1#64 else 0#64) := fun b => by rw [dx47]
  obtain ⟨x48, dx48⟩ : ∃ y : Bool → BitVec 32, y = fun b => x39 b ||| x43 b := ⟨_, rfl⟩
  have e48 : ∀ b, x48 b = x39 b ||| x43 b := fun b => by rw [dx48]
  obtain ⟨x49, dx49⟩ : ∃ y : Bool → BitVec 64, y = fun b => x45 b + x47 b >>> 32 := ⟨_, rfl⟩
  have e49 : ∀ b, x49 b = x45 b + x47 b >>> 32 := fun b => by rw [dx49]
  obtain ⟨x50, dx50⟩ : ∃ y : Bool → BitVec 32, y = fun b => x46 b ||| x48 b <<< 8 := ⟨_, rfl⟩
  have e50 : ∀ b, x50 b = x46 b ||| x48 b <<< 8 := fun b => by rw [dx50]
  obtain ⟨x51, dx51⟩ : ∃ y : Bool → BitVec 64, y = fun b => x49 b >>> 32 := ⟨_, rfl⟩
  have e51 : ∀ b, x51 b = x49 b >>> 32 := fun b => by rw [dx51]
  obtain ⟨x52, dx52⟩ : ∃ y : Bool → BitVec 32, y = fun b => x50 b + k3 b := ⟨_, rfl⟩
  have e52 : ∀ b, x52 b = x50 b + k3 b := fun b => by rw [dx52]
  obtain ⟨x53, dx53⟩ : ∃ y : Bool → BitVec 32, y = fun b => x52 b + lo32 (x51 b) := ⟨_, rfl⟩
  have e53 : ∀ b, x53 b = x52 b + lo32 (x51 b) := fun b => by rw [dx53]
  have pV_19 : ∀ b, (V b).r 19#5 = X := fun b => (hV b).x19
  have pV_20 : ∀ b, (V b).r 20#5 = B := fun b => (hV b).x20
  have kV : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (V b).r j = (V b).r j := fun _ _ _ => rfl
  have mV : ∀ b, (V b).m = (V b).m := fun _ => rfl
  have sV : ∀ b, (V b).sp = T := fun b => (hV b).sp
  have vV : ∀ b, (V b).v = (V b).v := fun _ => rfl
  have cdV : ∀ b, Code (V b).m := fun b => (hV b).code
  refine kldpW_q809l hR 0x10065bc#64 0x10065c0#64 0x55bc 8#5 9#5 20#5 36#64 (at_ B 36)
    h0 h1 (by decide +kernel) (fun b => by rw [mV]; exact cdW b _ (wV b))
    (hra _ (by decide)) rfl rfl rfl (fun b => by rw [pV_20]; rfl)
    (fun b => by rw [mV]; exact rdB b _ (wV b) 36 (by omega))
    (fun b => by rw [mV, ead4]; exact rdB b _ (wV b) 40 (by omega))
    (fun b => by rw [mV]; rw [eh0]; exact (hV b).m36)
    (fun b => by rw [mV, ead4]; rw [eh1]; exact (hV b).m40) ?_
  obtain ⟨S1, hS1⟩ : ∃ W : Bool → Vw, W = fun b => setR (setR (V b) 8#5 (zx (h0 b))) 9#5 (zx (h1 b)) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setR (setR (V b) 8#5 (zx (h0 b))) 9#5 (zx (h1 b))) 0x10065c0#64)
      = (fun b => mk (E b) (S1 b) 0x10065c0#64) from by funext b; rw [hS1]]
  have pS1_8 : ∀ b, (S1 b).r 8#5 = zx (h0 b) := fun b => by rw [hS1]; rfl
  have pS1_9 : ∀ b, (S1 b).r 9#5 = zx (h1 b) := fun b => by rw [hS1]; rfl
  have pS1_19 : ∀ b, (S1 b).r 19#5 = X := fun b => by
    rw [hS1]; simp (config := { decide := true }) only [setR_r, set, if_false, pV_19]
  have pS1_20 : ∀ b, (S1 b).r 20#5 = B := fun b => by
    rw [hS1]; simp (config := { decide := true }) only [setR_r, set, if_false, pV_20]
  have kS1 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S1 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    rw [hS1]; simp only [setR_r, set, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kV b j hj
  have mS1 : ∀ b, (S1 b).m = (V b).m := fun b => by rw [hS1]; exact mV b
  have sS1 : ∀ b, (S1 b).sp = T := fun b => by rw [hS1]; exact sV b
  have vS1 : ∀ b, (S1 b).v = (V b).v := fun b => by rw [hS1]; exact vV b
  refine kldpW_q809l hR 0x10065c0#64 0x10065c4#64 0x55c0 10#5 11#5 20#5 44#64 (at_ B 44)
    h2 h3 (by decide +kernel) (fun b => by rw [mS1]; exact cdW b _ (wV b))
    (hra _ (by decide)) rfl rfl rfl (fun b => by rw [pS1_20]; rfl)
    (fun b => by rw [mS1]; exact rdB b _ (wV b) 44 (by omega))
    (fun b => by rw [mS1, ead4]; exact rdB b _ (wV b) 48 (by omega))
    (fun b => by rw [mS1]; rw [eh2]; exact (hV b).m44)
    (fun b => by rw [mS1, ead4]; rw [eh3]; exact (hV b).m48) ?_
  obtain ⟨S2, hS2⟩ : ∃ W : Bool → Vw, W = fun b => setR (setR (S1 b) 10#5 (zx (h2 b))) 11#5 (zx (h3 b)) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setR (setR (S1 b) 10#5 (zx (h2 b))) 11#5 (zx (h3 b))) 0x10065c4#64)
      = (fun b => mk (E b) (S2 b) 0x10065c4#64) from by funext b; rw [hS2]]
  have pS2_8 : ∀ b, (S2 b).r 8#5 = zx (h0 b) := fun b => by
    rw [hS2]; simp (config := { decide := true }) only [setR_r, set, if_false, pS1_8]
  have pS2_9 : ∀ b, (S2 b).r 9#5 = zx (h1 b) := fun b => by
    rw [hS2]; simp (config := { decide := true }) only [setR_r, set, if_false, pS1_9]
  have pS2_10 : ∀ b, (S2 b).r 10#5 = zx (h2 b) := fun b => by rw [hS2]; rfl
  have pS2_11 : ∀ b, (S2 b).r 11#5 = zx (h3 b) := fun b => by rw [hS2]; rfl
  have pS2_19 : ∀ b, (S2 b).r 19#5 = X := fun b => by
    rw [hS2]; simp (config := { decide := true }) only [setR_r, set, if_false, pS1_19]
  have pS2_20 : ∀ b, (S2 b).r 20#5 = B := fun b => by
    rw [hS2]; simp (config := { decide := true }) only [setR_r, set, if_false, pS1_20]
  have kS2 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S2 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    rw [hS2]; simp only [setR_r, set, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS1 b j hj
  have mS2 : ∀ b, (S2 b).m = (V b).m := fun b => by rw [hS2]; exact mS1 b
  have sS2 : ∀ b, (S2 b).sp = T := fun b => by rw [hS2]; exact sS1 b
  have vS2 : ∀ b, (S2 b).v = (V b).v := fun b => by rw [hS2]; exact vS1 b
  refine kldrW_q809l hR 0x10065c4#64 0x10065c8#64 0x55c4 12#5 20#5 52#64 (at_ B 52) h4
    (by decide +kernel) (fun b => by rw [mS2]; exact cdW b _ (wV b))
    (hra _ (by decide)) rfl rfl (fun b => by rw [pS2_20]; rfl)
    (fun b => by rw [mS2]; exact rdB b _ (wV b) 52 (by omega))
    (fun b => by rw [mS2]; rw [eh4]; exact (hV b).m52) ?_
  obtain ⟨S3, hS3⟩ : ∃ W : Bool → Vw, W = fun b => setR (S2 b) 12#5 (zx (h4 b)) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setR (S2 b) 12#5 (zx (h4 b))) 0x10065c8#64)
      = (fun b => mk (E b) (S3 b) 0x10065c8#64) from by funext b; rw [hS3]]
  have pS3_8 : ∀ b, (S3 b).r 8#5 = zx (h0 b) := fun b => by
    rw [hS3]; simp (config := { decide := true }) only [setR_r, set, if_false, pS2_8]
  have pS3_9 : ∀ b, (S3 b).r 9#5 = zx (h1 b) := fun b => by
    rw [hS3]; simp (config := { decide := true }) only [setR_r, set, if_false, pS2_9]
  have pS3_10 : ∀ b, (S3 b).r 10#5 = zx (h2 b) := fun b => by
    rw [hS3]; simp (config := { decide := true }) only [setR_r, set, if_false, pS2_10]
  have pS3_11 : ∀ b, (S3 b).r 11#5 = zx (h3 b) := fun b => by
    rw [hS3]; simp (config := { decide := true }) only [setR_r, set, if_false, pS2_11]
  have pS3_12 : ∀ b, (S3 b).r 12#5 = zx (h4 b) := fun b => by rw [hS3]; rfl
  have pS3_19 : ∀ b, (S3 b).r 19#5 = X := fun b => by
    rw [hS3]; simp (config := { decide := true }) only [setR_r, set, if_false, pS2_19]
  have pS3_20 : ∀ b, (S3 b).r 20#5 = B := fun b => by
    rw [hS3]; simp (config := { decide := true }) only [setR_r, set, if_false, pS2_20]
  have kS3 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S3 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    rw [hS3]; simp only [setR_r, set, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS2 b j hj
  have mS3 : ∀ b, (S3 b).m = (V b).m := fun b => by rw [hS3]; exact mS2 b
  have sS3 : ∀ b, (S3 b).sp = T := fun b => by rw [hS3]; exact sS2 b
  have vS3 : ∀ b, (S3 b).v = (V b).v := fun b => by rw [hS3]; exact vS2 b
  refine kblk_q809l hR [.addSubShift .W32 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 8#5) .LSR 26,
        .logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 9#5) .LSR 26,
        .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 11#5) (.gpr 10#5) .LSR 26,
        .logicalImm .W32 .AND (.gpr 10#5) (.gpr 10#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 11#5) .LSR 26,
        .logicalImm .W32 .AND (.gpr 11#5) (.gpr 11#5) 0x03ffffff03ffffff#64] (by decide)
    0x55c8 _ 0x10065c8#64 0x10065e8#64 (by decide +kernel) (fun b => by rw [mS3]; exact cdW b _ (wV b))
    (fun n hn b => hraL 0x55c8 n _ (by decide) hn (by decide) b) (by decide) (by decide)
    (by decide) (by decide) ?_
  obtain ⟨S4, hS4⟩ : ∃ W : Bool → Vw, W = fun b => blk [.addSubShift .W32 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 8#5) .LSR 26,
        .logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 9#5) .LSR 26,
        .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 11#5) (.gpr 10#5) .LSR 26,
        .logicalImm .W32 .AND (.gpr 10#5) (.gpr 10#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 11#5) .LSR 26,
        .logicalImm .W32 .AND (.gpr 11#5) (.gpr 11#5) 0x03ffffff03ffffff#64] (S3 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk [.addSubShift .W32 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 8#5) .LSR 26,
        .logicalImm .W32 .AND (.gpr 8#5) (.gpr 8#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 9#5) .LSR 26,
        .logicalImm .W32 .AND (.gpr 9#5) (.gpr 9#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADD (.gpr 11#5) (.gpr 11#5) (.gpr 10#5) .LSR 26,
        .logicalImm .W32 .AND (.gpr 10#5) (.gpr 10#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 11#5) .LSR 26,
        .logicalImm .W32 .AND (.gpr 11#5) (.gpr 11#5) 0x03ffffff03ffffff#64] (S3 b)) 0x10065e8#64)
      = (fun b => mk (E b) (S4 b) 0x10065e8#64) from by funext b; rw [hS4]]
  have pS4_8 : ∀ b, (S4 b).r 8#5 = zx (x2 b) := by
    intro b
    simp (config := { decide := true }) only [hS4, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS3_8, pS3_9, pS3_10, pS3_11, pS3_12, pS3_19, pS3_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e1, e2, e3, e4, e5, e6, e7, e8]
  have pS4_9 : ∀ b, (S4 b).r 9#5 = zx (x4 b) := by
    intro b
    simp (config := { decide := true }) only [hS4, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS3_8, pS3_9, pS3_10, pS3_11, pS3_12, pS3_19, pS3_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e1, e2, e3, e4, e5, e6, e7, e8]
  have pS4_10 : ∀ b, (S4 b).r 10#5 = zx (x6 b) := by
    intro b
    simp (config := { decide := true }) only [hS4, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS3_8, pS3_9, pS3_10, pS3_11, pS3_12, pS3_19, pS3_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e1, e2, e3, e4, e5, e6, e7, e8]
  have pS4_11 : ∀ b, (S4 b).r 11#5 = zx (x8 b) := by
    intro b
    simp (config := { decide := true }) only [hS4, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS3_8, pS3_9, pS3_10, pS3_11, pS3_12, pS3_19, pS3_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e1, e2, e3, e4, e5, e6, e7, e8]
  have pS4_12 : ∀ b, (S4 b).r 12#5 = zx (x7 b) := by
    intro b
    simp (config := { decide := true }) only [hS4, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS3_8, pS3_9, pS3_10, pS3_11, pS3_12, pS3_19, pS3_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e1, e2, e3, e4, e5, e6, e7, e8]
  have pS4_19 : ∀ b, (S4 b).r 19#5 = X := fun b => by
    simp (config := { decide := true }) only [hS4, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS3_19]
  have pS4_20 : ∀ b, (S4 b).r 20#5 = B := fun b => by
    simp (config := { decide := true }) only [hS4, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS3_20]
  have mS4 : ∀ b, (S4 b).m = (V b).m := fun b => by
    simp (config := { decide := true }) only [hS4, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact mS3 b
  have sS4 : ∀ b, (S4 b).sp = T := fun b => by
    simp (config := { decide := true }) only [hS4, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact sS3 b
  have vS4 : ∀ b, (S4 b).v = (V b).v := fun b => by
    simp (config := { decide := true }) only [hS4, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact vS3 b
  have kS4 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S4 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    simp (config := { decide := true }) only [hS4, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      setPs_r, Nat.reduceMod, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS3 b j hj
  refine kblk_q809l hR [.bitfield .W32 .UBFM (.gpr 13#5) (.gpr 12#5) 26 31,
        .logicalImm .W32 .ORR (.gpr 17#5) (.gpr 12#5) 0xfc000000fc000000#64,
        .addSubShift .W32 .ADD (.gpr 13#5) (.gpr 13#5) (.gpr 13#5) .LSL 2,
        .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 13#5) (.gpr 8#5) .LSL 0,
        .logicalImm .W32 .AND (.gpr 13#5) (.gpr 8#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSR 26,
        .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 13#5) 0x005#12 false,
        .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 8#5) (.gpr 9#5) .LSR 26,
        .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 10#5) (.gpr 14#5) .LSR 26,
        .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 11#5) (.gpr 15#5) .LSR 26,
        .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 16#5) .LSR 26,
        .bitfield .W32 .UBFM (.gpr 0#5) (.gpr 17#5) 31 31,
        .bitfield .W32 .SBFM (.gpr 18#5) (.gpr 17#5) 31 31,
        .addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false] (by decide)
    0x55e8 _ 0x10065e8#64 0x1006620#64 (by decide +kernel) (fun b => by rw [mS4]; exact cdW b _ (wV b))
    (fun n hn b => hraL 0x55e8 n _ (by decide) hn (by decide) b) (by decide) (by decide)
    (by decide) (by decide) ?_
  obtain ⟨S5, hS5⟩ : ∃ W : Bool → Vw, W = fun b => blk [.bitfield .W32 .UBFM (.gpr 13#5) (.gpr 12#5) 26 31,
        .logicalImm .W32 .ORR (.gpr 17#5) (.gpr 12#5) 0xfc000000fc000000#64,
        .addSubShift .W32 .ADD (.gpr 13#5) (.gpr 13#5) (.gpr 13#5) .LSL 2,
        .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 13#5) (.gpr 8#5) .LSL 0,
        .logicalImm .W32 .AND (.gpr 13#5) (.gpr 8#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSR 26,
        .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 13#5) 0x005#12 false,
        .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 8#5) (.gpr 9#5) .LSR 26,
        .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 10#5) (.gpr 14#5) .LSR 26,
        .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 11#5) (.gpr 15#5) .LSR 26,
        .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 16#5) .LSR 26,
        .bitfield .W32 .UBFM (.gpr 0#5) (.gpr 17#5) 31 31,
        .bitfield .W32 .SBFM (.gpr 18#5) (.gpr 17#5) 31 31,
        .addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false] (S4 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk [.bitfield .W32 .UBFM (.gpr 13#5) (.gpr 12#5) 26 31,
        .logicalImm .W32 .ORR (.gpr 17#5) (.gpr 12#5) 0xfc000000fc000000#64,
        .addSubShift .W32 .ADD (.gpr 13#5) (.gpr 13#5) (.gpr 13#5) .LSL 2,
        .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 13#5) (.gpr 8#5) .LSL 0,
        .logicalImm .W32 .AND (.gpr 13#5) (.gpr 8#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSR 26,
        .addSubImm .W32 .ADD (.gpr 9#5) (.gpr 13#5) 0x005#12 false,
        .addSubShift .W32 .ADD (.gpr 14#5) (.gpr 8#5) (.gpr 9#5) .LSR 26,
        .addSubShift .W32 .ADD (.gpr 15#5) (.gpr 10#5) (.gpr 14#5) .LSR 26,
        .addSubShift .W32 .ADD (.gpr 16#5) (.gpr 11#5) (.gpr 15#5) .LSR 26,
        .addSubShift .W32 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 16#5) .LSR 26,
        .bitfield .W32 .UBFM (.gpr 0#5) (.gpr 17#5) 31 31,
        .bitfield .W32 .SBFM (.gpr 18#5) (.gpr 17#5) 31 31,
        .addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false] (S4 b)) 0x1006620#64)
      = (fun b => mk (E b) (S5 b) 0x1006620#64) from by funext b; rw [hS5]]
  have pS5_0 : ∀ b, (S5 b).r 0#5 = zx (x22 b) := by
    intro b
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS4_8, pS4_9, pS4_10, pS4_11, pS4_12, pS4_19, pS4_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]
  have pS5_8 : ∀ b, (S5 b).r 8#5 = zx (x14 b) := by
    intro b
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS4_8, pS4_9, pS4_10, pS4_11, pS4_12, pS4_19, pS4_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]
  have pS5_9 : ∀ b, (S5 b).r 9#5 = zx (x15 b) := by
    intro b
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS4_8, pS4_9, pS4_10, pS4_11, pS4_12, pS4_19, pS4_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]
  have pS5_13 : ∀ b, (S5 b).r 13#5 = zx (x13 b) := by
    intro b
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS4_8, pS4_9, pS4_10, pS4_11, pS4_12, pS4_19, pS4_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]
  have pS5_14 : ∀ b, (S5 b).r 14#5 = zx (x16 b) := by
    intro b
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS4_8, pS4_9, pS4_10, pS4_11, pS4_12, pS4_19, pS4_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]
  have pS5_15 : ∀ b, (S5 b).r 15#5 = zx (x17 b) := by
    intro b
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS4_8, pS4_9, pS4_10, pS4_11, pS4_12, pS4_19, pS4_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]
  have pS5_16 : ∀ b, (S5 b).r 16#5 = zx (x18 b) := by
    intro b
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS4_8, pS4_9, pS4_10, pS4_11, pS4_12, pS4_19, pS4_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]
  have pS5_17 : ∀ b, (S5 b).r 17#5 = zx (x19 b) := by
    intro b
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS4_8, pS4_9, pS4_10, pS4_11, pS4_12, pS4_19, pS4_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]
  have pS5_18 : ∀ b, (S5 b).r 18#5 = zx (x21 b) := by
    intro b
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS4_8, pS4_9, pS4_10, pS4_11, pS4_12, pS4_19, pS4_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22]
  have pS5_10 : ∀ b, (S5 b).r 10#5 = zx (x6 b) := fun b => by
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS4_10]
  have pS5_11 : ∀ b, (S5 b).r 11#5 = zx (x8 b) := fun b => by
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS4_11]
  have pS5_12 : ∀ b, (S5 b).r 12#5 = zx (x7 b) := fun b => by
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS4_12]
  have pS5_19 : ∀ b, (S5 b).r 19#5 = X := fun b => by
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS4_19]
  have pS5_20 : ∀ b, (S5 b).r 20#5 = B := fun b => by
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS4_20]
  have mS5 : ∀ b, (S5 b).m = (V b).m := fun b => by
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact mS4 b
  have sS5 : ∀ b, (S5 b).sp = T := fun b => by
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact sS4 b
  have vS5 : ∀ b, (S5 b).v = (V b).v := fun b => by
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact vS4 b
  have kS5 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S5 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    simp (config := { decide := true }) only [hS5, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      setPs_r, Nat.reduceMod, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS4 b j hj
  refine kblk_q809l hR [.logicalShift .W32 .AND (.gpr 8#5) (.gpr 18#5) (.gpr 8#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 10#5) (.gpr 18#5) (.gpr 10#5) .LSL 0,
        .logicalImm .W32 .AND (.gpr 1#5) (.gpr 0#5) 0x03ffffff03ffffff#64,
        .logicalShift .W32 .AND (.gpr 13#5) (.gpr 18#5) (.gpr 13#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 11#5) (.gpr 18#5) (.gpr 11#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 14#5) (.gpr 1#5) (.gpr 14#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 15#5) (.gpr 1#5) (.gpr 15#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 9#5) (.gpr 1#5) (.gpr 9#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 16#5) (.gpr 1#5) (.gpr 16#5) .LSL 0,
        .logicalShift .W32 .ORR (.gpr 10#5) (.gpr 10#5) (.gpr 15#5) .LSL 0,
        .logicalShift .W32 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 14#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 12#5) (.gpr 12#5) (.gpr 18#5) .LSL 0,
        .logicalShift .W32 .ORR (.gpr 9#5) (.gpr 13#5) (.gpr 9#5) .LSL 0,
        .bitfield .W32 .UBFM (.gpr 13#5) (.gpr 10#5) 12 31] (by decide)
    0x5620 _ 0x1006620#64 0x1006658#64 (by decide +kernel) (fun b => by rw [mS5]; exact cdW b _ (wV b))
    (fun n hn b => hraL 0x5620 n _ (by decide) hn (by decide) b) (by decide) (by decide)
    (by decide) (by decide) ?_
  obtain ⟨S6, hS6⟩ : ∃ W : Bool → Vw, W = fun b => blk [.logicalShift .W32 .AND (.gpr 8#5) (.gpr 18#5) (.gpr 8#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 10#5) (.gpr 18#5) (.gpr 10#5) .LSL 0,
        .logicalImm .W32 .AND (.gpr 1#5) (.gpr 0#5) 0x03ffffff03ffffff#64,
        .logicalShift .W32 .AND (.gpr 13#5) (.gpr 18#5) (.gpr 13#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 11#5) (.gpr 18#5) (.gpr 11#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 14#5) (.gpr 1#5) (.gpr 14#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 15#5) (.gpr 1#5) (.gpr 15#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 9#5) (.gpr 1#5) (.gpr 9#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 16#5) (.gpr 1#5) (.gpr 16#5) .LSL 0,
        .logicalShift .W32 .ORR (.gpr 10#5) (.gpr 10#5) (.gpr 15#5) .LSL 0,
        .logicalShift .W32 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 14#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 12#5) (.gpr 12#5) (.gpr 18#5) .LSL 0,
        .logicalShift .W32 .ORR (.gpr 9#5) (.gpr 13#5) (.gpr 9#5) .LSL 0,
        .bitfield .W32 .UBFM (.gpr 13#5) (.gpr 10#5) 12 31] (S5 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk [.logicalShift .W32 .AND (.gpr 8#5) (.gpr 18#5) (.gpr 8#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 10#5) (.gpr 18#5) (.gpr 10#5) .LSL 0,
        .logicalImm .W32 .AND (.gpr 1#5) (.gpr 0#5) 0x03ffffff03ffffff#64,
        .logicalShift .W32 .AND (.gpr 13#5) (.gpr 18#5) (.gpr 13#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 11#5) (.gpr 18#5) (.gpr 11#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 14#5) (.gpr 1#5) (.gpr 14#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 15#5) (.gpr 1#5) (.gpr 15#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 9#5) (.gpr 1#5) (.gpr 9#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 16#5) (.gpr 1#5) (.gpr 16#5) .LSL 0,
        .logicalShift .W32 .ORR (.gpr 10#5) (.gpr 10#5) (.gpr 15#5) .LSL 0,
        .logicalShift .W32 .ORR (.gpr 8#5) (.gpr 8#5) (.gpr 14#5) .LSL 0,
        .logicalShift .W32 .AND (.gpr 12#5) (.gpr 12#5) (.gpr 18#5) .LSL 0,
        .logicalShift .W32 .ORR (.gpr 9#5) (.gpr 13#5) (.gpr 9#5) .LSL 0,
        .bitfield .W32 .UBFM (.gpr 13#5) (.gpr 10#5) 12 31] (S5 b)) 0x1006658#64)
      = (fun b => mk (E b) (S6 b) 0x1006658#64) from by funext b; rw [hS6]]
  have pS6_1 : ∀ b, (S6 b).r 1#5 = zx (x25 b) := by
    intro b
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS5_0, pS5_8, pS5_9, pS5_10, pS5_11, pS5_12, pS5_13, pS5_14, pS5_15, pS5_16, pS5_17, pS5_18, pS5_19, pS5_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36]
  have pS6_8 : ∀ b, (S6 b).r 8#5 = zx (x33 b) := by
    intro b
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS5_0, pS5_8, pS5_9, pS5_10, pS5_11, pS5_12, pS5_13, pS5_14, pS5_15, pS5_16, pS5_17, pS5_18, pS5_19, pS5_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36]
  have pS6_9 : ∀ b, (S6 b).r 9#5 = zx (x35 b) := by
    intro b
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS5_0, pS5_8, pS5_9, pS5_10, pS5_11, pS5_12, pS5_13, pS5_14, pS5_15, pS5_16, pS5_17, pS5_18, pS5_19, pS5_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36]
  have pS6_10 : ∀ b, (S6 b).r 10#5 = zx (x32 b) := by
    intro b
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS5_0, pS5_8, pS5_9, pS5_10, pS5_11, pS5_12, pS5_13, pS5_14, pS5_15, pS5_16, pS5_17, pS5_18, pS5_19, pS5_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36]
  have pS6_11 : ∀ b, (S6 b).r 11#5 = zx (x27 b) := by
    intro b
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS5_0, pS5_8, pS5_9, pS5_10, pS5_11, pS5_12, pS5_13, pS5_14, pS5_15, pS5_16, pS5_17, pS5_18, pS5_19, pS5_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36]
  have pS6_12 : ∀ b, (S6 b).r 12#5 = zx (x34 b) := by
    intro b
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS5_0, pS5_8, pS5_9, pS5_10, pS5_11, pS5_12, pS5_13, pS5_14, pS5_15, pS5_16, pS5_17, pS5_18, pS5_19, pS5_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36]
  have pS6_13 : ∀ b, (S6 b).r 13#5 = zx (x36 b) := by
    intro b
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS5_0, pS5_8, pS5_9, pS5_10, pS5_11, pS5_12, pS5_13, pS5_14, pS5_15, pS5_16, pS5_17, pS5_18, pS5_19, pS5_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36]
  have pS6_14 : ∀ b, (S6 b).r 14#5 = zx (x28 b) := by
    intro b
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS5_0, pS5_8, pS5_9, pS5_10, pS5_11, pS5_12, pS5_13, pS5_14, pS5_15, pS5_16, pS5_17, pS5_18, pS5_19, pS5_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36]
  have pS6_15 : ∀ b, (S6 b).r 15#5 = zx (x29 b) := by
    intro b
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS5_0, pS5_8, pS5_9, pS5_10, pS5_11, pS5_12, pS5_13, pS5_14, pS5_15, pS5_16, pS5_17, pS5_18, pS5_19, pS5_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36]
  have pS6_16 : ∀ b, (S6 b).r 16#5 = zx (x31 b) := by
    intro b
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS5_0, pS5_8, pS5_9, pS5_10, pS5_11, pS5_12, pS5_13, pS5_14, pS5_15, pS5_16, pS5_17, pS5_18, pS5_19, pS5_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34, e35, e36]
  have pS6_0 : ∀ b, (S6 b).r 0#5 = zx (x22 b) := fun b => by
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS5_0]
  have pS6_17 : ∀ b, (S6 b).r 17#5 = zx (x19 b) := fun b => by
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS5_17]
  have pS6_18 : ∀ b, (S6 b).r 18#5 = zx (x21 b) := fun b => by
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS5_18]
  have pS6_19 : ∀ b, (S6 b).r 19#5 = X := fun b => by
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS5_19]
  have pS6_20 : ∀ b, (S6 b).r 20#5 = B := fun b => by
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS5_20]
  have mS6 : ∀ b, (S6 b).m = (V b).m := fun b => by
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact mS5 b
  have sS6 : ∀ b, (S6 b).sp = T := fun b => by
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact sS5 b
  have vS6 : ∀ b, (S6 b).v = (V b).v := fun b => by
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact vS5 b
  have kS6 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S6 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    simp (config := { decide := true }) only [hS6, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      setPs_r, Nat.reduceMod, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS5 b j hj
  refine kldpW_q809l hR 0x1006658#64 0x100665c#64 0x5658 18#5 1#5 20#5 80#64 (at_ B 80)
    k0 k1 (by decide +kernel) (fun b => by rw [mS6]; exact cdW b _ (wV b))
    (hra _ (by decide)) rfl rfl rfl (fun b => by rw [pS6_20]; rfl)
    (fun b => by rw [mS6]; exact rdB b _ (wV b) 80 (by omega))
    (fun b => by rw [mS6, ead4]; exact rdB b _ (wV b) 84 (by omega))
    (fun b => by rw [mS6]; rw [ek0]; exact (hV b).m80)
    (fun b => by rw [mS6, ead4]; rw [ek1]; exact (hV b).m84) ?_
  obtain ⟨S7, hS7⟩ : ∃ W : Bool → Vw, W = fun b => setR (setR (S6 b) 18#5 (zx (k0 b))) 1#5 (zx (k1 b)) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setR (setR (S6 b) 18#5 (zx (k0 b))) 1#5 (zx (k1 b))) 0x100665c#64)
      = (fun b => mk (E b) (S7 b) 0x100665c#64) from by funext b; rw [hS7]]
  have pS7_0 : ∀ b, (S7 b).r 0#5 = zx (x22 b) := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_0]
  have pS7_1 : ∀ b, (S7 b).r 1#5 = zx (k1 b) := fun b => by rw [hS7]; rfl
  have pS7_8 : ∀ b, (S7 b).r 8#5 = zx (x33 b) := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_8]
  have pS7_9 : ∀ b, (S7 b).r 9#5 = zx (x35 b) := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_9]
  have pS7_10 : ∀ b, (S7 b).r 10#5 = zx (x32 b) := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_10]
  have pS7_11 : ∀ b, (S7 b).r 11#5 = zx (x27 b) := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_11]
  have pS7_12 : ∀ b, (S7 b).r 12#5 = zx (x34 b) := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_12]
  have pS7_13 : ∀ b, (S7 b).r 13#5 = zx (x36 b) := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_13]
  have pS7_14 : ∀ b, (S7 b).r 14#5 = zx (x28 b) := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_14]
  have pS7_15 : ∀ b, (S7 b).r 15#5 = zx (x29 b) := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_15]
  have pS7_16 : ∀ b, (S7 b).r 16#5 = zx (x31 b) := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_16]
  have pS7_17 : ∀ b, (S7 b).r 17#5 = zx (x19 b) := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_17]
  have pS7_18 : ∀ b, (S7 b).r 18#5 = zx (k0 b) := fun b => by rw [hS7]; rfl
  have pS7_19 : ∀ b, (S7 b).r 19#5 = X := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_19]
  have pS7_20 : ∀ b, (S7 b).r 20#5 = B := fun b => by
    rw [hS7]; simp (config := { decide := true }) only [setR_r, set, if_false, pS6_20]
  have kS7 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S7 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    rw [hS7]; simp only [setR_r, set, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS6 b j hj
  have mS7 : ∀ b, (S7 b).m = (V b).m := fun b => by rw [hS7]; exact mS6 b
  have sS7 : ∀ b, (S7 b).sp = T := fun b => by rw [hS7]; exact sS6 b
  have vS7 : ∀ b, (S7 b).v = (V b).v := fun b => by rw [hS7]; exact vS6 b
  refine kblk_q809l hR [.logicalShift .W32 .ORR (.gpr 11#5) (.gpr 11#5) (.gpr 16#5) .LSL 0,
        .bitfield .W32 .UBFM (.gpr 16#5) (.gpr 8#5) 6 31,
        .logicalShift .W32 .AND (.gpr 17#5) (.gpr 0#5) (.gpr 17#5) .LSL 0] (by decide)
    0x565c _ 0x100665c#64 0x1006668#64 (by decide +kernel) (fun b => by rw [mS7]; exact cdW b _ (wV b))
    (fun n hn b => hraL 0x565c n _ (by decide) hn (by decide) b) (by decide) (by decide)
    (by decide) (by decide) ?_
  obtain ⟨S8, hS8⟩ : ∃ W : Bool → Vw, W = fun b => blk [.logicalShift .W32 .ORR (.gpr 11#5) (.gpr 11#5) (.gpr 16#5) .LSL 0,
        .bitfield .W32 .UBFM (.gpr 16#5) (.gpr 8#5) 6 31,
        .logicalShift .W32 .AND (.gpr 17#5) (.gpr 0#5) (.gpr 17#5) .LSL 0] (S7 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk [.logicalShift .W32 .ORR (.gpr 11#5) (.gpr 11#5) (.gpr 16#5) .LSL 0,
        .bitfield .W32 .UBFM (.gpr 16#5) (.gpr 8#5) 6 31,
        .logicalShift .W32 .AND (.gpr 17#5) (.gpr 0#5) (.gpr 17#5) .LSL 0] (S7 b)) 0x1006668#64)
      = (fun b => mk (E b) (S8 b) 0x1006668#64) from by funext b; rw [hS8]]
  have pS8_11 : ∀ b, (S8 b).r 11#5 = zx (x37 b) := by
    intro b
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS7_0, pS7_1, pS7_8, pS7_9, pS7_10, pS7_11, pS7_12, pS7_13, pS7_14, pS7_15, pS7_16, pS7_17, pS7_18, pS7_19, pS7_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e37, e38, e39]
  have pS8_16 : ∀ b, (S8 b).r 16#5 = zx (x38 b) := by
    intro b
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS7_0, pS7_1, pS7_8, pS7_9, pS7_10, pS7_11, pS7_12, pS7_13, pS7_14, pS7_15, pS7_16, pS7_17, pS7_18, pS7_19, pS7_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e37, e38, e39]
  have pS8_17 : ∀ b, (S8 b).r 17#5 = zx (x39 b) := by
    intro b
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS7_0, pS7_1, pS7_8, pS7_9, pS7_10, pS7_11, pS7_12, pS7_13, pS7_14, pS7_15, pS7_16, pS7_17, pS7_18, pS7_19, pS7_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e37, e38, e39]
  have pS8_0 : ∀ b, (S8 b).r 0#5 = zx (x22 b) := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS7_0]
  have pS8_1 : ∀ b, (S8 b).r 1#5 = zx (k1 b) := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS7_1]
  have pS8_8 : ∀ b, (S8 b).r 8#5 = zx (x33 b) := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS7_8]
  have pS8_9 : ∀ b, (S8 b).r 9#5 = zx (x35 b) := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS7_9]
  have pS8_10 : ∀ b, (S8 b).r 10#5 = zx (x32 b) := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS7_10]
  have pS8_12 : ∀ b, (S8 b).r 12#5 = zx (x34 b) := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS7_12]
  have pS8_13 : ∀ b, (S8 b).r 13#5 = zx (x36 b) := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS7_13]
  have pS8_14 : ∀ b, (S8 b).r 14#5 = zx (x28 b) := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS7_14]
  have pS8_15 : ∀ b, (S8 b).r 15#5 = zx (x29 b) := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS7_15]
  have pS8_18 : ∀ b, (S8 b).r 18#5 = zx (k0 b) := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS7_18]
  have pS8_19 : ∀ b, (S8 b).r 19#5 = X := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS7_19]
  have pS8_20 : ∀ b, (S8 b).r 20#5 = B := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS7_20]
  have mS8 : ∀ b, (S8 b).m = (V b).m := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact mS7 b
  have sS8 : ∀ b, (S8 b).sp = T := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact sS7 b
  have vS8 : ∀ b, (S8 b).v = (V b).v := fun b => by
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact vS7 b
  have kS8 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S8 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    simp (config := { decide := true }) only [hS8, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      setPs_r, Nat.reduceMod, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS7 b j hj
  refine kldpW_q809l hR 0x1006668#64 0x100666c#64 0x5668 14#5 15#5 20#5 88#64 (at_ B 88)
    k2 k3 (by decide +kernel) (fun b => by rw [mS8]; exact cdW b _ (wV b))
    (hra _ (by decide)) rfl rfl rfl (fun b => by rw [pS8_20]; rfl)
    (fun b => by rw [mS8]; exact rdB b _ (wV b) 88 (by omega))
    (fun b => by rw [mS8, ead4]; exact rdB b _ (wV b) 92 (by omega))
    (fun b => by rw [mS8]; rw [ek2]; exact (hV b).m88)
    (fun b => by rw [mS8, ead4]; rw [ek3]; exact (hV b).m92) ?_
  obtain ⟨S9, hS9⟩ : ∃ W : Bool → Vw, W = fun b => setR (setR (S8 b) 14#5 (zx (k2 b))) 15#5 (zx (k3 b)) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setR (setR (S8 b) 14#5 (zx (k2 b))) 15#5 (zx (k3 b))) 0x100666c#64)
      = (fun b => mk (E b) (S9 b) 0x100666c#64) from by funext b; rw [hS9]]
  have pS9_0 : ∀ b, (S9 b).r 0#5 = zx (x22 b) := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_0]
  have pS9_1 : ∀ b, (S9 b).r 1#5 = zx (k1 b) := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_1]
  have pS9_8 : ∀ b, (S9 b).r 8#5 = zx (x33 b) := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_8]
  have pS9_9 : ∀ b, (S9 b).r 9#5 = zx (x35 b) := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_9]
  have pS9_10 : ∀ b, (S9 b).r 10#5 = zx (x32 b) := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_10]
  have pS9_11 : ∀ b, (S9 b).r 11#5 = zx (x37 b) := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_11]
  have pS9_12 : ∀ b, (S9 b).r 12#5 = zx (x34 b) := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_12]
  have pS9_13 : ∀ b, (S9 b).r 13#5 = zx (x36 b) := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_13]
  have pS9_14 : ∀ b, (S9 b).r 14#5 = zx (k2 b) := fun b => by rw [hS9]; rfl
  have pS9_15 : ∀ b, (S9 b).r 15#5 = zx (k3 b) := fun b => by rw [hS9]; rfl
  have pS9_16 : ∀ b, (S9 b).r 16#5 = zx (x38 b) := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_16]
  have pS9_17 : ∀ b, (S9 b).r 17#5 = zx (x39 b) := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_17]
  have pS9_18 : ∀ b, (S9 b).r 18#5 = zx (k0 b) := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_18]
  have pS9_19 : ∀ b, (S9 b).r 19#5 = X := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_19]
  have pS9_20 : ∀ b, (S9 b).r 20#5 = B := fun b => by
    rw [hS9]; simp (config := { decide := true }) only [setR_r, set, if_false, pS8_20]
  have kS9 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S9 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    rw [hS9]; simp only [setR_r, set, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS8 b j hj
  have mS9 : ∀ b, (S9 b).m = (V b).m := fun b => by rw [hS9]; exact mS8 b
  have sS9 : ∀ b, (S9 b).sp = T := fun b => by rw [hS9]; exact sS8 b
  have vS9 : ∀ b, (S9 b).v = (V b).v := fun b => by rw [hS9]; exact vS8 b
  refine kblk_q809l hR [.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 9#5) (.gpr 8#5) .LSL 26,
        .logicalShift .W32 .ORR (.gpr 13#5) (.gpr 13#5) (.gpr 11#5) .LSL 14,
        .logicalShift .W32 .ORR (.gpr 16#5) (.gpr 16#5) (.gpr 10#5) .LSL 20] (by decide)
    0x566c _ 0x100666c#64 0x1006678#64 (by decide +kernel) (fun b => by rw [mS9]; exact cdW b _ (wV b))
    (fun n hn b => hraL 0x566c n _ (by decide) hn (by decide) b) (by decide) (by decide)
    (by decide) (by decide) ?_
  obtain ⟨S10, hS10⟩ : ∃ W : Bool → Vw, W = fun b => blk [.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 9#5) (.gpr 8#5) .LSL 26,
        .logicalShift .W32 .ORR (.gpr 13#5) (.gpr 13#5) (.gpr 11#5) .LSL 14,
        .logicalShift .W32 .ORR (.gpr 16#5) (.gpr 16#5) (.gpr 10#5) .LSL 20] (S9 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk [.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 9#5) (.gpr 8#5) .LSL 26,
        .logicalShift .W32 .ORR (.gpr 13#5) (.gpr 13#5) (.gpr 11#5) .LSL 14,
        .logicalShift .W32 .ORR (.gpr 16#5) (.gpr 16#5) (.gpr 10#5) .LSL 20] (S9 b)) 0x1006678#64)
      = (fun b => mk (E b) (S10 b) 0x1006678#64) from by funext b; rw [hS10]]
  have pS10_0 : ∀ b, (S10 b).r 0#5 = zx (x40 b) := by
    intro b
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS9_0, pS9_1, pS9_8, pS9_9, pS9_10, pS9_11, pS9_12, pS9_13, pS9_14, pS9_15, pS9_16, pS9_17, pS9_18, pS9_19, pS9_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e40, e41, e42]
  have pS10_13 : ∀ b, (S10 b).r 13#5 = zx (x41 b) := by
    intro b
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS9_0, pS9_1, pS9_8, pS9_9, pS9_10, pS9_11, pS9_12, pS9_13, pS9_14, pS9_15, pS9_16, pS9_17, pS9_18, pS9_19, pS9_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e40, e41, e42]
  have pS10_16 : ∀ b, (S10 b).r 16#5 = zx (x42 b) := by
    intro b
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS9_0, pS9_1, pS9_8, pS9_9, pS9_10, pS9_11, pS9_12, pS9_13, pS9_14, pS9_15, pS9_16, pS9_17, pS9_18, pS9_19, pS9_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e40, e41, e42]
  have pS10_1 : ∀ b, (S10 b).r 1#5 = zx (k1 b) := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS9_1]
  have pS10_8 : ∀ b, (S10 b).r 8#5 = zx (x33 b) := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS9_8]
  have pS10_9 : ∀ b, (S10 b).r 9#5 = zx (x35 b) := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS9_9]
  have pS10_10 : ∀ b, (S10 b).r 10#5 = zx (x32 b) := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS9_10]
  have pS10_11 : ∀ b, (S10 b).r 11#5 = zx (x37 b) := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS9_11]
  have pS10_12 : ∀ b, (S10 b).r 12#5 = zx (x34 b) := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS9_12]
  have pS10_14 : ∀ b, (S10 b).r 14#5 = zx (k2 b) := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS9_14]
  have pS10_15 : ∀ b, (S10 b).r 15#5 = zx (k3 b) := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS9_15]
  have pS10_17 : ∀ b, (S10 b).r 17#5 = zx (x39 b) := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS9_17]
  have pS10_18 : ∀ b, (S10 b).r 18#5 = zx (k0 b) := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS9_18]
  have pS10_19 : ∀ b, (S10 b).r 19#5 = X := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS9_19]
  have pS10_20 : ∀ b, (S10 b).r 20#5 = B := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS9_20]
  have mS10 : ∀ b, (S10 b).m = (V b).m := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact mS9 b
  have sS10 : ∀ b, (S10 b).sp = T := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact sS9 b
  have vS10 : ∀ b, (S10 b).v = (V b).v := fun b => by
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact vS9 b
  have kS10 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S10 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    simp (config := { decide := true }) only [hS10, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      setPs_r, Nat.reduceMod, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS9 b j hj
  obtain ⟨M1, hM1⟩ : ∃ M : Bool → Memory, M = fun b =>
      (((S10 b).m.write32 (at_ B 36) (x35 b)).write32 (at_ B 36 + 4#64) (x33 b)) := ⟨_, rfl⟩
  have wM1 : ∀ b, Wrote A (V b).m (M1 b) := fun b => by
    rw [hM1]; simp only [mS10, show at_ B 36 + 4#64 = at_ B 40 from at_add_q809l B 36 4]
    exact wA b _ _ _ (wA b _ _ _ (wV b) (inB b 36 (by omega))) (inB b 40 (by omega))
  refine kstpW_q809l hR 0x1006678#64 0x100667c#64 0x5678 9#5 8#5 20#5 36#64 (at_ B 36)
    (fun b => x35 b) (fun b => x33 b) M1 (by decide +kernel) (fun b => by rw [mS10]; exact cdW b _ (wV b))
    (hra _ (by decide)) rfl rfl rfl (fun b => by rw [pS10_20]; rfl)
    (fun b => by rw [pS10_9, lo32_zx_q809l])
    (fun b => by rw [pS10_8, lo32_zx_q809l])
    (fun b => by rw [mS10]; exact rwB b _ (wV b) 36 (by omega))
    (fun b => by rw [mS10, show at_ B 36 + 4#64 = at_ B 40 from at_add_q809l B 36 4]; exact rwB b _ (wV b) 40 (by omega))
    (fun b => by rw [hM1]) ?_
  obtain ⟨S11, hS11⟩ : ∃ W : Bool → Vw, W = fun b => setM (S10 b) (M1 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setM (S10 b) (M1 b)) 0x100667c#64)
      = (fun b => mk (E b) (S11 b) 0x100667c#64) from by funext b; rw [hS11]]
  have pS11_0 : ∀ b, (S11 b).r 0#5 = zx (x40 b) := fun b => by rw [hS11]; exact pS10_0 b
  have pS11_1 : ∀ b, (S11 b).r 1#5 = zx (k1 b) := fun b => by rw [hS11]; exact pS10_1 b
  have pS11_8 : ∀ b, (S11 b).r 8#5 = zx (x33 b) := fun b => by rw [hS11]; exact pS10_8 b
  have pS11_9 : ∀ b, (S11 b).r 9#5 = zx (x35 b) := fun b => by rw [hS11]; exact pS10_9 b
  have pS11_10 : ∀ b, (S11 b).r 10#5 = zx (x32 b) := fun b => by rw [hS11]; exact pS10_10 b
  have pS11_11 : ∀ b, (S11 b).r 11#5 = zx (x37 b) := fun b => by rw [hS11]; exact pS10_11 b
  have pS11_12 : ∀ b, (S11 b).r 12#5 = zx (x34 b) := fun b => by rw [hS11]; exact pS10_12 b
  have pS11_13 : ∀ b, (S11 b).r 13#5 = zx (x41 b) := fun b => by rw [hS11]; exact pS10_13 b
  have pS11_14 : ∀ b, (S11 b).r 14#5 = zx (k2 b) := fun b => by rw [hS11]; exact pS10_14 b
  have pS11_15 : ∀ b, (S11 b).r 15#5 = zx (k3 b) := fun b => by rw [hS11]; exact pS10_15 b
  have pS11_16 : ∀ b, (S11 b).r 16#5 = zx (x42 b) := fun b => by rw [hS11]; exact pS10_16 b
  have pS11_17 : ∀ b, (S11 b).r 17#5 = zx (x39 b) := fun b => by rw [hS11]; exact pS10_17 b
  have pS11_18 : ∀ b, (S11 b).r 18#5 = zx (k0 b) := fun b => by rw [hS11]; exact pS10_18 b
  have pS11_19 : ∀ b, (S11 b).r 19#5 = X := fun b => by rw [hS11]; exact pS10_19 b
  have pS11_20 : ∀ b, (S11 b).r 20#5 = B := fun b => by rw [hS11]; exact pS10_20 b
  have kS11 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S11 b).r j = (V b).r j := fun b j hj => by
    rw [hS11]; exact kS10 b j hj
  have mS11 : ∀ b, (S11 b).m = M1 b := fun b => by rw [hS11]; rfl
  have sS11 : ∀ b, (S11 b).sp = T := fun b => by rw [hS11]; exact sS10 b
  have vS11 : ∀ b, (S11 b).v = (V b).v := fun b => by rw [hS11]; exact vS10 b
  refine kblk_q809l hR [.logicalImm .W32 .AND (.gpr 12#5) (.gpr 12#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADDS (.gpr 8#5) (.gpr 0#5) (.gpr 18#5) .LSL 0,
        .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 13#5) (.gpr 14#5) .LSL 0,
        .bitfield .W32 .UBFM (.gpr 13#5) (.gpr 11#5) 18 31,
        .addSubCarry .W64 .ADD (.gpr 14#5) (.gpr 16#5) (.gpr 1#5)] (by decide)
    0x567c _ 0x100667c#64 0x1006690#64 (by decide +kernel) (fun b => by rw [mS11]; exact cdW b _ (wM1 b))
    (fun n hn b => hraL 0x567c n _ (by decide) hn (by decide) b) (by decide) (by decide)
    (by decide) (by decide) ?_
  obtain ⟨S12, hS12⟩ : ∃ W : Bool → Vw, W = fun b => blk [.logicalImm .W32 .AND (.gpr 12#5) (.gpr 12#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADDS (.gpr 8#5) (.gpr 0#5) (.gpr 18#5) .LSL 0,
        .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 13#5) (.gpr 14#5) .LSL 0,
        .bitfield .W32 .UBFM (.gpr 13#5) (.gpr 11#5) 18 31,
        .addSubCarry .W64 .ADD (.gpr 14#5) (.gpr 16#5) (.gpr 1#5)] (S11 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk [.logicalImm .W32 .AND (.gpr 12#5) (.gpr 12#5) 0x03ffffff03ffffff#64,
        .addSubShift .W32 .ADDS (.gpr 8#5) (.gpr 0#5) (.gpr 18#5) .LSL 0,
        .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 13#5) (.gpr 14#5) .LSL 0,
        .bitfield .W32 .UBFM (.gpr 13#5) (.gpr 11#5) 18 31,
        .addSubCarry .W64 .ADD (.gpr 14#5) (.gpr 16#5) (.gpr 1#5)] (S11 b)) 0x1006690#64)
      = (fun b => mk (E b) (S12 b) 0x1006690#64) from by funext b; rw [hS12]]
  have pS12_8 : ∀ b, (S12 b).r 8#5 = zx (x44 b) := by
    intro b
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS11_0, pS11_1, pS11_8, pS11_9, pS11_10, pS11_11, pS11_12, pS11_13, pS11_14, pS11_15, pS11_16, pS11_17, pS11_18, pS11_19, pS11_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e43, e44, e45, e46, e47]
  have pS12_9 : ∀ b, (S12 b).r 9#5 = x45 b := by
    intro b
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS11_0, pS11_1, pS11_8, pS11_9, pS11_10, pS11_11, pS11_12, pS11_13, pS11_14, pS11_15, pS11_16, pS11_17, pS11_18, pS11_19, pS11_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e43, e44, e45, e46, e47]
  have pS12_12 : ∀ b, (S12 b).r 12#5 = zx (x43 b) := by
    intro b
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS11_0, pS11_1, pS11_8, pS11_9, pS11_10, pS11_11, pS11_12, pS11_13, pS11_14, pS11_15, pS11_16, pS11_17, pS11_18, pS11_19, pS11_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e43, e44, e45, e46, e47]
  have pS12_13 : ∀ b, (S12 b).r 13#5 = zx (x46 b) := by
    intro b
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS11_0, pS11_1, pS11_8, pS11_9, pS11_10, pS11_11, pS11_12, pS11_13, pS11_14, pS11_15, pS11_16, pS11_17, pS11_18, pS11_19, pS11_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e43, e44, e45, e46, e47]
  have pS12_14 : ∀ b, (S12 b).r 14#5 = x47 b := by
    intro b
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS11_0, pS11_1, pS11_8, pS11_9, pS11_10, pS11_11, pS11_12, pS11_13, pS11_14, pS11_15, pS11_16, pS11_17, pS11_18, pS11_19, pS11_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e43, e44, e45, e46, e47]
  have pS12_0 : ∀ b, (S12 b).r 0#5 = zx (x40 b) := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS11_0]
  have pS12_1 : ∀ b, (S12 b).r 1#5 = zx (k1 b) := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS11_1]
  have pS12_10 : ∀ b, (S12 b).r 10#5 = zx (x32 b) := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS11_10]
  have pS12_11 : ∀ b, (S12 b).r 11#5 = zx (x37 b) := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS11_11]
  have pS12_15 : ∀ b, (S12 b).r 15#5 = zx (k3 b) := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS11_15]
  have pS12_16 : ∀ b, (S12 b).r 16#5 = zx (x42 b) := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS11_16]
  have pS12_17 : ∀ b, (S12 b).r 17#5 = zx (x39 b) := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS11_17]
  have pS12_18 : ∀ b, (S12 b).r 18#5 = zx (k0 b) := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS11_18]
  have pS12_19 : ∀ b, (S12 b).r 19#5 = X := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS11_19]
  have pS12_20 : ∀ b, (S12 b).r 20#5 = B := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS11_20]
  have mS12 : ∀ b, (S12 b).m = M1 b := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact mS11 b
  have sS12 : ∀ b, (S12 b).sp = T := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact sS11 b
  have vS12 : ∀ b, (S12 b).v = (V b).v := fun b => by
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact vS11 b
  have kS12 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S12 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    simp (config := { decide := true }) only [hS12, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      setPs_r, Nat.reduceMod, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS11 b j hj
  obtain ⟨M2, hM2⟩ : ∃ M : Bool → Memory, M = fun b =>
      (((S12 b).m.write32 (at_ B 44) (x32 b)).write32 (at_ B 44 + 4#64) (x37 b)) := ⟨_, rfl⟩
  have wM2 : ∀ b, Wrote A (V b).m (M2 b) := fun b => by
    rw [hM2]; simp only [mS12, show at_ B 44 + 4#64 = at_ B 48 from at_add_q809l B 44 4]
    exact wA b _ _ _ (wA b _ _ _ (wM1 b) (inB b 44 (by omega))) (inB b 48 (by omega))
  refine kstpW_q809l hR 0x1006690#64 0x1006694#64 0x5690 10#5 11#5 20#5 44#64 (at_ B 44)
    (fun b => x32 b) (fun b => x37 b) M2 (by decide +kernel) (fun b => by rw [mS12]; exact cdW b _ (wM1 b))
    (hra _ (by decide)) rfl rfl rfl (fun b => by rw [pS12_20]; rfl)
    (fun b => by rw [pS12_10, lo32_zx_q809l])
    (fun b => by rw [pS12_11, lo32_zx_q809l])
    (fun b => by rw [mS12]; exact rwB b _ (wM1 b) 44 (by omega))
    (fun b => by rw [mS12, show at_ B 44 + 4#64 = at_ B 48 from at_add_q809l B 44 4]; exact rwB b _ (wM1 b) 48 (by omega))
    (fun b => by rw [hM2]) ?_
  obtain ⟨S13, hS13⟩ : ∃ W : Bool → Vw, W = fun b => setM (S12 b) (M2 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setM (S12 b) (M2 b)) 0x1006694#64)
      = (fun b => mk (E b) (S13 b) 0x1006694#64) from by funext b; rw [hS13]]
  have pS13_0 : ∀ b, (S13 b).r 0#5 = zx (x40 b) := fun b => by rw [hS13]; exact pS12_0 b
  have pS13_1 : ∀ b, (S13 b).r 1#5 = zx (k1 b) := fun b => by rw [hS13]; exact pS12_1 b
  have pS13_8 : ∀ b, (S13 b).r 8#5 = zx (x44 b) := fun b => by rw [hS13]; exact pS12_8 b
  have pS13_9 : ∀ b, (S13 b).r 9#5 = x45 b := fun b => by rw [hS13]; exact pS12_9 b
  have pS13_10 : ∀ b, (S13 b).r 10#5 = zx (x32 b) := fun b => by rw [hS13]; exact pS12_10 b
  have pS13_11 : ∀ b, (S13 b).r 11#5 = zx (x37 b) := fun b => by rw [hS13]; exact pS12_11 b
  have pS13_12 : ∀ b, (S13 b).r 12#5 = zx (x43 b) := fun b => by rw [hS13]; exact pS12_12 b
  have pS13_13 : ∀ b, (S13 b).r 13#5 = zx (x46 b) := fun b => by rw [hS13]; exact pS12_13 b
  have pS13_14 : ∀ b, (S13 b).r 14#5 = x47 b := fun b => by rw [hS13]; exact pS12_14 b
  have pS13_15 : ∀ b, (S13 b).r 15#5 = zx (k3 b) := fun b => by rw [hS13]; exact pS12_15 b
  have pS13_16 : ∀ b, (S13 b).r 16#5 = zx (x42 b) := fun b => by rw [hS13]; exact pS12_16 b
  have pS13_17 : ∀ b, (S13 b).r 17#5 = zx (x39 b) := fun b => by rw [hS13]; exact pS12_17 b
  have pS13_18 : ∀ b, (S13 b).r 18#5 = zx (k0 b) := fun b => by rw [hS13]; exact pS12_18 b
  have pS13_19 : ∀ b, (S13 b).r 19#5 = X := fun b => by rw [hS13]; exact pS12_19 b
  have pS13_20 : ∀ b, (S13 b).r 20#5 = B := fun b => by rw [hS13]; exact pS12_20 b
  have kS13 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S13 b).r j = (V b).r j := fun b j hj => by
    rw [hS13]; exact kS12 b j hj
  have mS13 : ∀ b, (S13 b).m = M2 b := fun b => by rw [hS13]; rfl
  have sS13 : ∀ b, (S13 b).sp = T := fun b => by rw [hS13]; exact sS12 b
  have vS13 : ∀ b, (S13 b).v = (V b).v := fun b => by rw [hS13]; exact vS12 b
  refine kblk_q809l hR [.logicalShift .W32 .ORR (.gpr 10#5) (.gpr 17#5) (.gpr 12#5) .LSL 0,
        .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 14#5) .LSR 32] (by decide)
    0x5694 _ 0x1006694#64 0x100669c#64 (by decide +kernel) (fun b => by rw [mS13]; exact cdW b _ (wM2 b))
    (fun n hn b => hraL 0x5694 n _ (by decide) hn (by decide) b) (by decide) (by decide)
    (by decide) (by decide) ?_
  obtain ⟨S14, hS14⟩ : ∃ W : Bool → Vw, W = fun b => blk [.logicalShift .W32 .ORR (.gpr 10#5) (.gpr 17#5) (.gpr 12#5) .LSL 0,
        .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 14#5) .LSR 32] (S13 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk [.logicalShift .W32 .ORR (.gpr 10#5) (.gpr 17#5) (.gpr 12#5) .LSL 0,
        .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 14#5) .LSR 32] (S13 b)) 0x100669c#64)
      = (fun b => mk (E b) (S14 b) 0x100669c#64) from by funext b; rw [hS14]]
  have pS14_9 : ∀ b, (S14 b).r 9#5 = x49 b := by
    intro b
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS13_0, pS13_1, pS13_8, pS13_9, pS13_10, pS13_11, pS13_12, pS13_13, pS13_14, pS13_15, pS13_16, pS13_17, pS13_18, pS13_19, pS13_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e48, e49]
  have pS14_10 : ∀ b, (S14 b).r 10#5 = zx (x48 b) := by
    intro b
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS13_0, pS13_1, pS13_8, pS13_9, pS13_10, pS13_11, pS13_12, pS13_13, pS13_14, pS13_15, pS13_16, pS13_17, pS13_18, pS13_19, pS13_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e48, e49]
  have pS14_0 : ∀ b, (S14 b).r 0#5 = zx (x40 b) := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_0]
  have pS14_1 : ∀ b, (S14 b).r 1#5 = zx (k1 b) := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_1]
  have pS14_8 : ∀ b, (S14 b).r 8#5 = zx (x44 b) := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_8]
  have pS14_11 : ∀ b, (S14 b).r 11#5 = zx (x37 b) := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_11]
  have pS14_12 : ∀ b, (S14 b).r 12#5 = zx (x43 b) := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_12]
  have pS14_13 : ∀ b, (S14 b).r 13#5 = zx (x46 b) := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_13]
  have pS14_14 : ∀ b, (S14 b).r 14#5 = x47 b := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_14]
  have pS14_15 : ∀ b, (S14 b).r 15#5 = zx (k3 b) := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_15]
  have pS14_16 : ∀ b, (S14 b).r 16#5 = zx (x42 b) := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_16]
  have pS14_17 : ∀ b, (S14 b).r 17#5 = zx (x39 b) := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_17]
  have pS14_18 : ∀ b, (S14 b).r 18#5 = zx (k0 b) := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_18]
  have pS14_19 : ∀ b, (S14 b).r 19#5 = X := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_19]
  have pS14_20 : ∀ b, (S14 b).r 20#5 = B := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS13_20]
  have mS14 : ∀ b, (S14 b).m = M2 b := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact mS13 b
  have sS14 : ∀ b, (S14 b).sp = T := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact sS13 b
  have vS14 : ∀ b, (S14 b).v = (V b).v := fun b => by
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact vS13 b
  have kS14 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S14 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    simp (config := { decide := true }) only [hS14, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      setPs_r, Nat.reduceMod, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS13 b j hj
  obtain ⟨M3, hM3⟩ : ∃ M : Bool → Memory, M = fun b => (S14 b).m.write32 (at_ B 52) (x48 b) := ⟨_, rfl⟩
  have wM3 : ∀ b, Wrote A (V b).m (M3 b) := fun b => by
    rw [hM3]; simp only [mS14]
    exact wA b _ _ _ (wM2 b) (inB b 52 (by omega))
  refine kstr_q809l hR 0x100669c#64 0x10066a0#64 0x569c .W32 (.gpr 10#5) 20#5 52#64 (at_ B 52) _ (Or.inl rfl)
    (fun b => (S14 b).r 10#5) M3 (by decide +kernel) (fun b => by rw [mS14]; exact cdW b _ (wM2 b))
    (hra _ (by decide)) rfl (fun b => by rw [pS14_20]; rfl) (fun b => r64_q809l (E b) (S14 b) _ 10#5 (by decide))
    (fun b => by rw [mS14]; exact rwB b _ (wM2 b) 52 (by omega))
    (fun b => by
      rw [hM3]
      show _ = Mem.write32 _ _ (lo32 ((S14 b).r 10#5))
      rw [pS14_10, lo32_zx_q809l]) ?_
  obtain ⟨S15, hS15⟩ : ∃ W : Bool → Vw, W = fun b => setM (S14 b) (M3 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setM (S14 b) (M3 b)) 0x10066a0#64)
      = (fun b => mk (E b) (S15 b) 0x10066a0#64) from by funext b; rw [hS15]]
  have pS15_0 : ∀ b, (S15 b).r 0#5 = zx (x40 b) := fun b => by rw [hS15]; exact pS14_0 b
  have pS15_1 : ∀ b, (S15 b).r 1#5 = zx (k1 b) := fun b => by rw [hS15]; exact pS14_1 b
  have pS15_8 : ∀ b, (S15 b).r 8#5 = zx (x44 b) := fun b => by rw [hS15]; exact pS14_8 b
  have pS15_9 : ∀ b, (S15 b).r 9#5 = x49 b := fun b => by rw [hS15]; exact pS14_9 b
  have pS15_10 : ∀ b, (S15 b).r 10#5 = zx (x48 b) := fun b => by rw [hS15]; exact pS14_10 b
  have pS15_11 : ∀ b, (S15 b).r 11#5 = zx (x37 b) := fun b => by rw [hS15]; exact pS14_11 b
  have pS15_12 : ∀ b, (S15 b).r 12#5 = zx (x43 b) := fun b => by rw [hS15]; exact pS14_12 b
  have pS15_13 : ∀ b, (S15 b).r 13#5 = zx (x46 b) := fun b => by rw [hS15]; exact pS14_13 b
  have pS15_14 : ∀ b, (S15 b).r 14#5 = x47 b := fun b => by rw [hS15]; exact pS14_14 b
  have pS15_15 : ∀ b, (S15 b).r 15#5 = zx (k3 b) := fun b => by rw [hS15]; exact pS14_15 b
  have pS15_16 : ∀ b, (S15 b).r 16#5 = zx (x42 b) := fun b => by rw [hS15]; exact pS14_16 b
  have pS15_17 : ∀ b, (S15 b).r 17#5 = zx (x39 b) := fun b => by rw [hS15]; exact pS14_17 b
  have pS15_18 : ∀ b, (S15 b).r 18#5 = zx (k0 b) := fun b => by rw [hS15]; exact pS14_18 b
  have pS15_19 : ∀ b, (S15 b).r 19#5 = X := fun b => by rw [hS15]; exact pS14_19 b
  have pS15_20 : ∀ b, (S15 b).r 20#5 = B := fun b => by rw [hS15]; exact pS14_20 b
  have kS15 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S15 b).r j = (V b).r j := fun b j hj => by
    rw [hS15]; exact kS14 b j hj
  have mS15 : ∀ b, (S15 b).m = M3 b := fun b => by rw [hS15]; rfl
  have sS15 : ∀ b, (S15 b).sp = T := fun b => by rw [hS15]; exact sS14 b
  have vS15 : ∀ b, (S15 b).v = (V b).v := fun b => by rw [hS15]; exact vS14 b
  refine kblk_q809l hR [.logicalShift .W32 .ORR (.gpr 10#5) (.gpr 13#5) (.gpr 10#5) .LSL 8] (by decide)
    0x56a0 _ 0x10066a0#64 0x10066a4#64 (by decide +kernel) (fun b => by rw [mS15]; exact cdW b _ (wM3 b))
    (fun n hn b => hraL 0x56a0 n _ (by decide) hn (by decide) b) (by decide) (by decide)
    (by decide) (by decide) ?_
  obtain ⟨S16, hS16⟩ : ∃ W : Bool → Vw, W = fun b => blk [.logicalShift .W32 .ORR (.gpr 10#5) (.gpr 13#5) (.gpr 10#5) .LSL 8] (S15 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk [.logicalShift .W32 .ORR (.gpr 10#5) (.gpr 13#5) (.gpr 10#5) .LSL 8] (S15 b)) 0x10066a4#64)
      = (fun b => mk (E b) (S16 b) 0x10066a4#64) from by funext b; rw [hS16]]
  have pS16_10 : ∀ b, (S16 b).r 10#5 = zx (x50 b) := by
    intro b
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS15_0, pS15_1, pS15_8, pS15_9, pS15_10, pS15_11, pS15_12, pS15_13, pS15_14, pS15_15, pS15_16, pS15_17, pS15_18, pS15_19, pS15_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e50]
  have pS16_0 : ∀ b, (S16 b).r 0#5 = zx (x40 b) := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_0]
  have pS16_1 : ∀ b, (S16 b).r 1#5 = zx (k1 b) := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_1]
  have pS16_8 : ∀ b, (S16 b).r 8#5 = zx (x44 b) := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_8]
  have pS16_9 : ∀ b, (S16 b).r 9#5 = x49 b := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_9]
  have pS16_11 : ∀ b, (S16 b).r 11#5 = zx (x37 b) := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_11]
  have pS16_12 : ∀ b, (S16 b).r 12#5 = zx (x43 b) := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_12]
  have pS16_13 : ∀ b, (S16 b).r 13#5 = zx (x46 b) := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_13]
  have pS16_14 : ∀ b, (S16 b).r 14#5 = x47 b := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_14]
  have pS16_15 : ∀ b, (S16 b).r 15#5 = zx (k3 b) := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_15]
  have pS16_16 : ∀ b, (S16 b).r 16#5 = zx (x42 b) := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_16]
  have pS16_17 : ∀ b, (S16 b).r 17#5 = zx (x39 b) := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_17]
  have pS16_18 : ∀ b, (S16 b).r 18#5 = zx (k0 b) := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_18]
  have pS16_19 : ∀ b, (S16 b).r 19#5 = X := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_19]
  have pS16_20 : ∀ b, (S16 b).r 20#5 = B := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS15_20]
  have mS16 : ∀ b, (S16 b).m = M3 b := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact mS15 b
  have sS16 : ∀ b, (S16 b).sp = T := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact sS15 b
  have vS16 : ∀ b, (S16 b).v = (V b).v := fun b => by
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact vS15 b
  have kS16 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S16 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    simp (config := { decide := true }) only [hS16, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      setPs_r, Nat.reduceMod, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS15 b j hj
  obtain ⟨M4, hM4⟩ : ∃ M : Bool → Memory, M = fun b =>
      (((S16 b).m.write32 (at_ X 0) (x44 b)).write32 (at_ X 0 + 4#64) (lo32 (x47 b))) := ⟨_, rfl⟩
  have wM4 : ∀ b, Wrote A (V b).m (M4 b) := fun b => by
    rw [hM4]; simp only [mS16, show at_ X 0 + 4#64 = at_ X 4 from at_add_q809l X 0 4]
    exact wA b _ _ _ (wA b _ _ _ (wM3 b) (inX b 0 (by omega))) (inX b 4 (by omega))
  refine kstpW_q809l hR 0x10066a4#64 0x10066a8#64 0x56a4 8#5 14#5 19#5 0#64 (at_ X 0)
    (fun b => x44 b) (fun b => lo32 (x47 b)) M4 (by decide +kernel) (fun b => by rw [mS16]; exact cdW b _ (wM3 b))
    (hra _ (by decide)) rfl rfl rfl (fun b => by rw [pS16_19]; rfl)
    (fun b => by rw [pS16_8, lo32_zx_q809l])
    (fun b => by rw [pS16_14])
    (fun b => by rw [mS16]; exact rwX b _ (wM3 b) 0 (by omega))
    (fun b => by rw [mS16, show at_ X 0 + 4#64 = at_ X 4 from at_add_q809l X 0 4]; exact rwX b _ (wM3 b) 4 (by omega))
    (fun b => by rw [hM4]) ?_
  obtain ⟨S17, hS17⟩ : ∃ W : Bool → Vw, W = fun b => setM (S16 b) (M4 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setM (S16 b) (M4 b)) 0x10066a8#64)
      = (fun b => mk (E b) (S17 b) 0x10066a8#64) from by funext b; rw [hS17]]
  have pS17_0 : ∀ b, (S17 b).r 0#5 = zx (x40 b) := fun b => by rw [hS17]; exact pS16_0 b
  have pS17_1 : ∀ b, (S17 b).r 1#5 = zx (k1 b) := fun b => by rw [hS17]; exact pS16_1 b
  have pS17_8 : ∀ b, (S17 b).r 8#5 = zx (x44 b) := fun b => by rw [hS17]; exact pS16_8 b
  have pS17_9 : ∀ b, (S17 b).r 9#5 = x49 b := fun b => by rw [hS17]; exact pS16_9 b
  have pS17_10 : ∀ b, (S17 b).r 10#5 = zx (x50 b) := fun b => by rw [hS17]; exact pS16_10 b
  have pS17_11 : ∀ b, (S17 b).r 11#5 = zx (x37 b) := fun b => by rw [hS17]; exact pS16_11 b
  have pS17_12 : ∀ b, (S17 b).r 12#5 = zx (x43 b) := fun b => by rw [hS17]; exact pS16_12 b
  have pS17_13 : ∀ b, (S17 b).r 13#5 = zx (x46 b) := fun b => by rw [hS17]; exact pS16_13 b
  have pS17_14 : ∀ b, (S17 b).r 14#5 = x47 b := fun b => by rw [hS17]; exact pS16_14 b
  have pS17_15 : ∀ b, (S17 b).r 15#5 = zx (k3 b) := fun b => by rw [hS17]; exact pS16_15 b
  have pS17_16 : ∀ b, (S17 b).r 16#5 = zx (x42 b) := fun b => by rw [hS17]; exact pS16_16 b
  have pS17_17 : ∀ b, (S17 b).r 17#5 = zx (x39 b) := fun b => by rw [hS17]; exact pS16_17 b
  have pS17_18 : ∀ b, (S17 b).r 18#5 = zx (k0 b) := fun b => by rw [hS17]; exact pS16_18 b
  have pS17_19 : ∀ b, (S17 b).r 19#5 = X := fun b => by rw [hS17]; exact pS16_19 b
  have pS17_20 : ∀ b, (S17 b).r 20#5 = B := fun b => by rw [hS17]; exact pS16_20 b
  have kS17 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S17 b).r j = (V b).r j := fun b j hj => by
    rw [hS17]; exact kS16 b j hj
  have mS17 : ∀ b, (S17 b).m = M4 b := fun b => by rw [hS17]; rfl
  have sS17 : ∀ b, (S17 b).sp = T := fun b => by rw [hS17]; exact sS16 b
  have vS17 : ∀ b, (S17 b).v = (V b).v := fun b => by rw [hS17]; exact vS16 b
  refine kblk_q809l hR [.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 9#5) 32 63,
        .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 15#5) .LSL 0,
        .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 10#5) (.gpr 8#5) .LSL 0] (by decide)
    0x56a8 _ 0x10066a8#64 0x10066b4#64 (by decide +kernel) (fun b => by rw [mS17]; exact cdW b _ (wM4 b))
    (fun n hn b => hraL 0x56a8 n _ (by decide) hn (by decide) b) (by decide) (by decide)
    (by decide) (by decide) ?_
  obtain ⟨S18, hS18⟩ : ∃ W : Bool → Vw, W = fun b => blk [.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 9#5) 32 63,
        .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 15#5) .LSL 0,
        .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 10#5) (.gpr 8#5) .LSL 0] (S17 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (blk [.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 9#5) 32 63,
        .addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 15#5) .LSL 0,
        .addSubShift .W32 .ADD (.gpr 8#5) (.gpr 10#5) (.gpr 8#5) .LSL 0] (S17 b)) 0x10066b4#64)
      = (fun b => mk (E b) (S18 b) 0x10066b4#64) from by funext b; rw [hS18]]
  have pS18_8 : ∀ b, (S18 b).r 8#5 = zx (x53 b) := by
    intro b
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS17_0, pS17_1, pS17_8, pS17_9, pS17_10, pS17_11, pS17_12, pS17_13, pS17_14, pS17_15, pS17_16, pS17_17, pS17_18, pS17_19, pS17_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e51, e52, e53]
  have pS18_10 : ∀ b, (S18 b).r 10#5 = zx (x52 b) := by
    intro b
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setR_m, setR_sp, setR_v, setPs_r, setPs_ps, lo32_zx_q809l, mk26_q809l, mkfc_q809l, mk5_q809l, mk1_q809l, Nat.zero_mod,
      BitVec.shiftLeft_zero, Nat.reduceMod, pS17_0, pS17_1, pS17_8, pS17_9, pS17_10, pS17_11, pS17_12, pS17_13, pS17_14, pS17_15, pS17_16, pS17_17, pS17_18, pS17_19, pS17_20]
    try simp only [setR_ps, setPs_ps, carry32_q809l, eC, e51, e52, e53]
  have pS18_0 : ∀ b, (S18 b).r 0#5 = zx (x40 b) := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_0]
  have pS18_1 : ∀ b, (S18 b).r 1#5 = zx (k1 b) := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_1]
  have pS18_9 : ∀ b, (S18 b).r 9#5 = x49 b := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_9]
  have pS18_11 : ∀ b, (S18 b).r 11#5 = zx (x37 b) := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_11]
  have pS18_12 : ∀ b, (S18 b).r 12#5 = zx (x43 b) := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_12]
  have pS18_13 : ∀ b, (S18 b).r 13#5 = zx (x46 b) := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_13]
  have pS18_14 : ∀ b, (S18 b).r 14#5 = x47 b := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_14]
  have pS18_15 : ∀ b, (S18 b).r 15#5 = zx (k3 b) := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_15]
  have pS18_16 : ∀ b, (S18 b).r 16#5 = zx (x42 b) := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_16]
  have pS18_17 : ∀ b, (S18 b).r 17#5 = zx (x39 b) := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_17]
  have pS18_18 : ∀ b, (S18 b).r 18#5 = zx (k0 b) := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_18]
  have pS18_19 : ∀ b, (S18 b).r 19#5 = X := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_19]
  have pS18_20 : ∀ b, (S18 b).r 20#5 = B := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      if_true, if_false, setPs_r, Nat.reduceMod, pS17_20]
  have mS18 : ∀ b, (S18 b).m = M4 b := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact mS17 b
  have sS18 : ∀ b, (S18 b).sp = T := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact sS17 b
  have vS18 : ∀ b, (S18 b).v = (V b).v := fun b => by
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_m, setR_sp, setR_v,
      setPs_m, setPs_sp, setPs_v, Nat.reduceMod]
    exact vS17 b
  have kS18 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S18 b).r j = (V b).r j := fun b j hj => by
    have ne : ∀ c : BitVec 5, c.toNat < 19 → j ≠ c := fun c hc e => by rw [e] at hj; omega
    simp (config := { decide := true }) only [hS18, blk, List.foldl_cons, List.foldl_nil, f_add32lsr_q809l, s_add32_q809l, s_andi32_q809l, f_orri32_q809l, f_and32_q809l, f_orr32w_q809l, f_ubfm32_q809l, f_sbfm31_q809l, f_addi32_q809l, f_subi32_q809l, f_adds32_q809l, f_adc64_q809l, f_add64_q809l, s_addlsr_q809l, f_lsr32_q809l, setR_r, set,
      setPs_r, Nat.reduceMod, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide)), if_neg (ne 5#5 (by decide)), if_neg (ne 6#5 (by decide)), if_neg (ne 7#5 (by decide)), if_neg (ne 8#5 (by decide)), if_neg (ne 9#5 (by decide)), if_neg (ne 10#5 (by decide)), if_neg (ne 11#5 (by decide)), if_neg (ne 12#5 (by decide)), if_neg (ne 13#5 (by decide)), if_neg (ne 14#5 (by decide)), if_neg (ne 15#5 (by decide)), if_neg (ne 16#5 (by decide)), if_neg (ne 17#5 (by decide)), if_neg (ne 18#5 (by decide))]
    try exact kS17 b j hj
  obtain ⟨M5, hM5⟩ : ∃ M : Bool → Memory, M = fun b =>
      (((S18 b).m.write32 (at_ X 8) (lo32 (x49 b))).write32 (at_ X 8 + 4#64) (x53 b)) := ⟨_, rfl⟩
  have wM5 : ∀ b, Wrote A (V b).m (M5 b) := fun b => by
    rw [hM5]; simp only [mS18, show at_ X 8 + 4#64 = at_ X 12 from at_add_q809l X 8 4]
    exact wA b _ _ _ (wA b _ _ _ (wM4 b) (inX b 8 (by omega))) (inX b 12 (by omega))
  refine kstpW_q809l hR 0x10066b4#64 0x10066b8#64 0x56b4 9#5 8#5 19#5 8#64 (at_ X 8)
    (fun b => lo32 (x49 b)) (fun b => x53 b) M5 (by decide +kernel) (fun b => by rw [mS18]; exact cdW b _ (wM4 b))
    (hra _ (by decide)) rfl rfl rfl (fun b => by rw [pS18_19]; rfl)
    (fun b => by rw [pS18_9])
    (fun b => by rw [pS18_8, lo32_zx_q809l])
    (fun b => by rw [mS18]; exact rwX b _ (wM4 b) 8 (by omega))
    (fun b => by rw [mS18, show at_ X 8 + 4#64 = at_ X 12 from at_add_q809l X 8 4]; exact rwX b _ (wM4 b) 12 (by omega))
    (fun b => by rw [hM5]) ?_
  obtain ⟨S19, hS19⟩ : ∃ W : Bool → Vw, W = fun b => setM (S18 b) (M5 b) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setM (S18 b) (M5 b)) 0x10066b8#64)
      = (fun b => mk (E b) (S19 b) 0x10066b8#64) from by funext b; rw [hS19]]
  have pS19_0 : ∀ b, (S19 b).r 0#5 = zx (x40 b) := fun b => by rw [hS19]; exact pS18_0 b
  have pS19_1 : ∀ b, (S19 b).r 1#5 = zx (k1 b) := fun b => by rw [hS19]; exact pS18_1 b
  have pS19_8 : ∀ b, (S19 b).r 8#5 = zx (x53 b) := fun b => by rw [hS19]; exact pS18_8 b
  have pS19_9 : ∀ b, (S19 b).r 9#5 = x49 b := fun b => by rw [hS19]; exact pS18_9 b
  have pS19_10 : ∀ b, (S19 b).r 10#5 = zx (x52 b) := fun b => by rw [hS19]; exact pS18_10 b
  have pS19_11 : ∀ b, (S19 b).r 11#5 = zx (x37 b) := fun b => by rw [hS19]; exact pS18_11 b
  have pS19_12 : ∀ b, (S19 b).r 12#5 = zx (x43 b) := fun b => by rw [hS19]; exact pS18_12 b
  have pS19_13 : ∀ b, (S19 b).r 13#5 = zx (x46 b) := fun b => by rw [hS19]; exact pS18_13 b
  have pS19_14 : ∀ b, (S19 b).r 14#5 = x47 b := fun b => by rw [hS19]; exact pS18_14 b
  have pS19_15 : ∀ b, (S19 b).r 15#5 = zx (k3 b) := fun b => by rw [hS19]; exact pS18_15 b
  have pS19_16 : ∀ b, (S19 b).r 16#5 = zx (x42 b) := fun b => by rw [hS19]; exact pS18_16 b
  have pS19_17 : ∀ b, (S19 b).r 17#5 = zx (x39 b) := fun b => by rw [hS19]; exact pS18_17 b
  have pS19_18 : ∀ b, (S19 b).r 18#5 = zx (k0 b) := fun b => by rw [hS19]; exact pS18_18 b
  have pS19_19 : ∀ b, (S19 b).r 19#5 = X := fun b => by rw [hS19]; exact pS18_19 b
  have pS19_20 : ∀ b, (S19 b).r 20#5 = B := fun b => by rw [hS19]; exact pS18_20 b
  have kS19 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → (S19 b).r j = (V b).r j := fun b j hj => by
    rw [hS19]; exact kS18 b j hj
  have mS19 : ∀ b, (S19 b).m = M5 b := fun b => by rw [hS19]; rfl
  have sS19 : ∀ b, (S19 b).sp = T := fun b => by rw [hS19]; exact sS18 b
  have vS19 : ∀ b, (S19 b).v = (V b).v := fun b => by rw [hS19]; exact vS18 b
  -- the saved registers and the return
  have ST : ∀ b i, i < 32 → ¬ A (at_ T i) := fun b i hi ha => by
    rw [hA] at ha
    have tt := (hV b).tt
    have inT : InRange T 32 (at_ T i) := by
      show InRange T 32 (T + BitVec.ofNat 64 i)
      unfold InRange
      have := T.isLt
      rw [toNat_add_of_q809l T _ (by omega)]; omega
    rcases ha with ha | ha
    · obtain ⟨j, hj, e⟩ := inR_inv_q809l B _ bb 36 20 (by omega) ha
      rw [e] at inT
      exact (hV b).bT _ (by omega) inT
    · unfold InRange at ha
      have e : at_ T i = at_ X ((at_ T i).toNat - X.toNat) := by
        apply BitVec.eq_of_toNat_eq
        have := (at_ T i).isLt
        show _ = (X + BitVec.ofNat 64 _).toNat
        rw [toNat_add_of_q809l X _ (by omega)]; omega
      rw [e] at inT
      exact (hV b).xT _ (by omega) inT
  have sv : ∀ b (m : Memory), Wrote A (V b).m m → ∀ c, c + 8 ≤ 32 →
      m.read64 (at_ T c) = (V b).m.read64 (at_ T c) ∧ m.canRead (at_ T c) 8 = true := by
    intro b m w c hc
    refine ⟨read64_congr_q809l (P := fun x => ¬ A x) (fun x hx => w.rd x hx) _ (fun i hi => by
      rw [at_add_q809l]; exact ST b _ (by omega)), canRead_rw_q809l (w.rwN_q809l (fun i hi => ?_))⟩
    rw [at_add_q809l]
    have := (hV b).rwT (c + i) (by omega)
    rwa [at_add_q809l, Nat.zero_add] at this
  have ead8 : ∀ c : Nat, at_ T c + 8#64 = at_ T (c + 8) := fun c => at_add_q809l T c 8
  have az : at_ T 0 = T := BitVec.add_zero _
  refine kldpX_sp_q809l hR 0x10066b8#64 0x10066bc#64 0x56b8 20#5 19#5 16#64 (at_ T 16)
    g20 g19 (by decide +kernel) (fun b => by rw [mS19]; exact cdW b _ (wM5 b)) (hra _ (by decide))
    rfl rfl (fun b => by rw [sS19]; exact al) (fun b => by rw [sS19]; rfl)
    (fun b => by rw [mS19]; exact (sv b _ (wM5 b) 16 (by omega)).2)
    (fun b => by rw [mS19, ead8]; exact (sv b _ (wM5 b) 24 (by omega)).2)
    (fun b => by rw [mS19]; exact (sv b _ (wM5 b) 16 (by omega)).1.trans (hV b).s20)
    (fun b => by rw [mS19, ead8]; exact (sv b _ (wM5 b) 24 (by omega)).1.trans (hV b).s19) ?_
  refine kldpPost_q809l hR 0x10066bc#64 0x10066c0#64 0x56bc 29#5 30#5 32#64 T
    g29 (fun _ => ret) (by decide +kernel)
    (fun b => by rw [setR_m, setR_m, mS19]; exact cdW b _ (wM5 b)) (hra _ (by decide))
    rfl rfl al (fun b => by rw [setR_sp, setR_sp, sS19])
    (fun b => by
      rw [setR_m, setR_m, mS19, show T = at_ T 0 from az.symm]
      exact (sv b _ (wM5 b) 0 (by omega)).2)
    (fun b => by
      rw [setR_m, setR_m, mS19, show T + 8#64 = at_ T 8 from rfl]
      exact (sv b _ (wM5 b) 8 (by omega)).2)
    (fun b => by
      rw [setR_m, setR_m, mS19]
      exact ((sv b _ (wM5 b) 0 (by omega)).1.trans (hV b).s29 : _) |> fun h => by rwa [az] at h)
    (fun b => by
      rw [setR_m, setR_m, mS19, show T + 8#64 = at_ T 8 from rfl]
      exact (sv b _ (wM5 b) 8 (by omega)).1.trans (hV b).s30) ?_ (hspf := fun b _ => hTS b)
  obtain ⟨F, hF⟩ : ∃ W : Bool → Vw, W = fun b => setR (setR (setSp (setR (setR (S19 b)
      20#5 (g20 b)) 19#5 (g19 b)) (T + 32#64)) 29#5 (g29 b)) 30#5 ret := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (setR (setR (setSp (setR (setR (S19 b)
      20#5 (g20 b)) 19#5 (g19 b)) (T + 32#64)) 29#5 (g29 b)) 30#5 ret) 0x10066c0#64)
      = (fun b => mk (E b) (F b) 0x10066c0#64) from by funext b; rw [hF]]
  have Fm : ∀ b, (F b).m = M5 b := fun b => by rw [hF]; exact mS19 b
  refine kpure_q809l hR F 0x10066c0#64 ret 0x56c0 (.ret (.gpr 30#5)) (by decide +kernel)
    (fun b => by rw [Fm]; exact cdW b _ (wM5 b)) (hra _ (by decide))
    (fun b => (ex_ret_q809l (E b) (F b) _ 30#5 (by decide)).trans
      (congrArg (mk (E b) _) (show (F b).r 30#5 = ret by rw [hF]; rfl)))
    (cont F (fun b => ?_))
  have W := fin_words_q809l (h0 b) (h1 b) (h2 b) (h3 b) (h4 b) (k0 b) (k1 b) (k2 b) (k3 b)
    (x1 b) (x2 b) (x3 b) (x4 b) (x5 b) (x6 b) (x7 b) (x8 b) (x9 b) (x10 b) (x11 b) (x12 b) (x13 b) (x14 b) (x15 b) (x16 b) (x17 b) (x18 b) (x19 b) (x20 b) (x21 b) (x22 b) (x23 b) (x24 b) (x25 b) (x26 b) (x27 b) (x28 b) (x29 b) (x30 b) (x31 b) (x32 b) (x33 b) (x34 b) (x35 b) (x36 b) (x37 b) (x38 b) (x39 b) (x40 b) (x41 b) (x42 b) (x43 b) (x44 b) (x46 b) (x48 b) (x50 b) (x52 b) (x53 b) (x45 b) (x47 b) (x49 b) (x51 b) (C b)
    (e1 b) (e2 b) (e3 b) (e4 b) (e5 b) (e6 b) (e7 b) (e8 b) (e9 b) (e10 b) (e11 b) (e12 b) (e13 b) (e14 b) (e15 b) (e16 b) (e17 b) (e18 b) (e19 b) (e20 b) (e21 b) (e22 b) (e23 b) (e24 b) (e25 b) (e26 b) (e27 b) (e28 b) (e29 b) (e30 b) (e31 b) (e32 b) (e33 b) (e34 b) (e35 b) (e36 b) (e37 b) (e38 b) (e39 b) (e40 b) (e41 b) (e42 b) (e43 b) (e44 b) (e46 b) (e48 b) (e50 b)
    (by rw [eC]) (e45 b) (e47 b) (e49 b) (e51 b) (e52 b) (e53 b)
  have hb := (hV b).hb
  have n0 : (h0 b).toNat = (h b).l0 := by
    rw [eh0]; show (BitVec.ofNat 32 (h b).l0).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hb.b0; omega)]
  have n1 : (h1 b).toNat = (h b).l1 := by
    rw [eh1]; show (BitVec.ofNat 32 (h b).l1).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hb.b1; omega)]
  have n2 : (h2 b).toNat = (h b).l2 := by
    rw [eh2]; show (BitVec.ofNat 32 (h b).l2).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hb.b2; omega)]
  have n3 : (h3 b).toNat = (h b).l3 := by
    rw [eh3]; show (BitVec.ofNat 32 (h b).l3).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hb.b3; omega)]
  have n4 : (h4 b).toNat = (h b).l4 := by
    rw [eh4]; show (BitVec.ofNat 32 (h b).l4).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hb.b4; omega)]
  have W' := W (by rw [n0]; exact hb.b0) (by rw [n1]; exact hb.b1) (by rw [n2]; exact hb.b2)
    (by rw [n3]; exact hb.b3) (by rw [n4]; exact hb.b4)
  simp only [n0, n1, n2, n3, n4] at W'
  have N : (((h b).l0 + 2 ^ 26 * (h b).l1 + 2 ^ 52 * (h b).l2 + 2 ^ 78 * (h b).l3
      + 2 ^ 104 * (h b).l4) % (2 ^ 130 - 5)
      + ((k0 b).toNat + 2 ^ 32 * (k1 b).toNat + 2 ^ 64 * (k2 b).toNat + 2 ^ 96 * (k3 b).toNat))
      = tagNum (h b) (K0 b) (K1 b) (K2 b) (K3 b) := by rw [ek0, ek1, ek2, ek3]; rfl
  rw [N] at W'
  have of : ∀ (x : BitVec 32) (n : Nat), x.toNat = n → x = BitVec.ofNat 32 n := fun x n h => by
    rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have apX : ∀ i j : Nat, i + 4 ≤ j ∨ j + 4 ≤ i → i < 16 → j < 16 →
      Apart (at_ X i) 4 (at_ X j) 4 := fun i j h h1 h2 => ap_q809l X i 4 j 4 h (by omega) (by omega)
  have fm : (F b).m = M5 b := Fm b
  refine ⟨by rw [hF]; rfl, by rw [hF]; rfl, by rw [hF]; rfl, by rw [hF]; rfl, fun j hj h29 h30 => ?_,
    by rw [hF]; rfl, ?_, by rw [fm]; exact hA ▸ wM5 b, ?_, ?_, ?_, ?_⟩
  · have n20 : j ≠ 20#5 := fun e => by rw [e] at hj; simp at hj
    have n19 : j ≠ 19#5 := fun e => by rw [e] at hj; simp at hj
    rw [hF]
    simp only [setR_r, setSp_r, set, if_neg h30, if_neg h29, if_neg n19, if_neg n20]
    exact kS19 b j (by omega)
  · rw [hF]; exact vS19 b
  · rw [fm, hM5]
    simp only [mS18, show at_ X 8 + 4#64 = at_ X 12 from at_add_q809l X 8 4]
    rw [read32_write32_apart_q809l _ _ _ _ (apX 0 12 (by omega) (by omega) (by omega)),
      read32_write32_apart_q809l _ _ _ _ (apX 0 8 (by omega) (by omega) (by omega)), hM4]
    simp only [mS16, show at_ X 0 + 4#64 = at_ X 4 from at_add_q809l X 0 4]
    rw [read32_write32_apart_q809l _ _ _ _ (apX 0 4 (by omega) (by omega) (by omega)),
      read32_write32_same_q809l]
    exact of _ _ W'.1
  · rw [fm, hM5]
    simp only [mS18, show at_ X 8 + 4#64 = at_ X 12 from at_add_q809l X 8 4]
    rw [read32_write32_apart_q809l _ _ _ _ (apX 4 12 (by omega) (by omega) (by omega)),
      read32_write32_apart_q809l _ _ _ _ (apX 4 8 (by omega) (by omega) (by omega)), hM4]
    simp only [mS16, show at_ X 0 + 4#64 = at_ X 4 from at_add_q809l X 0 4]
    rw [read32_write32_same_q809l]
    exact of _ _ W'.2.1
  · rw [fm, hM5]
    simp only [mS18, show at_ X 8 + 4#64 = at_ X 12 from at_add_q809l X 8 4]
    rw [read32_write32_apart_q809l _ _ _ _ (apX 8 12 (by omega) (by omega) (by omega)),
      read32_write32_same_q809l]
    exact of _ _ W'.2.2.1
  · rw [fm, hM5]
    simp only [mS18, show at_ X 8 + 4#64 = at_ X 12 from at_add_q809l X 8 4]
    rw [read32_write32_same_q809l]
    exact of _ _ W'.2.2.2

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.finTail_q809l_oai := @Q772.Poly.finTail_q809l_oai
