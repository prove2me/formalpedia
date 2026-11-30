-- Prove2me | solution 1 for FourBlockIP350.Main.nfold_optimization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:41:28.817172+00:00
-- url     : https://prove2.me/submissions/bb44c58e-662d-4334-a33e-b1e3ceab4336

import Mathlib
import Definitions.hex_91.hex_5f.Def_FourBlockIP350_NF_Spec
import Definitions.hex_cd.hex_9b.Def_FourBlockIP350_NF_PParse
import Definitions.hex_28.hex_83.Def_FourBlockIP350_NF_PPoly
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_3f.hex_da.Thm_FourBlockIP350_NF_bestStep_exists
import Theorems.hex_c1.hex_a8.Thm_FourBlockIP350_NF_solve_correct
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Theorems.hex_0a.hex_15.Thm_FourBlockIP350_Main_Bridge_computablePair_of_poly
import Theorems.hex_f7.hex_ce.Thm_FourBlockIP350_Main_Bridge_intmul_fpt_of_poly
namespace FourBlockIP350.NF.FC
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic FourBlockIP350.Main
@[fun_prop] theorem nat_div_poly : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem nat_gcd_poly : Poly (fun x : ℕ × ℕ => Nat.gcd x.1 x.2) := ⟨PolyProgram.natGcd⟩
@[fun_prop] theorem nat_bits_poly : Poly (fun x : ℕ => x.bits) := ⟨PolyProgram.natAsList⟩
theorem enc_nat_length (n : ℕ) : (enc n).length = n.size := by
  show n.bits.length = n.size
  exact Nat.size_eq_bits_len n
theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
theorem size_le_of_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h
theorem size_succ_le (b : ℕ) : (b + 1).size ≤ b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self b
  omega
open QMCNumericRuntime in
def rd (xs : List Bool) : ℕ × List Bool :=
  (bitValue ((xs.drop (inputWidth xs + 1)).take (inputWidth xs)).reverse,
    xs.drop (inputWidth xs + 1 + inputWidth xs))
open QMCNumericRuntime in
@[fun_prop] theorem rd_poly : Poly rd := by
  unfold rd
  have hd : Poly (fun xs : List Bool => xs.drop (inputWidth xs + 1)) :=
    Poly.comp (f := fun x : List Bool × ℕ => x.1.drop x.2) parser_drop_poly
      (g := fun xs : List Bool => (xs, inputWidth xs + 1)) (by fun_prop)
  have ht : Poly (fun xs : List Bool =>
      (xs.drop (inputWidth xs + 1)).take (inputWidth xs)) :=
    Poly.comp parser_take_poly (Poly.pair hd inputWidth_poly)
  have hr : Poly (fun xs : List Bool =>
      ((xs.drop (inputWidth xs + 1)).take (inputWidth xs)).reverse) :=
    Poly.comp parser_reverse_poly ht
  exact Poly.pair (Poly.comp bitValue_poly hr)
    (Poly.comp (f := fun x : List Bool × ℕ => x.1.drop x.2) parser_drop_poly
      (g := fun xs : List Bool => (xs, inputWidth xs + 1 + inputWidth xs)) (by fun_prop))
open QMCNumericRuntime in
theorem bitValue_ofFn_testBit : ∀ (w a : ℕ),
    bitValue (List.ofFn fun i : Fin w => a.testBit i) = a % 2 ^ w := by
  intro w
  induction w with
  | zero => intro a; simp [bitValue, Nat.mod_one]
  | succ w ih =>
    intro a
    rw [List.ofFn_succ, bitValue]
    have h1 : (List.ofFn fun i : Fin w => a.testBit (i.succ : ℕ)) =
        List.ofFn fun i : Fin w => (a / 2).testBit i := by
      congr 1; funext i; simp [Fin.val_succ, Nat.testBit_succ]
    rw [h1, ih (a / 2)]
    simp only [Fin.val_zero, Nat.testBit_zero]
    rw [pow_succ, mul_comm (2 ^ w) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
theorem bin_reverse (w a : ℕ) :
    (IntMul.bin w a).reverse = List.ofFn fun i : Fin w => a.testBit i := by
  apply List.ext_getElem
  · simp [IntMul.bin]
  · intro i h1 h2
    simp only [IntMul.bin, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    simp at h1 h2
    omega
theorem rd_encNat (a : ℕ) (r : List Bool) : rd (encNat a ++ r) = (a, r) := by
  have he : encNat a ++ r = List.replicate a.size true ++ false :: (IntMul.bin a.size a ++ r) := by
    unfold encNat; simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  have hw : QMCNumericRuntime.inputWidth (encNat a ++ r) = a.size := by
    rw [he]; exact QMCNumericRuntime.inputWidth_prefix _ _
  unfold rd
  rw [hw]
  have hd : (encNat a ++ r).drop (a.size + 1) = IntMul.bin a.size a ++ r := by
    rw [he, show List.replicate a.size true ++ false :: (IntMul.bin a.size a ++ r) =
      (List.replicate a.size true ++ [false]) ++ (IntMul.bin a.size a ++ r) by simp]
    exact List.drop_left' (by simp)
  have hlen : (IntMul.bin a.size a).length = a.size := by simp [IntMul.bin]
  refine Prod.ext ?_ ?_
  · simp only
    rw [hd, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      bin_reverse, bitValue_ofFn_testBit]
    exact Nat.mod_eq_of_lt (Nat.lt_size_self a)
  · simp only
    rw [show a.size + 1 + a.size = (a.size + 1) + a.size by rfl, ← List.drop_drop, hd,
      List.drop_append_of_le_length (by omega)]
    simp [hlen]
theorem rd_encNat' (a : ℕ) : rd (encNat a) = (a, []) := by
  simpa using rd_encNat a []
def encN (P : ℕ) : List Bool := P.bits.map (fun _ => true) ++ false :: P.bits.reverse
@[fun_prop] theorem encN_poly : Poly encN := by
  unfold encN
  fun_prop
open QMCNumericRuntime in
theorem bitValue_inj : ∀ (l m : List Bool), l.length = m.length → bitValue l = bitValue m → l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: m, h, hv => by
    simp only [bitValue] at hv
    have hab : a = b := by
      have := congrArg (fun n => n % 2) hv
      cases a <;> cases b <;> simp [Bool.toNat] at this ⊢ <;> omega
    subst hab
    have : bitValue l = bitValue m := by cases a <;> simp [Bool.toNat] at hv <;> omega
    rw [bitValue_inj l m (by simpa using h) this]
theorem bits_eq_bin_reverse (P : ℕ) : P.bits = (IntMul.bin P.size P).reverse := by
  apply bitValue_inj
  · simp [IntMul.bin, Nat.size_eq_bits_len]
  · rw [QMCNumericRuntime.bitValue_bits, bin_reverse, bitValue_ofFn_testBit,
      Nat.mod_eq_of_lt (Nat.lt_size_self P)]
theorem encN_eq (P : ℕ) : encN P = encNat P := by
  unfold encN encNat
  have hs : P.bits.length = P.size := Nat.size_eq_bits_len P
  rw [bits_eq_bin_reverse P, List.reverse_reverse]
  have hm : (List.map (fun _ => true) (IntMul.bin P.size P).reverse) = List.replicate P.size true := by
    rw [List.map_const', List.length_reverse]; simp [IntMul.bin]
  rw [hm]
  simp
def rngL (e : ℕ) (p : List Unit) : List ℕ := (List.range p.length).filter (fun i => decide (i < e))
theorem rngL_eq {e : ℕ} {p : List Unit} (h : e ≤ p.length) : rngL e p = List.range e := by
  unfold rngL
  rw [show p.length = e + (p.length - e) by omega, List.range_add, List.filter_append]
  rw [List.filter_eq_self.2 (by intro a ha; simpa using ha)]
  rw [List.filter_eq_nil_iff.2 (by intro a ha; simp at ha ⊢; omega)]
  simp
@[fun_prop] theorem rngL_poly : Poly (fun x : ℕ × List Unit => rngL x.1 x.2) := by
  unfold rngL
  apply Poly.list_filter (f := fun (x : ℕ × List Unit) (i : ℕ) => decide (i < x.1))
    (as := fun x : ℕ × List Unit => List.range x.2.length)
  · fun_prop
  · exact Poly.comp (f := fun xs : List Unit => List.range xs.length)
      (g := fun x : ℕ × List Unit => x.2) Poly.list_indices Poly.snd
def powL (x : ℕ × ℕ × List Unit) : ℕ := (rngL x.2.1 x.2.2).foldl (fun acc _ => acc * x.1) 1
theorem foldl_mul_const (m : ℕ) : ∀ (l : List ℕ) (c : ℕ),
    l.foldl (fun acc _ => acc * m) c = c * m ^ l.length
  | [], c => by simp
  | _ :: l, c => by
    rw [List.foldl_cons, foldl_mul_const m l, List.length_cons, pow_succ]; ring
theorem powL_eq {m e : ℕ} {p : List Unit} (h : e ≤ p.length) : powL (m, e, p) = m ^ e := by
  unfold powL; simp only; rw [rngL_eq h, foldl_mul_const]; simp
@[fun_prop] theorem powL_poly : Poly powL := by
  unfold powL
  apply FptBridge.poly_foldl_grow (op := fun (x : ℕ × ℕ × List Unit) (acc : ℕ) (_ : ℕ) => acc * x.1)
    (xs := fun x => rngL x.2.1 x.2.2) (g0 := fun _ => 1)
  · fun_prop
  · exact Poly.comp rngL_poly (Poly.comp Poly.snd Poly.identity)
  · fun_prop
  · intro a g b
    show (enc (g * a.1)).length ≤ (enc g).length + 0 * _ + Polynomial.X.eval (enc a).length
    rw [enc_nat_length, enc_nat_length, Polynomial.eval_X, zero_mul, add_zero]
    have h1 := size_mul_le g a.1
    have h2 : a.1.size ≤ (enc a).length := by
      show a.1.size ≤ (encodePair enc enc a).length
      rw [encodePair_length, enc_nat_length]; omega
    omega
theorem padd {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp Poly.nat_add (Poly.pair hf hg)
theorem pmul {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp Poly.nat_mul (Poly.pair hf hg)
def g1L (x : (ℕ × ℕ) × List Unit) : ℕ :=
  (3 * x.1.1) * powL (2 * (3 * x.1.1) * (x.1.2 + 1) + 1, 3 * x.1.1, x.2)
def GrbL (x : (ℕ × ℕ) × List Unit) : ℕ :=
  powL (2 * (3 * x.1.1) * ((3 * x.1.1) * (x.1.2 + 1) * g1L x) + 1, 3 * x.1.1, x.2) * g1L x
def DpnL (x : (ℕ × ℕ) × List Unit) : ℕ :=
  powL (2 * ((x.1.2 + 1) + 1) * (GrbL x + 1) + 1, 3 * x.1.1 + 2, x.2)
def kapL (x : (ℕ × ℕ) × List Unit) : ℕ := (DpnL x).bits.length
def outL (C : ℕ) (x : (ℕ × ℕ) × List Unit) : ℕ := C * powL (2, C * kapL x, x.2)
theorem hk_poly : Poly (fun x : (ℕ × ℕ) × List Unit => x.1.1) :=
  Poly.comp (f := fun y : ℕ × ℕ => y.1) (g := fun x : (ℕ × ℕ) × List Unit => x.1) Poly.fst Poly.fst
theorem hd_poly : Poly (fun x : (ℕ × ℕ) × List Unit => x.1.2) :=
  Poly.comp (f := fun y : ℕ × ℕ => y.2) (g := fun x : (ℕ × ℕ) × List Unit => x.1) Poly.snd Poly.fst
theorem hp_poly : Poly (fun x : (ℕ × ℕ) × List Unit => x.2) := Poly.snd
theorem cst (c : ℕ) : Poly (fun _ : (ℕ × ℕ) × List Unit => c) := Automatic.Poly.const c
theorem hK_poly : Poly (fun x : (ℕ × ℕ) × List Unit => 3 * x.1.1) := pmul (cst 3) hk_poly
theorem hD1_poly : Poly (fun x : (ℕ × ℕ) × List Unit => x.1.2 + 1) := padd hd_poly (cst 1)
theorem g1L_poly : Poly g1L := by
  have hB : Poly (fun x : (ℕ × ℕ) × List Unit => 2 * (3 * x.1.1) * (x.1.2 + 1) + 1) :=
    padd (pmul (pmul (cst 2) hK_poly) hD1_poly) (cst 1)
  have hP := Poly.comp powL_poly (Poly.pair hB (Poly.pair hK_poly hp_poly))
  exact pmul hK_poly hP
theorem GrbL_poly : Poly GrbL := by
  have hB : Poly (fun x : (ℕ × ℕ) × List Unit =>
      2 * (3 * x.1.1) * ((3 * x.1.1) * (x.1.2 + 1) * g1L x) + 1) :=
    padd (pmul (pmul (cst 2) hK_poly) (pmul (pmul hK_poly hD1_poly) g1L_poly)) (cst 1)
  have hP := Poly.comp powL_poly (Poly.pair hB (Poly.pair hK_poly hp_poly))
  exact pmul hP g1L_poly
theorem DpnL_poly : Poly DpnL := by
  have hB : Poly (fun x : (ℕ × ℕ) × List Unit => 2 * ((x.1.2 + 1) + 1) * (GrbL x + 1) + 1) :=
    padd (pmul (pmul (cst 2) (padd hD1_poly (cst 1))) (padd GrbL_poly (cst 1))) (cst 1)
  have hP := Poly.comp powL_poly (Poly.pair hB (Poly.pair (padd hK_poly (cst 2)) hp_poly))
  exact hP
theorem kapL_poly : Poly kapL := by
  unfold kapL
  exact Poly.comp (f := fun l : List Bool => l.length) Poly.list_length
    (Poly.comp nat_bits_poly DpnL_poly)
theorem outL_poly (C : ℕ) : Poly (outL C) := by
  unfold outL
  exact pmul (cst C) (Poly.comp powL_poly (Poly.pair (cst 2) (Poly.pair (pmul (cst C) kapL_poly) hp_poly)))
def e1 (K Dl : ℕ) : ℕ := K * (2 * K * Dl + 2)
def eG (K Dl : ℕ) : ℕ := K * (2 * K * K * Dl + 2 + e1 K Dl) + e1 K Dl
def EE (K Dl : ℕ) : ℕ := (K + 2) * (2 * Dl + 4 + eG K Dl) + 1
theorem two_pow_ge (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le
theorem g1_le (K Dl : ℕ) : g1 K Dl ≤ 2 ^ e1 K Dl := by
  unfold g1 e1
  calc K * (2 * K * Dl + 1) ^ K ≤ 2 ^ K * (2 ^ (2 * K * Dl + 1)) ^ K :=
        Nat.mul_le_mul (two_pow_ge K) (Nat.pow_le_pow_left (two_pow_ge _) _)
    _ = 2 ^ (K * (2 * K * Dl + 2)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
theorem gb_le (K Dl : ℕ) : graverBound K Dl ≤ 2 ^ eG K Dl := by
  have h1 := g1_le K Dl
  unfold graverBound
  obtain ⟨g, hg⟩ : ∃ g, g = g1 K Dl := ⟨_, rfl⟩
  rw [← hg]; rw [← hg] at h1
  have hbase : 2 * K * (K * Dl * g) + 1 ≤ 2 ^ (2 * K * K * Dl + 2 + e1 K Dl) := by
    have a1 : 2 * K * (K * Dl * g) + 1 ≤ (2 * K * K * Dl + 1) * (g + 1) := by
      have : 2 * K * (K * Dl * g) = (2 * K * K * Dl) * g := by ring
      rw [this]; generalize 2 * K * K * Dl = A; nlinarith [Nat.zero_le A, Nat.zero_le g]
    have a2 : g + 1 ≤ 2 ^ (e1 K Dl + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := e1 K Dl); omega
    calc 2 * K * (K * Dl * g) + 1 ≤ (2 * K * K * Dl + 1) * (g + 1) := a1
      _ ≤ 2 ^ (2 * K * K * Dl + 1) * 2 ^ (e1 K Dl + 1) := Nat.mul_le_mul (two_pow_ge _) a2
      _ = 2 ^ (2 * K * K * Dl + 2 + e1 K Dl) := by rw [← pow_add]; congr 1; ring
  calc (2 * K * (K * Dl * g) + 1) ^ K * g
      ≤ (2 ^ (2 * K * K * Dl + 2 + e1 K Dl)) ^ K * 2 ^ e1 K Dl :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) h1
    _ = 2 ^ eG K Dl := by unfold eG; rw [← pow_mul, ← pow_add]; congr 1; ring
theorem dp_lt (K Dl : ℕ) : dpNeed K Dl (graverBound K Dl) < 2 ^ EE K Dl := by
  have h1 := gb_le K Dl
  unfold dpNeed
  obtain ⟨G, hG⟩ : ∃ G, G = graverBound K Dl := ⟨_, rfl⟩
  rw [← hG]; rw [← hG] at h1
  have hbase : 2 * (Dl + 1) * (G + 1) + 1 ≤ 2 ^ (2 * Dl + 4 + eG K Dl) := by
    have a1 : 2 * (Dl + 1) * (G + 1) + 1 ≤ (2 * Dl + 3) * (G + 1) := by nlinarith
    have a2 : G + 1 ≤ 2 ^ (eG K Dl + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := eG K Dl); omega
    calc 2 * (Dl + 1) * (G + 1) + 1 ≤ (2 * Dl + 3) * (G + 1) := a1
      _ ≤ 2 ^ (2 * Dl + 3) * 2 ^ (eG K Dl + 1) := Nat.mul_le_mul (two_pow_ge _) a2
      _ = 2 ^ (2 * Dl + 4 + eG K Dl) := by rw [← pow_add]; congr 1; ring
  calc (2 * (Dl + 1) * (G + 1) + 1) ^ (K + 2) ≤ (2 ^ (2 * Dl + 4 + eG K Dl)) ^ (K + 2) :=
        Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((K + 2) * (2 * Dl + 4 + eG K Dl)) := by rw [← pow_mul]; congr 1; ring
    _ < 2 ^ EE K Dl := by unfold EE; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
theorem kap_le (k Δ : ℕ) : kap k Δ ≤ EE (3 * k) (Δ + 1) := by
  unfold kap; rw [Nat.size_le]; exact dp_lt _ _
theorem K_le_EE (K Dl : ℕ) : K + 2 ≤ EE K Dl := by
  unfold EE; nlinarith
def kp (C k Δ : ℕ) : ℕ := (C + 1) * EE (3 * k) (Δ + 1)
theorem outL_eq (C k Δ : ℕ) :
    outL C ((k, Δ), List.replicate (2 ^ kp C k Δ) ()) = C * 2 ^ (C * kap k Δ) := by
  have hl : (List.replicate (2 ^ kp C k Δ) ()).length = 2 ^ kp C k Δ := List.length_replicate
  have hE := K_le_EE (3 * k) (Δ + 1)
  have hkp : EE (3 * k) (Δ + 1) ≤ kp C k Δ := by unfold kp; nlinarith
  have hpow := two_pow_ge (kp C k Δ)
  have hK : 3 * k + 2 ≤ 2 ^ kp C k Δ := by omega
  have hg : g1L ((k, Δ), List.replicate (2 ^ kp C k Δ) ()) = g1 (3 * k) (Δ + 1) := by
    unfold g1L g1; simp only; rw [powL_eq (by omega)]
  have hG : GrbL ((k, Δ), List.replicate (2 ^ kp C k Δ) ()) = graverBound (3 * k) (Δ + 1) := by
    unfold GrbL graverBound; simp only; rw [hg, powL_eq (by omega)]
  have hD : DpnL ((k, Δ), List.replicate (2 ^ kp C k Δ) ()) =
      dpNeed (3 * k) (Δ + 1) (graverBound (3 * k) (Δ + 1)) := by
    unfold DpnL dpNeed; simp only; rw [hG, powL_eq (by omega)]
  have hkap : kapL ((k, Δ), List.replicate (2 ^ kp C k Δ) ()) = kap k Δ := by
    unfold kapL kap; rw [hD, ← Nat.size_eq_bits_len]
  have hCk : C * kap k Δ ≤ 2 ^ kp C k Δ := by
    have := kap_le k Δ
    have : C * kap k Δ ≤ (C + 1) * EE (3 * k) (Δ + 1) :=
      Nat.mul_le_mul (by omega) this
    unfold kp at hpow ⊢; omega
  unfold outL; simp only; rw [hkap, powL_eq (by omega)]
def kf (C : ℕ) (w : List Bool) : ℕ := kp C (rd w).1 (rd (rd w).2).1
theorem r1_poly : Poly (fun w : List Bool => (rd w).1) :=
  Poly.comp (f := fun y : ℕ × List Bool => y.1) Poly.fst rd_poly
theorem r2_poly : Poly (fun w : List Bool => (rd (rd w).2).1) :=
  Poly.comp (f := fun y : ℕ × List Bool => y.1) Poly.fst
    (Poly.comp rd_poly (Poly.comp (f := fun y : ℕ × List Bool => y.2) Poly.snd rd_poly))
theorem kf_poly (C : ℕ) : Poly (kf C) := by
  let k := fun w : List Bool => (rd w).1
  let d := fun w : List Bool => (rd (rd w).2).1
  have hk : Poly k := r1_poly
  have hd : Poly d := r2_poly
  have c : ∀ n : ℕ, Poly (fun _ : List Bool => n) := fun n => Automatic.Poly.const n
  have hK : Poly (fun w => 3 * k w) := pmul (c 3) hk
  have hDl : Poly (fun w => d w + 1) := padd hd (c 1)
  have he1 : Poly (fun w => e1 (3 * k w) (d w + 1)) := by
    unfold e1; exact pmul hK (padd (pmul (pmul (c 2) hK) hDl) (c 2))
  have heG : Poly (fun w => eG (3 * k w) (d w + 1)) := by
    unfold eG
    exact padd (pmul hK (padd (padd (pmul (pmul (pmul (c 2) hK) hK) hDl) (c 2)) he1)) he1
  have hE : Poly (fun w => EE (3 * k w) (d w + 1)) := by
    unfold EE
    exact padd (pmul (padd hK (c 2)) (padd (padd (pmul (c 2) hDl) (c 4)) heG)) (c 1)
  unfold kf kp
  exact pmul (c (C + 1)) hE
def fF (C : ℕ) (x : List Bool × List Unit) : List Bool :=
  encN (outL C (((rd x.1).1, (rd (rd x.1).2).1), x.2))
theorem fF_poly (C : ℕ) : Poly (fF C) := by
  have a1 : Poly (fun x : List Bool × List Unit => (rd x.1).1) :=
    Poly.comp (f := fun w : List Bool => (rd w).1) r1_poly Poly.fst
  have a2 : Poly (fun x : List Bool × List Unit => (rd (rd x.1).2).1) :=
    Poly.comp (f := fun w : List Bool => (rd (rd w).2).1) r2_poly Poly.fst
  have h1 : Poly (fun x : List Bool × List Unit =>
      (((rd x.1).1, (rd (rd x.1).2).1), x.2)) := Poly.pair (Poly.pair a1 a2) Poly.snd
  unfold fF
  exact Poly.comp encN_poly (Poly.comp (outL_poly C) h1)
end FourBlockIP350.NF.FC
namespace FourBlockIP350.NF
open FourBlockIP350.Main FourBlockIP350.NF.FC
theorem f_computable' (C : ℕ) : ComputablePairFunction (fun k Δ => C * 2 ^ (C * kap k Δ)) := by
  apply FourBlockIP350.Main.Bridge.computablePair_of_poly (fun k Δ => C * 2 ^ (C * kap k Δ))
    (fun x => kp C x.1 x.2) (kf C) (kf_poly C)
  · intro a b
    unfold kf
    rw [rd_encNat, rd_encNat']
  · exact fF_poly C
  · intro a b
    unfold fF
    rw [rd_encNat, rd_encNat']
    simp only
    rw [outL_eq, encN_eq]
end FourBlockIP350.NF
namespace FourBlockIP350.NF
open FourBlockIP350.Main OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
theorem g1_mono {K K' Δ Δ' : ℕ} (hK : K ≤ K') (hΔ : Δ ≤ Δ') : g1 K Δ ≤ g1 K' Δ' := by
  unfold g1
  have h1 : 2 * K * Δ + 1 ≤ 2 * K' * Δ' + 1 := by gcongr
  calc K * (2 * K * Δ + 1) ^ K ≤ K' * (2 * K' * Δ' + 1) ^ K := by gcongr
    _ ≤ K' * (2 * K' * Δ' + 1) ^ K' := by
        gcongr
        omega
theorem graverBound_mono {K K' Δ Δ' : ℕ} (hK : K ≤ K') (hΔ : Δ ≤ Δ') :
    graverBound K Δ ≤ graverBound K' Δ' := by
  unfold graverBound
  have hg := g1_mono hK hΔ
  have h1 : 2 * K * (K * Δ * g1 K Δ) + 1 ≤ 2 * K' * (K' * Δ' * g1 K' Δ') + 1 := by gcongr
  calc (2 * K * (K * Δ * g1 K Δ) + 1) ^ K * g1 K Δ
      ≤ (2 * K' * (K' * Δ' * g1 K' Δ') + 1) ^ K * g1 K' Δ' := by gcongr
    _ ≤ (2 * K' * (K' * Δ' * g1 K' Δ') + 1) ^ K' * g1 K' Δ' := by
        gcongr
        omega
theorem dpNeed_mono {K K' Δ Δ' G G' : ℕ} (hK : K ≤ K') (hΔ : Δ ≤ Δ') (hG : G ≤ G') :
    dpNeed K Δ G ≤ dpNeed K' Δ' G' := by
  unfold dpNeed
  calc (2 * (Δ + 1) * (G + 1) + 1) ^ (K + 2) ≤ (2 * (Δ' + 1) * (G' + 1) + 1) ^ (K + 2) := by
        gcongr
    _ ≤ (2 * (Δ' + 1) * (G' + 1) + 1) ^ (K' + 2) := by
        gcongr
        omega
theorem kap_mono (k : ℕ) {Δ Δ' : ℕ} (h : Δ ≤ Δ') : kap k Δ ≤ kap k Δ' := by
  unfold kap
  apply Nat.size_le_size
  exact dpNeed_mono le_rfl (by omega) (graverBound_mono le_rfl (by omega))
theorem maxEntry_le {K n Δ : ℕ} (Q : NFold K n) (hQ : Q.Bounded Δ) : maxEntry Q ≤ Δ := by
  unfold maxEntry
  apply Finset.sup_le
  intro p _
  obtain ⟨h1, h2⟩ := hQ p.1 p.2.1 p.2.2
  apply max_le
  · zify; simpa using h1
  · zify; simpa using h2
abbrev PosInst := {x : Σ p : ℕ × ℕ, BoundedNFold p.1 p.2 // 0 < x.1.1 ∧ 0 < x.1.2}
theorem nfold_glue :
    ∃ P : IntMul.MultitapeTM, ∃ f : ℕ → ℕ → ℕ, ComputablePairFunction f ∧
    ∃ d : ℕ, ∀ k n Δ : ℕ, 0 < k → 0 < n → 0 < Δ →
      ∀ I : BoundedNFold k n, I.blocks.Bounded Δ →
      ∃ a : Answer (LocalCol k n), CorrectAnswer I.program a ∧
        a ≠ Answer.unbounded ∧
        ComputesWithin P (encNFold I) (encAnswer (localOrder k n) a)
          (f k Δ * (1 + (encNFold I).length)^d) := by
  obtain ⟨bs, hbsP, hbs⟩ := bestStep_exists
  obtain ⟨parse, hparseP, hparse⟩ := parse_exists'
  obtain ⟨kf, hkfP, hkf⟩ := kf_exists'
  have hfP : Automatic.Poly (fun x : List Bool × List Unit => nfoldAlgWith parse bs x) := by
    unfold nfoldAlgWith
    exact Poly.comp encAnsL_poly'
      (Poly.comp (POLY.solve_poly' bs hbsP)
        (Poly.pair (Poly.comp hparseP Poly.fst) Poly.snd))
  let ea : PosInst → List Bool := fun a => encNFold a.1.2
  let κ : PosInst → ℕ := fun a => kap a.1.1.1 (maxEntry a.1.2.blocks)
  obtain ⟨C, P, hP⟩ := Bridge.intmul_fpt_of_poly ea κ
    (fun a => nfoldAlgWith parse bs (ea a, List.replicate (2 ^ κ a) ())) kf hkfP
    (fun a => hkf a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2) _ hfP (fun _ => rfl)
  refine ⟨P, fun k Δ => C * 2 ^ (C * kap k Δ), f_computable' C, C, ?_⟩
  intro k n Δ hk hn _ I hI
  have hpad : dpNeed (3 * k) (maxEntry I.blocks + 1)
      (graverBound (3 * k) (maxEntry I.blocks + 1)) ≤
      (List.replicate (2 ^ kap k (maxEntry I.blocks)) ()).length := by
    rw [List.length_replicate]
    exact (Nat.lt_size_self _).le
  obtain ⟨a, ha, hne, henc⟩ := solve_correct bs hbs hk hn I _ hpad
  refine ⟨a, ha, hne, ?_⟩
  have h := hP ⟨⟨(k, n), I⟩, hk, hn⟩
  obtain ⟨t, ht, hrun⟩ := h
  refine ⟨t, le_trans ht ?_, ?_⟩
  · show C * 2 ^ (C * kap k (maxEntry I.blocks)) * ((encNFold I).length + 1) ^ C ≤
      C * 2 ^ (C * kap k Δ) * (1 + (encNFold I).length) ^ C
    rw [Nat.add_comm (encNFold I).length 1]
    gcongr
    · norm_num
    · exact kap_mono k (maxEntry_le I.blocks hI)
  · have : nfoldAlgWith parse bs (encNFold I, List.replicate (2 ^ kap k (maxEntry I.blocks)) ())
        = encAnswer (localOrder k n) a := by
      unfold nfoldAlgWith
      rw [hparse k n I hk hn]
      exact henc
    simpa [ea, κ, this] using hrun
end FourBlockIP350.NF

open FourBlockIP350.Main FourBlockIP350.NF in
theorem solution :
    ∃ P : IntMul.MultitapeTM, ∃ f : ℕ → ℕ → ℕ, ComputablePairFunction f ∧
    ∃ d : ℕ, ∀ k n Δ : ℕ, 0 < k → 0 < n → 0 < Δ →
      ∀ I : BoundedNFold k n, I.blocks.Bounded Δ →
      ∃ a : Answer (LocalCol k n), CorrectAnswer I.program a ∧
        a ≠ Answer.unbounded ∧
        ComputesWithin P (encNFold I) (encAnswer (localOrder k n) a)
          (f k Δ * (1 + (encNFold I).length)^d) := FourBlockIP350.NF.nfold_glue
