-- Prove2me | solution 1 for IOM.theorem_1_beta
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T21:11:19.424798+00:00
-- url     : https://prove2.me/submissions/1bd2e3fc-57bb-4fdf-8d94-57a7dd816006

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Theorems.hex_a2.hex_c2.Thm_IOM_caseB_prob_le
import Theorems.hex_17.hex_4c.Thm_IOM_eq_23
import Theorems.hex_2a.hex_28.Thm_IOM_eq_24
import Theorems.hex_be.hex_8b.Thm_IOM_eq_25
import Theorems.hex_47.hex_6e.Thm_IOM_corollary_2
import Theorems.hex_96.hex_03.Thm_IOM_alpha_values
import Theorems.hex_d7.hex_5b.Thm_IOM_caseB_count_eq_and_le
import Mathlib.Data.Set.Finite.List

set_option maxRecDepth 100000

namespace IOM.L2

open IOM

variable {α : Type*}

/-! ## chunks -/


/-! ## int, str, blocks -/

theorem foldl_int (l : Bits) (acc : ℕ) :
    l.foldl (fun acc b => 2 * acc + b.toNat) acc = acc * 2 ^ l.length + int l := by
  induction l generalizing acc with
  | nil => simp [int]
  | cons b t ih =>
    have h1 : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
      unfold int
      simp only [List.foldl_cons]
      rw [ih, ih]; simp
    rw [List.foldl_cons, ih, h1]; simp only [List.length_cons, pow_succ]
    have : 2 * acc * 2 ^ t.length = acc * (2 ^ t.length * 2) := by ring
    ring

theorem int_cons (b : Bool) (t : Bits) : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
  unfold int
  simp only [List.foldl_cons]
  rw [foldl_int]; simp [int]

theorem int_lt (l : Bits) : int l < 2 ^ l.length := by
  induction l with
  | nil => simp [int]
  | cons b t ih =>
    rw [int_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem int_testBit (l : Bits) : ∀ i (hi : i < l.length),
    (int l).testBit (l.length - 1 - i) = l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons b t ih =>
    intro i hi
    have hlt := int_lt t
    rw [int_cons, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    simp only [List.length_cons]
    cases i with
    | zero =>
      have : ¬ (t.length + 1 - 1 - 0 < t.length) := by omega
      rw [if_neg this]
      have : t.length + 1 - 1 - 0 - t.length = 0 := by omega
      rw [this]; cases b <;> simp
    | succ k =>
      have h1 : t.length + 1 - 1 - (k + 1) < t.length := by simp at hi; omega
      rw [if_pos h1]
      have := ih k (by simp at hi; omega)
      have e : t.length + 1 - 1 - (k + 1) = t.length - 1 - k := by omega
      have e' : t.length - (k + 1) = t.length - 1 - k := by omega
      simpa [e, e'] using this

theorem int_inj (a b : Bits) (hl : a.length = b.length) (h : int a = int b) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have e1 := int_testBit a i h1
  have e2 := int_testBit b i h2
  rw [← e1, ← e2, h, hl]

theorem length_str (ℓ a : ℕ) : (str ℓ a).length = ℓ := by simp [str]

theorem getElem_str (ℓ a i : ℕ) (hi : i < (str ℓ a).length) :
    (str ℓ a)[i] = a.testBit (ℓ - 1 - i) := by
  simp [str]

theorem int_str (ℓ a : ℕ) : int (str ℓ a) = a % 2 ^ ℓ := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < ℓ
  · have h1 : ℓ - 1 - k < (str ℓ a).length := by rw [length_str]; omega
    have := int_testBit (str ℓ a) (ℓ - 1 - k) h1
    rw [length_str, getElem_str] at this
    have e : ℓ - 1 - (ℓ - 1 - k) = k := by omega
    rw [e] at this
    rw [this]; simp [hk]
  · have := int_lt (str ℓ a)
    rw [length_str] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hk]

theorem length_toBits (x : Block) : x.toBits.length = 128 := by unfold Block.toBits; exact List.length_ofFn

theorem getElem_toBits (x : Block) (i : ℕ) (hi : i < x.toBits.length) :
    x.toBits[i] = x.getMsbD i := by
  change (List.ofFn fun i : Fin 128 => x.getMsbD i)[i]'hi = _
  exact List.getElem_ofFn ..

theorem int_toBits (x : Block) : int x.toBits = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 128
  · have h1 : 127 - k < x.toBits.length := by rw [length_toBits]; omega
    have := int_testBit x.toBits (127 - k) h1
    rw [length_toBits, getElem_toBits, BitVec.getMsbD_eq_getLsbD] at this
    have e : 128 - 1 - (127 - k) = k := by omega
    rw [e] at this
    rw [this]
    have h128 : 127 - k < 128 := by omega
    simp [h128]
    rfl
  · have := int_lt x.toBits
    rw [length_toBits] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem ofBits_toBits (x : Block) : Block.ofBits x.toBits = x := by
  unfold Block.ofBits
  rw [int_toBits]; simp

theorem toBits_ofBits (X : Bits) (hX : X.length = 128) : (Block.ofBits X).toBits = X := by
  apply int_inj _ _ (by rw [length_toBits, hX])
  rw [int_toBits]
  unfold Block.ofBits
  simp only [BitVec.toNat_ofNat]
  have := int_lt X
  rw [hX] at this
  exact Nat.mod_eq_of_lt this

theorem toBits_inj (x y : Block) (h : x.toBits = y.toBits) : x = y := by
  rw [← ofBits_toBits x, h, ofBits_toBits]

/-! ## inc -/

theorem msb_len (X : Bits) (hX : X.length = 128) : (msb 96 X).length = 96 := by
  simp [msb, hX]

theorem lsb_len (X : Bits) (hX : X.length = 128) : (lsb 32 X).length = 32 := by
  simp [lsb, hX]

theorem msb_lsb (X : Bits) (hX : X.length = 128) : msb 96 X ++ lsb 32 X = X := by
  unfold msb lsb
  rw [hX]
  exact List.take_append_drop 96 X

theorem str_int (y : Bits) (hy : y.length = 32) : str 32 (int y) = y := by
  apply int_inj _ _ (by rw [length_str, hy])
  rw [int_str]
  have := int_lt y
  rw [hy] at this
  exact Nat.mod_eq_of_lt this

theorem msb_append (A B : Bits) (hA : A.length = 96) : msb 96 (A ++ B) = A := by
  simp [msb, hA]

theorem lsb_append (A B : Bits) (hB : B.length = 32) (hA : A.length = 96) : lsb 32 (A ++ B) = B := by
  unfold lsb
  simp [hA, hB]

theorem inc_iterate (X : Block) (k : ℕ) :
    inc^[k] X = Block.ofBits (msb 96 X.toBits ++
      str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)) := by
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.add_zero]
    have := int_lt (lsb 32 X.toBits)
    rw [lsb_len _ (length_toBits X)] at this
    rw [Nat.mod_eq_of_lt this, str_int _ (lsb_len _ (length_toBits X)), msb_lsb _ (length_toBits X),
      ofBits_toBits]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold inc
    have hl : (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
      simp [hA, length_str]
    rw [toBits_ofBits _ hl, msb_append _ _ hA, lsb_append _ _ (length_str _ _) hA, int_str]
    congr 3
    omega

/-! ## the collision set -/

theorem inc_msb (X : Block) (k : ℕ) : msb 96 (inc^[k] X).toBits = msb 96 X.toBits := by
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  have hl : (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
    simp [hA, length_str]
  rw [inc_iterate, toBits_ofBits _ hl, msb_append _ _ hA]

theorem inc_lsb (X : Block) (k : ℕ) :
    int (lsb 32 (inc^[k] X).toBits) = (int (lsb 32 X.toBits) + k) % 2 ^ 32 := by
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  have hl : (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
    simp [hA, length_str]
  rw [inc_iterate, toBits_ofBits _ hl, lsb_append _ _ (length_str _ _) hA, int_str, Nat.mod_mod]

theorem inc_iter_inj (k : ℕ) : Function.Injective (inc^[k] : Block → Block) := by
  intro X Y h
  have h1 := inc_msb X k
  have h2 := inc_msb Y k
  have h3 := inc_lsb X k
  have h4 := inc_lsb Y k
  rw [h] at h1 h3
  have e1 : msb 96 X.toBits = msb 96 Y.toBits := by rw [← h1, h2]
  have a := int_lt (lsb 32 X.toBits)
  have b := int_lt (lsb 32 Y.toBits)
  rw [lsb_len _ (length_toBits X)] at a
  rw [lsb_len _ (length_toBits Y)] at b
  have e2 : int (lsb 32 X.toBits) = int (lsb 32 Y.toBits) := by
    have : (int (lsb 32 X.toBits) + k) % 2 ^ 32 = (int (lsb 32 Y.toBits) + k) % 2 ^ 32 := by
      rw [← h3, ← h4]
    have := Nat.ModEq.add_right_cancel' k this
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at this
  have e3 : lsb 32 X.toBits = lsb 32 Y.toBits :=
    int_inj _ _ (by rw [lsb_len _ (length_toBits X), lsb_len _ (length_toBits Y)]) e2
  apply toBits_inj
  rw [← msb_lsb _ (length_toBits X), ← msb_lsb _ (length_toBits Y), e1, e3]


end IOM.L2



namespace IOM.G0
open IOM

abbrev Q := Bits × Bits × Bits

noncomputable def D : ℕ → PMF (List Block)
  | 0 => PMF.pure []
  | n + 1 => randBlock.bind fun S => (D n).map (S :: ·)

noncomputable def cnt (L : Block) (x : Q) : List Block :=
  (List.range (blockLen 128 x.2.2 + 1)).map fun j => inc^[j] (initCounter L x.1)

noncomputable def rf (τ : ℕ) (L : Block) (x : Q) (Ss : List Block) : Bits × Bits :=
  let C := xorBits x.2.2 (msb x.2.2.length (((Ss.drop 1).map Block.toBits).flatten))
  (C, msb τ ((Ss.headD 0 ^^^ ghash L x.2.1 C).toBits))

theorem pure_eq {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem bind_eq {α β : Type} (x : PMF α) (f : α → PMF β) : (x >>= f : PMF β) = x.bind f := rfl

theorem K0 (Js : List Block) :
    ∀ st : List (Block × Block) × Bool × List Block,
    (Js.foldlM g0Step st).map (fun st => st.2.2) = (D Js.length).map (st.2.2 ++ ·) := by
  induction Js with
  | nil => intro st; simp [D, pure_eq, List.foldlM_nil, PMF.pure_map]
  | cons J Js ih =>
    intro st
    rw [List.foldlM_cons, bind_eq]
    unfold g0Step
    simp only [bind_eq, pure_eq, PMF.bind_bind, PMF.pure_bind, List.length_cons, D]
    rw [PMF.map_bind]; conv_rhs => rw [PMF.map_bind]
    refine congrArg (PMF.bind randBlock) (funext fun S => ?_)
    refine (ih _).trans ?_
    rw [PMF.map_comp]
    simp [Function.comp_def]

noncomputable def rep (τ : ℕ) (L : Block) (x : Q) : PMF (Bits × Bits) :=
  (D (blockLen 128 x.2.2 + 1)).map (rf τ L x)

theorem K1 {γ : Type} (τ : ℕ) (s : G0State) (x : Q) (f : Bits × Bits → List (List Block) → Block → PMF γ) :
    (g0Oracle τ s x).bind (fun rs => f rs.1 rs.2.counters rs.2.L) =
      (rep τ s.L x).bind (fun r => f r (s.counters ++ [cnt s.L x]) s.L) := by
  have hlen : ((List.range (blockLen 128 x.2.2 + 1)).map fun j => inc^[j] (initCounter s.L x.1)).length
      = blockLen 128 x.2.2 + 1 := by simp
  have h0 := K0 ((List.range (blockLen 128 x.2.2 + 1)).map fun j => inc^[j] (initCounter s.L x.1))
    (s.F, s.bad, [])
  rw [hlen] at h0
  unfold g0Oracle rep
  simp only [bind_eq, pure_eq, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_map]
  refine Eq.trans (PMF.bind_map _ (fun st : List (Block × Block) × Bool × List Block => st.2.2)
    (fun Ss => f (rf τ s.L x Ss) (s.counters ++ [cnt s.L x]) s.L)).symm ?_
  rw [h0, PMF.bind_map]
  rfl

theorem randBlock_xor (c : Block) : randBlock.map (· ^^^ c) = randBlock := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (b ^^^ c)]
  · have h1 : (b ^^^ c) ^^^ c = b := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [if_pos h1.symm]
    simp only [randBlock, PMF.uniformOfFintype_apply]
  · intro a ha
    have : b ≠ a ^^^ c := by
      intro h; apply ha
      rw [h]; simp [BitVec.xor_assoc]
    simp [this]

theorem shift_inv {β γ : Type} (Dm : PMF β) (δ : β → Block) (F : Block → β → γ) :
    randBlock.bind (fun S => Dm.map (fun b => F (S ^^^ δ b) b)) =
      randBlock.bind (fun S => Dm.map (fun b => F S b)) := by
  have e : ∀ G : Block → β → γ, randBlock.bind (fun S => Dm.map (fun b => G S b)) =
      Dm.bind (fun b => randBlock.map (fun S => G S b)) := by
    intro G
    exact PMF.bind_comm randBlock Dm _
  rw [e, e]
  refine congrArg (PMF.bind Dm) (funext fun b => ?_)
  have h := randBlock_xor (δ b)
  calc randBlock.map (fun S => F (S ^^^ δ b) b) = (randBlock.map (· ^^^ δ b)).map (fun S => F S b) := by
        rw [PMF.map_comp]; rfl
    _ = randBlock.map (fun S => F S b) := by rw [h]

theorem rep_eq (τ : ℕ) (L : Block) (x : Q) :
    rep τ L x = randBlock.bind fun S => (D (blockLen 128 x.2.2)).map (fun Ss => rf τ L x (S :: Ss)) := by
  unfold rep
  rw [D, PMF.map_bind]
  refine congrArg (PMF.bind randBlock) (funext fun S => ?_)
  rw [PMF.map_comp]
  rfl

def Cf (x : Q) (Ss : List Block) : Bits :=
  xorBits x.2.2 (msb x.2.2.length ((Ss.map Block.toBits).flatten))

noncomputable def δ (L L' : Block) (x : Q) (Ss : List Block) : Block :=
  ghash L x.2.1 (Cf x Ss) ^^^ ghash L' x.2.1 (Cf x Ss)

theorem rf_cons (τ : ℕ) (L : Block) (x : Q) (S : Block) (Ss : List Block) :
    rf τ L x (S :: Ss) = (Cf x Ss, msb τ ((S ^^^ ghash L x.2.1 (Cf x Ss)).toBits)) := by
  simp [rf, Cf]

theorem K2 (τ : ℕ) (L L' : Block) (x : Q) : rep τ L' x = rep τ L x := by
  rw [rep_eq, rep_eq]
  have key : ∀ S Ss, rf τ L' x (S :: Ss) = rf τ L x ((S ^^^ δ L L' x Ss) :: Ss) := by
    intro S Ss
    rw [rf_cons, rf_cons, δ]
    congr 3
    rw [BitVec.xor_assoc, BitVec.xor_assoc]
    generalize ghash L x.2.1 (Cf x Ss) = a
    generalize ghash L' x.2.1 (Cf x Ss) = b
    congr 1
    rw [BitVec.xor_comm b a, ← BitVec.xor_assoc a a b, BitVec.xor_self, BitVec.zero_xor]
  simp only [key]
  exact shift_inv (D (blockLen 128 x.2.2)) (δ L L' x) (fun S Ss => rf τ L x (S :: Ss))

noncomputable def rep0 (τ : ℕ) (x : Q) : PMF (Bits × Bits) := rep τ 0 x

noncomputable def runT (τ : ℕ) : PrivAdv → PMF (List (Q × (Bits × Bits)))
  | .ret _ => PMF.pure []
  | .query x k => (rep0 τ x).bind fun r => (runT τ (k r)).map ((x, r) :: ·)
  | .sample p k => p.bind fun i => runT τ (k i)

theorem K3 (τ : ℕ) (A : PrivAdv) : ∀ s : G0State,
    (A.runState (g0Oracle τ) s).map (fun z => z.2.counters) =
      (runT τ A).map (fun t => s.counters ++ t.map (fun p => cnt s.L p.1)) := by
  induction A with
  | ret b => intro s; simp [OracleAdv.runState, runT, PMF.pure_map]
  | query x k ih =>
    intro s
    rw [OracleAdv.runState, runT, PMF.map_bind, PMF.map_bind]
    have h1 := K1 τ s x (fun r c L => (runT τ (k r)).map (fun t => c ++ t.map (fun p => cnt L p.1)))
    simp only [ih] at h1 ⊢
    rw [h1, K2 τ 0 s.L x]
    refine congrArg (PMF.bind (rep0 τ x)) (funext fun r => ?_)
    rw [PMF.map_comp]
    refine congrArg (fun f => PMF.map f (runT τ (k r))) (funext fun t => ?_)
    simp [List.append_assoc]
  | sample p k ih =>
    intro s
    rw [OracleAdv.runState, runT, PMF.map_bind, PMF.map_bind]
    refine congrArg (PMF.bind p) (funext fun i => ?_)
    exact ih i s

theorem D_support (n : ℕ) : ∀ l ∈ (D n).support, l.length = n := by
  induction n with
  | zero => intro l hl; simp [D] at hl; simp [hl]
  | succ n ih =>
    intro l hl
    rw [D, PMF.mem_support_bind_iff] at hl
    obtain ⟨S, _, hS⟩ := hl
    rw [PMF.mem_support_map_iff] at hS
    obtain ⟨l', hl', rfl⟩ := hS
    simp [ih l' hl']

theorem length_xorBits (X Y : Bits) : (xorBits X Y).length = min X.length Y.length := by
  simp [xorBits]

theorem length_toBits (x : Block) : x.toBits.length = 128 := by
  unfold Block.toBits; exact List.length_ofFn

theorem len_le_blockLen (N : Bits) : N.length ≤ 128 * blockLen 128 N := by
  unfold blockLen
  have := Nat.le_ceil ((N.length : ℚ) / 128)
  have h2 : (N.length : ℚ) ≤ 128 * (⌈(N.length : ℚ) / 128⌉₊ : ℚ) := by
    rw [div_le_iff₀ (by norm_num)] at this; linarith
  exact_mod_cast h2

theorem length_flatten_toBits (Ss : List Block) : ((Ss.map Block.toBits).flatten).length = 128 * Ss.length := by
  induction Ss with
  | nil => simp
  | cons S Ss ih => simp [length_toBits, ih]; omega

theorem rep0_ok (τ : ℕ) (hτ : τ ≤ 128) (x : Q) : ∀ r ∈ (rep0 τ x).support, PrivReplyOk τ x r := by
  intro r hr
  unfold rep0 rep at hr
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨l, hl, rfl⟩ := hr
  have hlen := D_support _ l hl
  obtain ⟨S, Ss, rfl⟩ : ∃ S Ss, l = S :: Ss := by
    cases l with
    | nil => simp at hlen
    | cons S Ss => exact ⟨S, Ss, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
  rw [rf_cons]
  unfold PrivReplyOk
  constructor
  · simp only [Cf, length_xorBits, msb, List.length_take, length_flatten_toBits, hlen]
    have := len_le_blockLen x.2.2
    omega
  · simp only [msb, List.length_take, Block.toBits, List.length_ofFn]
    omega

theorem runT_support (τ : ℕ) (hτ : τ ≤ 128) (P : List (Q × (Bits × Bits)) → Prop) (A : PrivAdv) :
    ∀ h, A.AllPaths (PrivReplyOk τ) P h → ∀ t ∈ (runT τ A).support, P (h ++ t) := by
  induction A with
  | ret b =>
    intro h hA t ht
    simp [runT] at ht
    subst ht; simpa [OracleAdv.AllPaths] using hA
  | query x k ih =>
    intro h hA t ht
    rw [runT, PMF.mem_support_bind_iff] at ht
    obtain ⟨r, hr, ht⟩ := ht
    rw [PMF.mem_support_map_iff] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    have := ih r (h ++ [(x, r)]) (hA r (rep0_ok τ hτ x r hr)) t' ht'
    simpa using this
  | sample p k ih =>
    intro h hA t ht
    rw [runT, PMF.mem_support_bind_iff] at ht
    obtain ⟨i, hi, ht⟩ := ht
    exact ih i h (hA i hi) t ht

theorem bind_map_comm {α β γ : Type} (p : PMF α) (q : PMF β) (g : α → β → γ) :
    p.bind (fun a => q.map (fun b => g a b)) = q.bind (fun b => p.map (fun a => g a b)) :=
  PMF.bind_comm p q _

theorem card_block : Fintype.card Block = 2 ^ 128 := by
  have := FinEnum.card_bitVec 128
  rw [FinEnum.card_eq_fintypeCard] at this
  exact this

theorem unif_outer {α : Type} [Fintype α] [Nonempty α] (s : Set α) :
    (PMF.uniformOfFintype α).toOuterMeasure s = (s.ncard : ENNReal) / (Fintype.card α : ENNReal) := by
  classical
  have : Fintype s := Fintype.ofFinite s
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Set.ncard_eq_toFinset_card' s, Set.toFinset_card]

noncomputable def cntsOf (t : List (Q × (Bits × Bits))) (L : Block) : List (List Block) :=
  t.map (fun p => cnt L p.1)

theorem g0_event_le (τ : ℕ) (hτ : τ ≤ 128) (A : PrivAdv) (R : List (Q × (Bits × Bits)) → Prop)
    (hA : A.AllPaths (PrivReplyOk τ) R [])
    (E : G0State → Prop) (P : List (List Block) → Prop) (hE : ∀ s, E s → P s.counters)
    (b : ℝ) (hb0 : 0 ≤ b)
    (hb : ∀ t, R t → (({L : Block | P (t.map (fun p => cnt L p.1))}.ncard : ℝ) / 2 ^ 128) ≤ b) :
    prG0 τ A E ≤ b := by
  classical
  have h1 : (g0Run τ A).toOuterMeasure {z | E z.2} ≤ (g0Run τ A).toOuterMeasure {z | P z.2.counters} :=
    (g0Run τ A).toOuterMeasure.mono (fun z hz => hE _ hz)
  have h2 : (g0Run τ A).toOuterMeasure {z | P z.2.counters} ≤ ENNReal.ofReal b := by
    have e1 : (g0Run τ A).toOuterMeasure {z | P z.2.counters} =
        ((g0Run τ A).map (fun z => z.2.counters)).toOuterMeasure {c | P c} := by
      rw [PMF.toOuterMeasure_map_apply]; rfl
    have e2 : (g0Run τ A).map (fun z => z.2.counters) =
        (runT τ A).bind (fun t => randBlock.map (fun L => cntsOf t L)) := by
      unfold g0Run
      rw [PMF.map_bind]
      have : ∀ L : Block, (A.runState (g0Oracle τ) ⟨L, [(0, L)], false, []⟩).map (fun z => z.2.counters) =
          (runT τ A).map (fun t => cntsOf t L) := by
        intro L; rw [K3]; simp [cntsOf]
      simp only [this]
      exact bind_map_comm (g := fun L t => cntsOf t L) randBlock (runT τ A)
    rw [e1, e2, PMF.toOuterMeasure_bind_apply]
    calc ∑' t, (runT τ A) t * (randBlock.map (fun L => cntsOf t L)).toOuterMeasure {c | P c}
        ≤ ∑' t, (runT τ A) t * ENNReal.ofReal b := by
          refine ENNReal.tsum_le_tsum fun t => ?_
          by_cases ht : (runT τ A) t = 0
          · simp [ht]
          · gcongr
            have hsupp : t ∈ (runT τ A).support := by simpa [PMF.mem_support_iff] using ht
            have hR := runT_support τ hτ R A [] hA t hsupp
            rw [PMF.toOuterMeasure_map_apply]
            have e3 : (randBlock).toOuterMeasure ((fun L => cntsOf t L) ⁻¹' {c | P c}) =
                ({L : Block | P (cntsOf t L)}.ncard : ENNReal) / 2 ^ 128 := by
              unfold randBlock
              rw [unif_outer, card_block]
              simp only [Nat.cast_pow, Nat.cast_ofNat]
              rfl
            rw [e3]
            have hbt := hb t hR
            simp only [cntsOf] at hbt ⊢
            rw [ENNReal.le_ofReal_iff_toReal_le (by
              simp [ENNReal.div_eq_inv_mul]; exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by positivity)) (by simp)) hb0]
            simpa [ENNReal.toReal_div] using hbt
      _ = ENNReal.ofReal b := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  unfold prG0
  exact ENNReal.toReal_le_of_le_ofReal hb0 (h1.trans h2)

end IOM.G0

namespace IOM.G0
open IOM

theorem ncard_of_probL (P : Block → Prop) (n : ℕ) (h : probL P ≤ (n : ℝ) / 2 ^ 128) :
    {L : Block | P L}.ncard ≤ n := by
  unfold probL at h
  have h2 := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 128)).1 h
  exact_mod_cast h2

theorem blockLen_le (M : Bits) (h : M.length ≤ 128 * (2 ^ 32 - 2)) : blockLen 128 M ≤ 2 ^ 32 - 2 := by
  unfold blockLen
  apply Nat.ceil_le.2
  rw [div_le_iff₀ (by norm_num)]
  have : (M.length : ℚ) ≤ 128 * (2 ^ 32 - 2 : ℕ) := by exact_mod_cast (by omega : M.length ≤ 128 * (2 ^ 32 - 2))
  push_cast [Nat.cast_sub (by norm_num : 2 ≤ 2 ^ 32)] at this ⊢
  linarith

/-- The resources of a transcript, as in `PrivResources`. -/
def Res (q σ ℓN : ℕ) (h : List (Q × (Bits × Bits))) : Prop :=
  let qs := h.map Prod.fst
  qs.length ≤ q ∧ (qs.map fun x => blockLen 128 x.2.2).sum ≤ σ ∧
      (∀ x ∈ qs, blockLen 128 x.1 ≤ ℓN) ∧ (qs.map Prod.fst).Nodup ∧
      ∀ x ∈ qs, ValidEncInput x.1 x.2.1 x.2.2


theorem ncard_exists_range_le (n : ℕ) (f : ℕ → Block → Prop) (g : ℕ → ℕ)
    (h : ∀ i < n, {L : Block | f i L}.ncard ≤ g i) :
    {L : Block | ∃ i < n, f i L}.ncard ≤ ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : {L : Block | ∃ i < n + 1, f i L} = {L | ∃ i < n, f i L} ∪ {L | f n L} := by
      ext L; simp only [Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨i, hi, hf⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact Or.inl ⟨i, h, hf⟩
        · subst h; exact Or.inr hf
      · rintro (⟨i, hi, hf⟩ | hf)
        · exact ⟨i, by omega, hf⟩
        · exact ⟨n, by omega, hf⟩
    rw [e, Finset.sum_range_succ]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega)))

noncomputable def XX (qs : List Q) (i : ℕ) : Q := qs.getD i default

theorem getElem?_eq_XX (qs : List Q) (i : ℕ) (hi : i < qs.length) : qs[i]? = some (XX qs i) := by
  unfold XX
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl


/-- The resources of a transcript with the maximum plaintext length, as in `PrivResourcesMax`. -/
def ResM (q σ ℓN ℓM : ℕ) (h : List (Q × (Bits × Bits))) : Prop :=
  Res q σ ℓN h ∧ ∀ x ∈ h.map Prod.fst, blockLen 128 x.2.2 ≤ ℓM

theorem one_le_beta (rmax : ℕ) : 1 ≤ beta rmax := by
  have h := IOM.alpha_values.1
  unfold beta
  have : alpha 0 ≤ (Finset.range (rmax + 1)).sup alpha :=
    Finset.le_sup (f := alpha) (Finset.mem_range.2 (by omega))
  omega

theorem coll_of_eq (L : Block) (r : ℕ) (N₁ N₂ : Bits) (h₁ : N₁.length ≠ 96) (h₂ : N₂.length ≠ 96)
    (h : inc^[r] (initCounter L N₁) = initCounter L N₂) : Coll L r N₁ N₂ := by
  unfold initCounter at h
  rw [if_neg h₁, if_neg h₂] at h
  unfold Coll
  rw [h]
  exact BitVec.xor_self

theorem probL_mono (P Q : Block → Prop) (h : ∀ L, P L → Q L) : probL P ≤ probL Q := by
  unfold probL
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_le_ncard (fun L hL => h L hL) (Set.toFinite _)

/-- Case (B) with `β(r_max)` in place of `2^22` (§7.5). -/
theorem caseB_beta (N N' : Bits) (hne : N ≠ N') (hN : ValidNonce N) (hN' : ValidNonce N')
    (ℓN j j' rmax : ℕ) (hℓ : blockLen 128 N ≤ ℓN) (hℓ' : blockLen 128 N' ≤ ℓN)
    (hj : j ≤ 2 ^ 32 - 2) (hj' : j' ≤ 2 ^ 32 - 2) (hjr : j ≤ rmax) (hjr' : j' ≤ rmax) :
    probL (fun L => inc^[j] (initCounter L N) = inc^[j'] (initCounter L N')) ≤
      beta rmax * (ℓN + 1) / 2 ^ 128 := by
  have hb1 : (1 : ℝ) ≤ beta rmax := by exact_mod_cast one_le_beta rmax
  have hpos : (0 : ℝ) ≤ (ℓN : ℝ) + 1 := by positivity
  have hmono : ((ℓN : ℝ) + 1) / 2 ^ 128 ≤ beta rmax * (ℓN + 1) / 2 ^ 128 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have h4 := IOM.caseB_prob_le N N' hne hN hN' ℓN j j' hℓ hℓ' hj hj'
  by_cases a : N.length = 96 <;> by_cases b : N'.length = 96
  · have := h4.1 a b
    rw [this]; positivity
  · exact (h4.2.2.1 a b).trans hmono
  · exact (h4.2.1 a b).trans hmono
  · by_cases h : j' ≤ j
    · have key : ∀ L, inc^[j] (initCounter L N) = inc^[j'] (initCounter L N') → Coll L (j - j') N N' := by
        intro L hL
        apply coll_of_eq L _ N N' a b
        apply IOM.L2.inc_iter_inj j'
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le h]
        exact hL
      exact (probL_mono _ _ key).trans
        (IOM.corollary_2 rmax (j - j') (by omega) N N' ℓN hne hN hN' a b hℓ hℓ')
    · have key : ∀ L, inc^[j] (initCounter L N) = inc^[j'] (initCounter L N') → Coll L (j' - j) N' N := by
        intro L hL
        apply coll_of_eq L _ N' N b a
        apply IOM.L2.inc_iter_inj j
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega : j ≤ j')]
        exact hL.symm
      exact (probL_mono _ _ key).trans
        (IOM.corollary_2 rmax (j' - j) (by omega) N' N ℓN hne.symm hN' hN b a hℓ' hℓ)

theorem pair_count (c ℓN ℓM rmax : ℕ) (hc : c = beta rmax * (ℓN + 1)) (hMr : ℓM ≤ rmax) (x y : Q) (hne : x.1 ≠ y.1)
    (hx : ValidEncInput x.1 x.2.1 x.2.2) (hy : ValidEncInput y.1 y.2.1 y.2.2)
    (hℓx : blockLen 128 x.1 ≤ ℓN) (hℓy : blockLen 128 y.1 ≤ ℓN)
    (hmx : blockLen 128 x.2.2 ≤ ℓM) (hmy : blockLen 128 y.2.2 ≤ ℓM) :
    {L : Block | ∃ I ∈ cnt L x, I ∈ cnt L y}.ncard ≤ (blockLen 128 x.2.2 + 1 + blockLen 128 y.2.2) * c := by
  have bx := blockLen_le x.2.2 hx.2.2
  have by' := blockLen_le y.2.2 hy.2.2
  have e : {L : Block | ∃ I ∈ cnt L x, I ∈ cnt L y} ⊆
      {L : Block | ∃ d < blockLen 128 x.2.2 + 1, inc^[d] (initCounter L x.1) = initCounter L y.1} ∪
      {L : Block | ∃ d < blockLen 128 y.2.2, initCounter L x.1 = inc^[d + 1] (initCounter L y.1)} := by
    intro L ⟨I, hI, hI'⟩
    simp only [cnt, List.mem_map, List.mem_range] at hI hI'
    obtain ⟨j, hj, rfl⟩ := hI
    obtain ⟨j', hj', hjj⟩ := hI'
    by_cases h : j' ≤ j
    · left
      refine ⟨j - j', by omega, ?_⟩
      apply IOM.L2.inc_iter_inj j'
      rw [← Function.iterate_add_apply, Nat.add_comm, Nat.sub_add_cancel h]
      exact hjj.symm
    · right
      refine ⟨j' - j - 1, by omega, ?_⟩
      apply IOM.L2.inc_iter_inj j
      rw [← Function.iterate_add_apply, show j + (j' - j - 1 + 1) = j' by omega]
      exact hjj.symm
  have hfin1 : ({L : Block | ∃ d < blockLen 128 x.2.2 + 1, inc^[d] (initCounter L x.1) = initCounter L y.1} ∪
      {L : Block | ∃ d < blockLen 128 y.2.2, initCounter L x.1 = inc^[d + 1] (initCounter L y.1)}).Finite :=
    Set.toFinite _
  have hA : {L : Block | ∃ d < blockLen 128 x.2.2 + 1, inc^[d] (initCounter L x.1) = initCounter L y.1}.ncard
      ≤ (blockLen 128 x.2.2 + 1) * c := by
    refine (ncard_exists_range_le (blockLen 128 x.2.2 + 1) (fun d L => inc^[d] (initCounter L x.1) = initCounter L y.1)
      (fun _ => c) ?_).trans (by simp)
    intro d hd
    have h4 := caseB_beta x.1 y.1 hne hx.1 hy.1 ℓN d 0 rmax hℓx hℓy (by omega) (by omega) (by omega) (by omega)
    refine ncard_of_probL _ c ?_
    have hcc : ((c : ℕ) : ℝ) = (beta rmax : ℝ) * ((ℓN : ℝ) + 1) := by rw [hc]; push_cast; ring
    rw [hcc]
    exact h4
  have hB : {L : Block | ∃ d < blockLen 128 y.2.2, initCounter L x.1 = inc^[d + 1] (initCounter L y.1)}.ncard
      ≤ blockLen 128 y.2.2 * c := by
    refine (ncard_exists_range_le (blockLen 128 y.2.2) (fun d L => initCounter L x.1 = inc^[d + 1] (initCounter L y.1))
      (fun _ => c) ?_).trans (by simp)
    intro d hd
    have h4 := caseB_beta x.1 y.1 hne hx.1 hy.1 ℓN 0 (d + 1) rmax hℓx hℓy (by omega) (by omega) (by omega) (by omega)
    refine ncard_of_probL _ c ?_
    have hcc : ((c : ℕ) : ℝ) = (beta rmax : ℝ) * ((ℓN : ℝ) + 1) := by rw [hc]; push_cast; ring
    rw [hcc]
    exact h4
  calc _ ≤ _ := Set.ncard_le_ncard e hfin1
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ (blockLen 128 x.2.2 + 1) * c + blockLen 128 y.2.2 * c := Nat.add_le_add hA hB
    _ = _ := by ring


theorem fin_filter_sum (n : ℕ) (g : ℕ → ℕ) (i : Fin n) :
    ∑ i' : Fin n with i' < i, g i' = ∑ k ∈ Finset.range i, g k := by
  rw [Finset.sum_filter]
  have h := Fin.sum_univ_eq_sum_range (fun k => if k < (i : ℕ) then g k else 0) n
  have h2 : ∑ i' : Fin n, (if i' < i then g i' else 0) = ∑ i' : Fin n, (if (i' : ℕ) < (i : ℕ) then g i' else 0) := by
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : (j : ℕ) < i
    · rw [if_pos (Fin.lt_def.2 hj), if_pos hj]
    · rw [if_neg (fun h => hj (Fin.lt_def.1 h)), if_neg hj]
  rw [h2, h, ← Finset.sum_filter]
  congr 1
  ext k; simp only [Finset.mem_filter, Finset.mem_range]
  have := i.2; omega

theorem sum_map_range (f : Q → ℕ) (qs : List Q) :
    (qs.map f).sum = ∑ i ∈ Finset.range qs.length, f (XX qs i) := by
  induction qs with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]
    simp [XX, add_comm]

theorem countB (q σ ℓN ℓM rmax : ℕ) (hMr : ℓM ≤ rmax) (t : List (Q × (Bits × Bits))) (ht : ResM q σ ℓN ℓM t) :
    {L : Block | ∃ i i' : ℕ, i' < i ∧ ∃ Is ∈ (cntsOf t L)[i]?, ∃ Is' ∈ (cntsOf t L)[i']?,
      ∃ I ∈ Is, I ∈ Is'}.ncard ≤ beta rmax * (q - 1) * (σ + q) * (ℓN + 1) := by
  obtain ⟨⟨hq, hσ, hℓ, hnd, hv⟩, hM⟩ := ht
  set qs := t.map Prod.fst with hqs
  set n := qs.length with hn
  set c := beta rmax * (ℓN + 1) with hc
  set m : ℕ → ℕ := fun i => blockLen 128 (XX qs i).2.2 with hm
  have hcnt : cntsOf t = fun L => qs.map (cnt L) := by
    funext L; simp [cntsOf, qs, List.map_map, Function.comp_def]
  have e : {L : Block | ∃ i i' : ℕ, i' < i ∧ ∃ Is ∈ (cntsOf t L)[i]?, ∃ Is' ∈ (cntsOf t L)[i']?,
      ∃ I ∈ Is, I ∈ Is'} ⊆ {L : Block | ∃ i < n, ∃ i' < i, ∃ I ∈ cnt L (XX qs i), I ∈ cnt L (XX qs i')} := by
    intro L ⟨i, i', hlt, Is, hIs, Is', hIs', I, hI, hI'⟩
    rw [hcnt] at hIs hIs'
    have key : ∀ (k : ℕ) (Js : List Block), Js ∈ (qs.map (cnt L))[k]? →
        k < n ∧ Js = cnt L (XX qs k) := by
      intro k Js hJ
      have hJ' : (qs.map (cnt L))[k]? = some Js := hJ
      rw [List.getElem?_map] at hJ'
      obtain ⟨x, hx, hxJ⟩ := Option.map_eq_some_iff.1 hJ'
      have hk : k < n := (List.getElem?_eq_some_iff.1 hx).1
      refine ⟨hk, ?_⟩
      rw [getElem?_eq_XX qs k hk] at hx
      rw [← hxJ, Option.some.inj hx]
    obtain ⟨hi, rfl⟩ := key i Is hIs
    obtain ⟨hi', rfl⟩ := key i' Is' hIs'
    exact ⟨i, hi, i', hlt, I, hI, hI'⟩
  have hXX : ∀ k (hk : k < n), XX qs k = qs[k] := by
    intro k hk
    have := getElem?_eq_XX qs k hk
    rw [List.getElem?_eq_getElem hk] at this
    exact (Option.some.inj this).symm
  have hpair : ∀ i < n, ∀ i' < i,
      {L : Block | ∃ I ∈ cnt L (XX qs i), I ∈ cnt L (XX qs i')}.ncard ≤ (m i + 1 + m i') * c := by
    intro i hi i' hi'
    have hne : (XX qs i).1 ≠ (XX qs i').1 := by
      have hp := List.pairwise_iff_getElem.1 hnd i' i (by simpa using (by omega : i' < n))
        (by simpa using hi) hi'
      rw [hXX i hi, hXX i' (by omega)]
      simpa using hp.symm
    refine pair_count c ℓN ℓM rmax hc hMr _ _ hne ?_ ?_ ?_ ?_ ?_ ?_
    · exact hv _ (by rw [hXX i hi]; exact List.getElem_mem _)
    · exact hv _ (by rw [hXX i' (by omega)]; exact List.getElem_mem _)
    · exact hℓ _ (by rw [hXX i hi]; exact List.getElem_mem _)
    · exact hℓ _ (by rw [hXX i' (by omega)]; exact List.getElem_mem _)
    · exact hM _ (by rw [hXX i hi]; exact List.getElem_mem _)
    · exact hM _ (by rw [hXX i' (by omega)]; exact List.getElem_mem _)
  have step1 : {L : Block | ∃ i < n, ∃ i' < i, ∃ I ∈ cnt L (XX qs i), I ∈ cnt L (XX qs i')}.ncard ≤
      ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range i, (m i + 1 + m i') * c := by
    refine ncard_exists_range_le n _ (fun i => ∑ i' ∈ Finset.range i, (m i + 1 + m i') * c) ?_
    intro i hi
    exact ncard_exists_range_le i (fun i' L => ∃ I ∈ cnt L (XX qs i), I ∈ cnt L (XX qs i'))
      (fun i' => (m i + 1 + m i') * c) (fun i' hi' => hpair i hi i' hi')
  have hcount := IOM.caseB_count_eq_and_le n (fun i : Fin n => m i)
  have h1 : ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range i, (m i + 1 + m i') ≤
      ∑ i ∈ Finset.range n, (∑ k ∈ Finset.range i, (m k + 1) + i * (m i + 1)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, add_comm]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun k _ => Nat.le_succ _) _
  have h2 : ∑ i ∈ Finset.range n, (∑ k ∈ Finset.range i, (m k + 1) + i * (m i + 1)) =
      ∑ i : Fin n, (∑ i' : Fin n with i' < i, ((fun i : Fin n => m i) i' + 1) + (i : ℕ) * ((fun i : Fin n => m i) i + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ Finset.range i, (m k + 1) + i * (m i + 1)) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fin_filter_sum n (fun k => m k + 1) i]
  have hSg : ∑ i : Fin n, (fun i : Fin n => m i) i ≤ σ := by
    have := Fin.sum_univ_eq_sum_range m n
    simp only at this ⊢
    rw [this, ← sum_map_range (fun x => blockLen 128 x.2.2) qs]
    exact hσ
  have h3 := hcount.2 σ hSg
  have h4 : ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range i, (m i + 1 + m i') ≤ (q - 1) * (σ + q) := by
    refine h1.trans ?_
    rw [h2, hcount.1]
    refine h3.trans ?_
    exact Nat.mul_le_mul (by omega) (by omega)
  calc _ ≤ _ := Set.ncard_le_ncard e (Set.toFinite _)
    _ ≤ _ := step1
    _ = c * ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range i, (m i + 1 + m i') := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ => ?_
        ring
    _ ≤ c * ((q - 1) * (σ + q)) := Nat.mul_le_mul_left _ h4
    _ = beta rmax * (q - 1) * (σ + q) * (ℓN + 1) := by rw [hc]; ring

end IOM.G0


namespace IOM.L2
open IOM

end IOM.L2

namespace IOM.G0I
open IOM IOM.L2

/-! ## foldlM of the counter loop -/

theorem fold_support (Is : List Block) : ∀ (F0 : List (Block × Block)) (b0 : Bool) (acc0 : List Block)
    (z : List (Block × Block) × Bool × List Block),
    z ∈ (Is.foldlM g0Step (F0, b0, acc0)).support →
      (∀ I, I ∈ z.1.map Prod.fst ↔ I ∈ F0.map Prod.fst ∨ I ∈ Is) ∧
      z.2.2.length = acc0.length + Is.length ∧
      (z.2.1 = true → b0 = true ∨ (∃ I ∈ Is, I ∈ F0.map Prod.fst) ∨ ¬ Is.Nodup) := by
  induction Is with
  | nil =>
    intro F0 b0 acc0 z hz
    have hz' : z ∈ (PMF.pure (F0, b0, acc0)).support := hz
    rw [PMF.support_pure, Set.mem_singleton_iff] at hz'
    subst hz'

    simp
  | cons I tl ih =>
    intro F0 b0 acc0 z hz
    rw [List.foldlM_cons] at hz
    have hz' : z ∈ ((g0Step (F0, b0, acc0) I).bind fun st => tl.foldlM g0Step st).support := hz
    rw [PMF.mem_support_bind_iff] at hz'
    obtain ⟨st, hst, hz⟩ := hz'
    simp only [g0Step, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hst
    obtain ⟨S, -, rfl⟩ := hst
    obtain ⟨ha, hb, hc⟩ := ih _ _ _ z hz
    refine ⟨?_, ?_, ?_⟩
    · intro J
      rw [ha]
      simp only [List.map_cons, List.mem_cons]
      tauto
    · rw [hb]; simp; omega
    · intro hbad
      rcases hc hbad with h | ⟨J, hJ, hJF⟩ | hnd
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨I, List.mem_cons_self, h⟩)
      · simp only [List.map_cons, List.mem_cons] at hJF
        rcases hJF with rfl | hJF
        · exact Or.inr (Or.inr (fun hnd => (List.nodup_cons.1 hnd).1 hJ))
        · exact Or.inr (Or.inl ⟨J, List.mem_cons_of_mem _ hJ, hJF⟩)
      · exact Or.inr (Or.inr (fun h => hnd (List.nodup_cons.1 h).2))

end IOM.G0I

namespace IOM.G0I
open IOM IOM.L2

theorem blockLen_mul (x : Bits) : x.length ≤ 128 * blockLen 128 x := by
  unfold blockLen
  have h := Nat.le_ceil ((x.length : ℚ) / 128)
  have h2 : (x.length : ℚ) ≤ 128 * (⌈(x.length : ℚ) / 128⌉₊ : ℚ) := by
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 128)
    rwa [mul_div_cancel₀ _ (by norm_num : (128:ℚ) ≠ 0)] at this
  exact_mod_cast h2

theorem flatten_len (l : List Block) : ((l.map Block.toBits).flatten).length = 128 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_toBits, ih, List.length_cons]; ring

noncomputable def Cn (L : Block) (x : Bits × Bits × Bits) : List Block :=
  (List.range (blockLen 128 x.2.2 + 1)).map fun j => inc^[j] (initCounter L x.1)

def BadWit (cs : List (List Block)) : Prop :=
  (∃ Is ∈ cs, (0 : Block) ∈ Is ∨ ¬ Is.Nodup) ∨
  ∃ i i' : ℕ, i' < i ∧ ∃ Is ∈ cs[i]?, ∃ Is' ∈ cs[i']?, ∃ I ∈ Is, I ∈ Is'

structure Inv (L : Block) (qs : List (Bits × Bits × Bits)) (s : G0State) : Prop where
  hL : s.L = L
  hc : s.counters = qs.map (Cn L)
  hF : ∀ I, I ∈ s.F.map Prod.fst ↔ I = 0 ∨ I ∈ s.counters.flatten
  hb : s.bad = true → BadWit s.counters

theorem badWit_append (cs : List (List Block)) (Is : List Block) (h : BadWit cs) : BadWit (cs ++ [Is]) := by
  rcases h with ⟨J, hJ, h⟩ | ⟨i, i', hlt, J, hJ, J', hJ', I, hI, hI'⟩
  · exact Or.inl ⟨J, List.mem_append_left _ hJ, h⟩
  · right
    have hi : i < cs.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hJ
      simp at hJ
    refine ⟨i, i', hlt, J, ?_, J', ?_, I, hI, hI'⟩
    · rw [List.getElem?_append_left hi]; exact hJ
    · rw [List.getElem?_append_left (by omega)]; exact hJ'

theorem step_inv (τ : ℕ) (hτ : τ ≤ 128) (L : Block) (qs : List (Bits × Bits × Bits)) (s : G0State)
    (hs : Inv L qs s) (x : Bits × Bits × Bits) (z : (Bits × Bits) × G0State)
    (hz : z ∈ (g0Oracle τ s x).support) : PrivReplyOk τ x z.1 ∧ Inv L (qs ++ [x]) z.2 := by
  obtain ⟨hL, hc, hF, hb⟩ := hs
  unfold g0Oracle at hz
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨st, hst, rfl⟩ := hz
  have hIs : ((List.range (blockLen 128 x.2.2 + 1)).map fun j => inc^[j] (initCounter s.L x.1)) = Cn L x := by
    rw [hL]; rfl
  simp only [hIs] at hst ⊢
  have hfold := fold_support _ _ _ _ _ hst
  obtain ⟨ha, hlen, hbad⟩ := hfold
  have hlenC : (Cn L x).length = blockLen 128 x.2.2 + 1 := by simp [Cn]
  refine ⟨?_, ?_⟩
  · unfold PrivReplyOk
    constructor
    · simp only [xorBits, List.length_zipWith, msb, List.length_take, flatten_len, List.length_drop]
      have := blockLen_mul x.2.2
      rw [hlen, hlenC]
      simp only [List.length_nil, zero_add]
      omega
    · simp only [msb, List.length_take, length_toBits]
      omega
  · refine ⟨hL, ?_, ?_, ?_⟩
    · simp only [hc, List.map_append, List.map_cons, List.map_nil]
    · intro I
      rw [ha, hF, List.flatten_append, List.mem_append, List.flatten_singleton]
      simp only [or_assoc]
    · intro hbd
      rcases hbad hbd with h | ⟨I, hI, hIF⟩ | hnd
      · exact badWit_append _ _ (hb h)
      · rw [hF] at hIF
        rcases hIF with rfl | hIF
        · exact Or.inl ⟨Cn L x, by simp, Or.inl hI⟩
        · rw [List.mem_flatten] at hIF
          obtain ⟨J', hJ', hIJ'⟩ := hIF
          right
          obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hJ'
          refine ⟨s.counters.length, i', hi', Cn L x, ?_, _, ?_, I, hI, hIJ'⟩
          · simp
          · rw [List.getElem?_append_left hi']; simp
      · exact Or.inl ⟨Cn L x, by simp, Or.inr hnd⟩

end IOM.G0I

namespace IOM.G0I
open IOM IOM.L2

theorem run_inv (τ : ℕ) (hτ : τ ≤ 128) (L : Block)
    (P : List ((Bits × Bits × Bits) × (Bits × Bits)) → Prop) :
    ∀ (A : PrivAdv) (h : List ((Bits × Bits × Bits) × (Bits × Bits))) (s : G0State),
      A.AllPaths (PrivReplyOk τ) P h → Inv L (h.map Prod.fst) s →
      ∀ z ∈ (A.runState (g0Oracle τ) s).support, ∃ h', P h' ∧ Inv L (h'.map Prod.fst) z.2 := by
  intro A
  induction A with
  | ret b =>
    intro h s hh hs z hz
    simp only [OracleAdv.runState, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨h, hh, hs⟩
  | query x k ih =>
    intro h s hh hs z hz
    simp only [OracleAdv.runState, PMF.mem_support_bind_iff] at hz
    obtain ⟨rs, hrs, hz⟩ := hz
    obtain ⟨hok, hinv⟩ := step_inv τ hτ L _ s hs x rs hrs
    exact ih rs.1 (h ++ [(x, rs.1)]) rs.2 (hh rs.1 hok) (by simpa using hinv) z hz
  | sample p k ih =>
    intro h s hh hs z hz
    simp only [OracleAdv.runState, PMF.mem_support_bind_iff] at hz
    obtain ⟨i, hi, hz⟩ := hz
    exact ih i h s (hh i hi) hs z hz

theorem g0Run_inv (τ : ℕ) (hτ : τ ≤ 128)
    (P : List ((Bits × Bits × Bits) × (Bits × Bits)) → Prop) (A : PrivAdv)
    (hA : A.AllPaths (PrivReplyOk τ) P []) :
    ∀ z ∈ (g0Run τ A).support, ∃ L h', P h' ∧ Inv L (h'.map Prod.fst) z.2 := by
  intro z hz
  unfold g0Run at hz
  rw [PMF.mem_support_bind_iff] at hz
  obtain ⟨L, -, hz⟩ := hz
  have h0 : Inv L [] (⟨L, [(0, L)], false, []⟩ : G0State) :=
    ⟨rfl, rfl, by intro I; simp, by intro h; simp at h⟩
  obtain ⟨h', hP, hI⟩ := run_inv τ hτ L P A [] _ hA (by simpa using h0) z hz
  exact ⟨L, h', hP, hI⟩

end IOM.G0I

namespace IOM.G0I
open IOM IOM.L2

theorem blockLen_le_of (x : Bits) (k : ℕ) (h : x.length ≤ 128 * k) : blockLen 128 x ≤ k := by
  unfold blockLen
  apply Nat.ceil_le.2
  rw [div_le_iff₀ (by norm_num)]
  have : (x.length : ℚ) ≤ ((128 * k : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at this
  simp only [Nat.cast_ofNat]
  linarith

theorem inc_iter_eq (X : Block) (j j' : ℕ) (h : inc^[j] X = inc^[j'] X) : j % 2 ^ 32 = j' % 2 ^ 32 := by
  rw [inc_iterate, inc_iterate] at h
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  have hl : ∀ k, (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
    intro k; simp [hA, length_str]
  have h2 := congrArg Block.toBits h
  rw [toBits_ofBits _ (hl j), toBits_ofBits _ (hl j')] at h2
  have h3 := List.append_cancel_left h2
  have h4 := congrArg int h3
  rw [int_str, int_str, Nat.mod_mod, Nat.mod_mod] at h4
  exact Nat.ModEq.add_left_cancel' (int (lsb 32 X.toBits)) h4

theorem blockLen_valid (x : Bits × Bits × Bits) (hx : ValidEncInput x.1 x.2.1 x.2.2) :
    blockLen 128 x.2.2 ≤ 2 ^ 32 - 2 := by
  apply blockLen_le_of
  exact hx.2.2

theorem Cn_nodup (L : Block) (x : Bits × Bits × Bits) (hx : ValidEncInput x.1 x.2.1 x.2.2) :
    (Cn L x).Nodup := by
  unfold Cn
  have hb := blockLen_valid x hx
  apply List.Nodup.map_on
  · intro a ha b hb' hab
    have := inc_iter_eq _ _ _ hab
    rw [List.mem_range] at ha hb'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  · exact List.nodup_range

theorem bad_imp (L : Block) (qs : List (Bits × Bits × Bits)) (s : G0State) (hs : Inv L qs s)
    (hv : ∀ x ∈ qs, ValidEncInput x.1 x.2.1 x.2.2) (hb : s.bad = true) :
    qs ≠ [] ∧ (s.CaseA ∨ s.CaseB) := by
  have hw := hs.hb hb
  rw [hs.hc] at hw
  rcases hw with ⟨Is, hIs, h⟩ | hB
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hIs
    refine ⟨by rintro rfl; simp at hIs, ?_⟩
    rcases h with h0 | hnd
    · left; exact ⟨Cn L x, by rw [hs.hc]; exact hIs, h0⟩
    · exact absurd (Cn_nodup L x (hv x hx)) hnd
  · obtain ⟨i, i', hlt, Is, hIs, Is', hIs', I, hI, hI'⟩ := hB
    refine ⟨?_, Or.inr ?_⟩
    · rintro rfl; simp at hIs
    · exact ⟨i, i', hlt, Is, by rw [hs.hc]; exact hIs, Is', by rw [hs.hc]; exact hIs', I, hI, hI'⟩

/-! ## 96-bit nonces -/

end IOM.G0I

namespace IOM.G0I
open IOM IOM.L2

theorem AllPaths_and {Q R : Type} (ok : Q → R → Prop) (P1 P2 : List (Q × R) → Prop) :
    ∀ (A : OracleAdv Q R) h, A.AllPaths ok P1 h → A.AllPaths ok P2 h → A.AllPaths ok (fun h => P1 h ∧ P2 h) h := by
  intro A
  induction A with
  | ret b => intro h h1 h2; exact ⟨h1, h2⟩
  | query x k ih => intro h h1 h2 r hr; exact ih r _ (h1 r hr) (h2 r hr)
  | sample p k ih => intro h h1 h2 i hi; exact ih i _ (h1 i hi) (h2 i hi)

theorem pm_le_one {α : Type} (μ : PMF α) (S : Set α) : μ.toOuterMeasure S ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc ∑' x, S.indicator μ x ≤ ∑' x, μ x := ENNReal.tsum_le_tsum (fun x => Set.indicator_le_self _ _ x)
    _ = 1 := μ.tsum_coe

theorem toReal_union {α : Type} (μ : PMF α) (S T U : Set α) (h : U ∩ μ.support ⊆ S ∪ T) :
    (μ.toOuterMeasure U).toReal ≤ (μ.toOuterMeasure S).toReal + (μ.toOuterMeasure T).toReal := by
  have h1 := PMF.toOuterMeasure_mono μ h
  have h2 := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) S T
  have hS : μ.toOuterMeasure S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pm_le_one μ S)
  have hT : μ.toOuterMeasure T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pm_le_one μ T)
  rw [← ENNReal.toReal_add hS hT]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hS, hT⟩) (h1.trans h2)

theorem pr_zero {α : Type} (μ : PMF α) (U : Set α) (h : U ∩ μ.support ⊆ ∅) :
    (μ.toOuterMeasure U).toReal = 0 := by
  have := PMF.toOuterMeasure_mono μ h
  rw [MeasureTheory.measure_empty, nonpos_iff_eq_zero] at this
  rw [this]; rfl

theorem pr_bad_split (τ : ℕ) (hτ : τ ≤ 128) (q σ ℓN : ℕ) (A : PrivAdv) (hA : PrivResources τ q σ ℓN A) :
    prG0 τ A (fun s => s.bad = true) ≤
      prG0 τ A (fun s => s.bad = true ∧ s.CaseA) + prG0 τ A (fun s => s.bad = true ∧ s.CaseB) := by
  unfold prG0
  apply toReal_union
  intro z ⟨hb, hz⟩
  obtain ⟨L, h', hP, hI⟩ := g0Run_inv τ hτ _ A hA z hz
  have := (bad_imp L _ z.2 hI hP.2.2.2.2 hb).2
  rcases this with h | h
  · exact Or.inl ⟨hb, h⟩
  · exact Or.inr ⟨hb, h⟩

theorem pr_bad_zero_of_q0 (τ : ℕ) (hτ : τ ≤ 128) (σ ℓN : ℕ) (A : PrivAdv) (hA : PrivResources τ 0 σ ℓN A) :
    prG0 τ A (fun s => s.bad = true) = 0 := by
  unfold prG0
  apply pr_zero
  intro z ⟨hb, hz⟩
  obtain ⟨L, h', hP, hI⟩ := g0Run_inv τ hτ _ A hA z hz
  have h1 := (bad_imp L _ z.2 hI hP.2.2.2.2 hb).1
  have h2 := hP.1
  exfalso
  apply h1
  have : (h'.map Prod.fst).length = 0 := by omega
  exact List.length_eq_zero_iff.1 this

end IOM.G0I

theorem eq_26_beta_dev (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN ℓM rmax : ℕ) (A : IOM.PrivAdv)
    (hA : IOM.PrivResourcesMax τ q σ ℓN ℓM A) (hM : ℓM ≤ rmax) :
    IOM.prG0 τ A (fun s => s.bad = true ∧ s.CaseB) ≤
      IOM.beta rmax * ((q - 1 : ℕ) : ℝ) * (σ + q) * (ℓN + 1) / 2 ^ 128 := by
  have hA' : A.AllPaths (IOM.PrivReplyOk τ) (IOM.G0.ResM q σ ℓN ℓM) [] :=
    IOM.G0I.AllPaths_and _ _ _ A [] hA.1 hA.2
  refine IOM.G0.g0_event_le τ hτ.2 A (IOM.G0.ResM q σ ℓN ℓM) hA' _
    (fun cs => ∃ i i' : ℕ, i' < i ∧ ∃ Is ∈ cs[i]?, ∃ Is' ∈ cs[i']?, ∃ I ∈ Is, I ∈ Is')
    (fun s hs => hs.2) _ (by positivity) ?_
  intro t ht
  have := IOM.G0.countB q σ ℓN ℓM rmax hM t ht
  have h2 : (({L : IOM.Block | ∃ i i' : ℕ, i' < i ∧ ∃ Is ∈ (IOM.G0.cntsOf t L)[i]?, ∃ Is' ∈ (IOM.G0.cntsOf t L)[i']?,
      ∃ I ∈ Is, I ∈ Is'}.ncard : ℕ) : ℝ) ≤ ((IOM.beta rmax * (q - 1) * (σ + q) * (ℓN + 1) : ℕ) : ℝ) := by
    exact_mod_cast this
  push_cast at h2
  simp only [IOM.G0.cntsOf] at h2 ⊢
  exact div_le_div_of_nonneg_right h2 (by positivity)

theorem theorem_1_beta_dev (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN ℓM rmax : ℕ) (A : IOM.PrivAdv)
    (hA : IOM.PrivResourcesMax τ q σ ℓN ℓM A) (hM : ℓM ≤ rmax) :
    IOM.advPriv τ IOM.randPerm A ≤
      0.5 * (σ + q + 1) ^ 2 / 2 ^ 128 + IOM.beta rmax * q * (σ + q) * (ℓN + 1) / 2 ^ 128 := by
  have e23 := IOM.eq_23 τ hτ q σ ℓN A hA.1
  have e24 := IOM.eq_24 τ hτ q σ ℓN A hA.1
  have e25 := IOM.eq_25 τ hτ q σ ℓN A hA.1
  have e26 := eq_26_beta_dev τ hτ q σ ℓN ℓM rmax A hA hM
  have hs := IOM.G0I.pr_bad_split τ hτ.2 q σ ℓN A hA.1
  have h1 : ((σ : ℝ) + q + 1) ^ 2 / 2 ^ 129 = 0.5 * ((σ : ℝ) + q + 1) ^ 2 / 2 ^ 128 := by
    norm_num; ring
  have hX : (0 : ℝ) ≤ ((σ : ℝ) + q) * (ℓN + 1) := by positivity
  have hb1 : (1 : ℝ) ≤ IOM.beta rmax := by exact_mod_cast IOM.G0.one_le_beta rmax
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 := IOM.G0I.pr_bad_zero_of_q0 τ hτ.2 σ ℓN A hA.1
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero] at *
    linarith
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at e26
    push_cast at e26 ⊢
    have key : ((σ : ℝ) + (q' + 1)) * (ℓN + 1) / 2 ^ 128 +
        (IOM.beta rmax : ℝ) * (q' : ℝ) * (σ + (q' + 1)) * (ℓN + 1) / 2 ^ 128 ≤
        (IOM.beta rmax : ℝ) * ((q' : ℝ) + 1) * (σ + (q' + 1)) * (ℓN + 1) / 2 ^ 128 := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast at hX
      nlinarith [hX, mul_nonneg (sub_nonneg.2 hb1) hX]
    push_cast at h1 e25 hs e23
    linarith

theorem solution (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN ℓM rmax : ℕ) (A : IOM.PrivAdv)
    (hA : IOM.PrivResourcesMax τ q σ ℓN ℓM A) (hM : ℓM ≤ rmax) :
    IOM.advPriv τ IOM.randPerm A ≤
      0.5 * (σ + q + 1) ^ 2 / 2 ^ 128 + IOM.beta rmax * q * (σ + q) * (ℓN + 1) / 2 ^ 128 :=
  theorem_1_beta_dev τ hτ q σ ℓN ℓM rmax A hA hM
