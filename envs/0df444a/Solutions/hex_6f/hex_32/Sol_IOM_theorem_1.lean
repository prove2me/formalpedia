-- Prove2me | solution 1 for IOM.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T20:56:33.881898+00:00
-- url     : https://prove2.me/submissions/26d16824-0616-4631-8209-20ab10eace9f

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Theorems.hex_17.hex_4c.Thm_IOM_eq_23
import Theorems.hex_2a.hex_28.Thm_IOM_eq_24
import Theorems.hex_be.hex_8b.Thm_IOM_eq_25
import Theorems.hex_78.hex_ea.Thm_IOM_eq_26
import Mathlib.Data.Set.Finite.List
set_option maxRecDepth 100000
namespace IOM.L2
open IOM
open IOM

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

theorem theorem_1_dev (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : IOM.PrivAdv)
    (hA : IOM.PrivResources τ q σ ℓN A) :
    IOM.advPriv τ IOM.randPerm A ≤
      0.5 * (σ + q + 1) ^ 2 / 2 ^ 128 + 2 ^ 22 * q * (σ + q) * (ℓN + 1) / 2 ^ 128 := by
  have e23 := IOM.eq_23 τ hτ q σ ℓN A hA
  have e24 := IOM.eq_24 τ hτ q σ ℓN A hA
  have e25 := IOM.eq_25 τ hτ q σ ℓN A hA
  have e26 := IOM.eq_26 τ hτ q σ ℓN A hA
  have hs := IOM.G0I.pr_bad_split τ hτ.2 q σ ℓN A hA
  have h1 : ((σ : ℝ) + q + 1) ^ 2 / 2 ^ 129 = 0.5 * ((σ : ℝ) + q + 1) ^ 2 / 2 ^ 128 := by
    norm_num; ring
  have hX : (0 : ℝ) ≤ ((σ : ℝ) + q) * (ℓN + 1) := by positivity
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 := IOM.G0I.pr_bad_zero_of_q0 τ hτ.2 σ ℓN A hA
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero] at *
    linarith
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at e26
    push_cast at e26 ⊢
    have key : ((σ : ℝ) + (q' + 1)) * (ℓN + 1) / 2 ^ 128 + 2 ^ 22 * (q' : ℝ) * (σ + (q' + 1)) * (ℓN + 1) / 2 ^ 128 ≤
        2 ^ 22 * ((q' : ℝ) + 1) * (σ + (q' + 1)) * (ℓN + 1) / 2 ^ 128 := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast at hX
      nlinarith [hX]
    push_cast at h1 e25 hs e23
    linarith

theorem solution (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : IOM.PrivAdv)
    (hA : IOM.PrivResources τ q σ ℓN A) :
    IOM.advPriv τ IOM.randPerm A ≤
      0.5 * (σ + q + 1) ^ 2 / 2 ^ 128 + 2 ^ 22 * q * (σ + q) * (ℓN + 1) / 2 ^ 128 :=
  theorem_1_dev τ hτ q σ ℓN A hA
