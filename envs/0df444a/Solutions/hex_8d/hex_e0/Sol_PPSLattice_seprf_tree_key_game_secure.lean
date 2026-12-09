-- Prove2me | solution 1 for PPSLattice.seprf_tree_key_game_secure
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:49:29.79534+00:00
-- url     : https://prove2.me/submissions/d9b5e429-4082-4269-9358-05d3000a9d28

import Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_ea.hex_c0.Def_PPSLattice_SEPRF_IsSEPRF
import Definitions.hex_a0.hex_77.Def_PPSLattice_SEPRF_Efficient
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_c0.hex_6b.Def_PPSLattice_seprfGame
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec

section FILE_TwoKeyTree
set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice

namespace TwoKeyTree

variable {n : ℕ}

@[simp] private theorem xorNode_cancel (a b : Node n) : xorNode a (xorNode a b) = b := by
  apply Prod.ext
  · funext i
    change xor (a.1 i) (xor (a.1 i) (b.1 i)) = b.1 i
    cases a.1 i <;> cases b.1 i <;> rfl
  · change xor a.2 (xor a.2 b.2) = b.2
    cases a.2 <;> cases b.2 <;> rfl

private theorem target_tags_ne (r : LayerCoins n) : r.1.2 ≠ (targetRight r).2 := by
  cases h : r.1.2 <;> simp [targetRight, h]

private theorem step_layer_left (g : Expand n) (s t : Node n) (b a : Bool) (r : LayerCoins n) :
    step g s (layer g s t b r) a = if a = b then r.1 else r.2.2 := by
  simp [step, layer]

private theorem step_layer_right (g : Expand n) (s t : Node n) (b a : Bool) (r : LayerCoins n)
    (ht : s.2 ≠ t.2) :
    step g t (layer g s t b r) a = if a = b then targetRight r else r.2.2 := by
  simp [step, layer, Ne.symm ht]

@[simp] theorem masks_length (g : Expand n) (s t : Node n) (target : Str) (r : List (LayerCoins n)) :
    (masks g s t target r).length = target.length := by
  induction target generalizing s t r with
  | nil => rfl
  | cons b tail ih => simp [masks, ih]

theorem target_differs (g : Expand n) (s t : Node n) (ht : s.2 ≠ t.2)
    (target : Str) (coins : List (LayerCoins n)) :
    (follow g s (masks g s t target coins) target).2 ≠
      (follow g t (masks g s t target coins) target).2 := by
  induction target generalizing s t coins with
  | nil => exact ht
  | cons b bs ih =>
    simp only [masks, follow, step_layer_left, step_layer_right _ _ _ _ _ _ ht]
    exact ih _ _ (target_tags_ne _) _

theorem off_target_agrees (g : Expand n) (s t : Node n) (ht : s.2 ≠ t.2)
    (target input : Str) (hlen : input.length = target.length) (hne : input ≠ target)
    (coins : List (LayerCoins n)) :
    follow g s (masks g s t target coins) input = follow g t (masks g s t target coins) input := by
  induction target generalizing s t input coins with
  | nil => simp_all
  | cons b bs ih =>
    cases input with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [masks, follow, step_layer_left, step_layer_right _ _ _ _ _ _ ht]
      by_cases h : a = b
      · subst a
        simpa only [if_pos (rfl : b = b), ite_true] using
          ih _ _ (target_tags_ne (coins.headD defaultCoins)) _ hlen
            (fun hh => hne (congrArg (b :: ·) hh)) coins.tail
      · simp only [if_neg h]

@[simp] theorem keyBits_length (s : Node n) (ms : List (Mask n)) :
    (keyBits s ms).length = (n+1) + 4*(n+1)*ms.length := by
  unfold keyBits
  have hm (ls : List (Mask n)) : (ls.flatMap fun m =>
      (List.ofFn (m false false).1 ++ [(m false false).2]) ++
      (List.ofFn (m false true).1 ++ [(m false true).2]) ++
      (List.ofFn (m true false).1 ++ [(m true false).2]) ++
      (List.ofFn (m true true).1 ++ [(m true true).2])).length = 4*(n+1)*ls.length := by
    induction ls with
    | nil => simp
    | cons m ls ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_ofFn, List.length_cons,
        List.length_nil, ih, Nat.mul_succ]
      omega
  rw [List.length_append, hm]
  simp

theorem generated_key_length (g : Expand n) (s t : Node n) (target : Str) (coins : List (LayerCoins n)) :
    (keyBits s (masks g s t target coins)).length = (n+1) + 4*(n+1)*target.length := by
  simp

theorem generated_key_length_quadratic (g : Expand n) (s t : Node n) (target : Str)
    (coins : List (LayerCoins n)) (hl : target.length = n) :
    (keyBits s (masks g s t target coins)).length ≤ 4*(n+1)^2 := by
  rw [generated_key_length, hl]
  nlinarith

end TwoKeyTree

end PPSLattice
end FILE_TwoKeyTree

section FILE_FigureCodecs
set_option autoImplicit false
open QAlgorithms.Complexity

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice

@[simp] theorem decBin_encBin_checked (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · have hb (hn : n = 0) : b = true := by
        cases b <;> simp_all
      change decBin (Nat.bit b n).bits = _
      rw [Nat.bits_append_bit n b hb]
      change Nat.bit b (decBin (encBin n)) = _
      rw [ih]

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

theorem take_drop_ofFn_blocks {α : Type} {n : ℕ} (w : ℕ) (v : Fin n → List α)
    (hw : ∀ i, (v i).length = w) (i : Fin n) :
    (((List.ofFn v).flatten.drop (i.val*w)).take w) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((v 0 ++ _).drop (0*w)).take w = v 0
      simp only [Nat.zero_mul, List.drop_zero]
      exact List.take_left' (hw 0)
    · change ((v 0 ++ _).drop ((j.val+1)*w)).take w = v j.succ
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (hw 0)]
      exact ih (fun k => v k.succ) (fun k => hw k.succ) j

@[simp] theorem decVec_encVec_checked (q k : ℕ) [NeZero q] (v : Fin k → ZMod q) :
    decVec q (Nat.clog 2 q) k (encVec q v) = v := by
  funext j
  unfold decVec encVec
  rw [take_drop_ofFn_blocks _ _ (by intro i; simp [AvoidPlast.fixedBits])]
  rw [decBin_fixedBits_of_lt _ _ ((ZMod.val_lt (v j)).trans_le (Nat.le_pow_clog (by decide) _))]
  exact ZMod.natCast_zmod_val _

private theorem encMat_as_encVec (q a b : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encMat q A =
      encVec q (fun t : Fin (a*b) => A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  unfold encMat encVec
  conv_rhs =>
    arg 1
    rw [List.ofFn_mul]
  rw [List.flatten_flatten]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have hj : (⟨i.val * b + j.val, by
      calc
        i.val * b + j.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ a*b := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * b + j.val = j.val + b * i.val
    ac_rfl
  simp [hj]

@[simp] theorem decMat_encMat_checked (q a b : ℕ) [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) : decMat q a b (encMat q A) = A := by
  rw [encMat_as_encVec]
  unfold decMat
  rw [decVec_encVec_checked]
  ext i j
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = A i j
  simp

end PPSLattice
end FILE_FigureCodecs

section FILE_FigEncodingSize
open QAlgorithms.Complexity
namespace BeyondDS

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2*w.length+2 := by
  have doubled (xs : Str) :
      (xs.flatMap fun b => [b,b]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  simp [selfDelim,doubled]

/-- Each tuple field contributes twice its length and a two-bit separator. -/
theorem tup_length_eq (fields : List Str) :
    (tup fields).length = 2 * ((fields.map List.length).sum + fields.length) := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change (selfDelim w ++ tup ws).length =
      2 * ((w.length :: ws.map List.length).sum + (w :: ws).length)
    simp only [List.length_append,selfDelim_length,ih,List.sum_cons,List.length_cons]
    omega

end BeyondDS
end FILE_FigEncodingSize

section FILE_TwoKeyBundle
set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice

namespace TwoKeyBundle

theorem independent_support {α : Type} (law : PMF α) (n : ℕ) (as : List α)
    (has : as ∈ (independent law n).support) : as.length = n ∧ ∀ a ∈ as, a ∈ law.support := by
  induction n generalizing as with
  | zero =>
    rw [independent, PMF.mem_support_pure_iff] at has
    subst as
    simp
  | succ n ih =>
    rw [independent, PMF.mem_support_bind_iff] at has
    obtain ⟨a, ha, ht⟩ := has
    obtain ⟨ts, hts, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    obtain ⟨hlen, hmem⟩ := ih ts hts
    refine ⟨by simp [hlen], ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hmem b hb

@[simp] private theorem pairDecode_code (p : Str × Str) : pairDecode (pairCode p) = p := by
  simp [pairDecode, pairCode]

@[simp] private theorem getPairs_equivKey (xs : Str) (ps : List (Str × Str)) :
    getPairs (BeyondDS.untup (equivKey xs ps)) = ps := by
  simp [getPairs, equivKey, List.map_map, Function.comp_def, pairDecode_code]

@[simp] private theorem keys_normal (ks : List Str) : keys (normalKey ks) = ks := by
  simp [keys, normalKey]

@[simp] private theorem keys_equiv (xs : Str) (ps : List (Str × Str)) :
    keys (equivKey xs ps) = ps.map Prod.fst := by
  unfold keys
  have h : (BeyondDS.untup (equivKey xs ps)).getD 0 [] = [true] := by simp [equivKey]
  rw [if_pos h, getPairs_equivKey]

private theorem chooseKey_at (T : Family) (xs : Str) (p : Str × Str) (y : Bool)
    (h : T.eval p.1 xs ≠ T.eval p.2 xs) : T.eval (chooseKey T xs p y) xs = y := by
  unfold chooseKey
  split <;> rename_i he
  · exact he
  · cases hy : T.eval p.1 xs <;> cases hz : T.eval p.2 xs <;> cases y <;> simp_all

private theorem chooseKey_off (T : Family) (xs x : Str) (p : Str × Str) (y : Bool)
    (h : T.eval p.1 x = T.eval p.2 x) : T.eval (chooseKey T xs p y) x = T.eval p.1 x := by
  unfold chooseKey
  split
  · rfl
  · exact h.symm

private theorem chooseKey_bound (T : Family) (xs : Str) (p : Str × Str) (y : Bool) (b : ℕ)
    (h : p.1.length ≤ b ∧ p.2.length ≤ b) : (chooseKey T xs p y).length ≤ b := by
  unfold chooseKey
  split
  · exact h.1
  · exact h.2

@[simp] theorem equivocate_eq (T : Family) (xs ys : Str) (ps : List (Str × Str)) :
    equivocate T (equivKey xs ps) ys = normalKey (ps.zipWith (chooseKey T xs) ys) := by
  unfold equivocate
  dsimp only
  have h : (BeyondDS.untup (equivKey xs ps)).getD 1 [] = xs := by simp [equivKey]
  rw [h,getPairs_equivKey]

private theorem zip_choose_at (T : Family) (xs ys : Str) (ps : List (Str × Str))
    (hlen : ps.length = ys.length) (h : ∀ p ∈ ps, T.eval p.1 xs ≠ T.eval p.2 xs) :
    (ps.zipWith (chooseKey T xs) ys).map (fun k => T.eval k xs) = ys := by
  induction ps generalizing ys with
  | nil => cases ys <;> simp_all
  | cons p ps ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons,List.map_cons,
        chooseKey_at _ _ _ _ (h p (by simp)), ih _ hlen (fun q hq => h q (by simp [hq]))]

private theorem zip_choose_off (T : Family) (xs x ys : Str) (ps : List (Str × Str))
    (hlen : ps.length = ys.length) (h : ∀ p ∈ ps, T.eval p.1 x = T.eval p.2 x) :
    (ps.zipWith (chooseKey T xs) ys).map (fun k => T.eval k x) = ps.map (fun p => T.eval p.1 x) := by
  induction ps generalizing ys with
  | nil => rfl
  | cons p ps ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons,List.map_cons,
        chooseKey_off _ _ _ _ _ (h p (by simp)), ih _ hlen (fun q hq => h q (by simp [hq]))]

theorem scheme_correct (T : Family)
    (h : ∀ (lam : ℕ) (xs : Str), xs.length = lam → ∀ p ∈ (T.pairGen lam xs).support,
      T.eval p.1 xs ≠ T.eval p.2 xs ∧
      ∀ x : Str, x.length = lam → x ≠ xs → T.eval p.1 x = T.eval p.2 x) :
    (∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo → ∀ key ∈ ((scheme T).setup lam lo).support, ∀ x : Str, x.length = lam →
      ((scheme T).eval key x).length = lo) ∧
    (∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo → ∀ xs : Str, xs.length = lam → ∀ ys : Str, ys.length = lo →
      ∀ ek ∈ ((scheme T).sim1 lam lo xs).support, ∀ key ∈ ((scheme T).sim2 ek ys).support,
        (∀ x : Str, x.length = lam → x ≠ xs → (scheme T).eval key x = (scheme T).eval ek x) ∧
          (scheme T).eval key xs = ys ∧ ∀ x : Str, x.length = lam → ((scheme T).eval key x).length = lo) := by
  constructor
  · intro lam lo _ _ key hk x _
    obtain ⟨ks,hks,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    have hlen := (independent_support _ _ _ hks).1
    simp [scheme, hlen]
  · intro lam lo _ _ xs hxs ys hys ek hek key hk
    obtain ⟨ps,hps,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hek
    obtain ⟨hlen,hmem⟩ := independent_support _ _ _ hps
    rw [scheme, PMF.mem_support_pure_iff, equivocate_eq] at hk
    subst key
    have ht p hp := h lam xs hxs p (hmem p hp)
    have hsame := hlen.trans hys.symm
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hne
      simpa [scheme, List.map_map, Function.comp_def] using
        zip_choose_off T xs x ys ps hsame (fun p hp => (ht p hp).2 x hx hne)
    · simpa [scheme] using zip_choose_at T xs ys ps hsame (fun p hp => (ht p hp).1)
    · intro x _
      simp [scheme, hlen, hys]

private theorem sum_le_length_mul {α : Type} (xs : List α) (f : α → ℕ) (b : ℕ)
    (hf : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    have he := Nat.add_le_add (hf x (by simp)) (ih fun y hy => hf y (by simp [hy]))
    omega

private theorem normalKey_length_le (ks : List Str) (lo b : ℕ) (hlo : 1 ≤ lo)
    (hlen : ks.length ≤ lo) (hb : ∀ k ∈ ks, k.length ≤ b) : (normalKey ks).length ≤ (2*b+6)*lo := by
  have hsum := (sum_le_length_mul ks List.length b hb).trans (Nat.mul_le_mul_right b hlen)
  simp only [normalKey, BeyondDS.tup_length_eq,List.map_cons,List.sum_cons,List.length_cons,List.length_nil]
  have hlin : 2*(1+lo*b+(lo+1)) = 2*lo*b+2*lo+4 := by ring
  have hlin' : (2*b+6)*lo = 2*lo*b+6*lo := by ring
  rw [hlin']
  have hr : 2*(1+(ks.map List.length).sum+(ks.length+1)) ≤ 2*(1+lo*b+(lo+1)) := by omega
  rw [hlin] at hr
  omega

private theorem zip_choose_bound (T : Family) (xs ys : Str) (ps : List (Str × Str)) (b : ℕ)
    (h : ∀ p ∈ ps, p.1.length ≤ b ∧ p.2.length ≤ b) :
    ∀ k ∈ ps.zipWith (chooseKey T xs) ys, k.length ≤ b := by
  induction ps generalizing ys with
  | nil => simp
  | cons p ps ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      intro k hk
      rw [List.zipWith_cons_cons,List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact chooseKey_bound T xs p y b (h p (by simp))
      · exact ih ys (fun q hq => h q (by simp [hq])) _ hk

theorem scheme_key_bound (T : Family) (c : ℕ)
    (h0 : ∀ lam : ℕ, ∀ k ∈ (T.keyGen lam).support, k.length ≤ c*(lam+1)^2)
    (h1 : ∀ (lam : ℕ) (xs : Str), xs.length = lam → ∀ p ∈ (T.pairGen lam xs).support,
      p.1.length ≤ c*(lam+1)^2 ∧ p.2.length ≤ c*(lam+1)^2) :
    ∃ C : ℕ, ∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo →
      (∀ key ∈ ((scheme T).setup lam lo).support, key.length ≤ C * (lam+1)^2 * lo) ∧
      ∀ xs : Str, xs.length = lam → ∀ ek ∈ ((scheme T).sim1 lam lo xs).support,
        ∀ ys : Str, ys.length = lo → ∀ key ∈ ((scheme T).sim2 ek ys).support,
          key.length ≤ C * (lam+1)^2 * lo := by
  refine ⟨2*c+6, ?_⟩
  intro lam lo hlam hlo
  have hcap : 2*(c*(lam+1)^2)+6 ≤ (2*c+6)*(lam+1)^2 := by
    have h : 1 ≤ (lam+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  have hf ks (hl : ks.length ≤ lo) (hk : ∀ k ∈ ks, k.length ≤ c*(lam+1)^2) :
      (normalKey ks).length ≤ (2*c+6)*(lam+1)^2*lo :=
    (normalKey_length_le _ _ _ hlo hl hk).trans (Nat.mul_le_mul_right _ hcap)
  constructor
  · intro k hk
    obtain ⟨ks,hks,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    obtain ⟨hl,hm⟩ := independent_support _ _ _ hks
    exact hf _ hl.le (fun k hk => h0 lam k (hm k hk))
  · intro xs hxs ek hek ys hys k hk
    obtain ⟨ps,hps,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hek
    obtain ⟨hl,hm⟩ := independent_support _ _ _ hps
    rw [scheme, PMF.mem_support_pure_iff, equivocate_eq] at hk
    subst k
    exact hf _ (by simp [hl, hys]) (zip_choose_bound _ _ _ _ _ (fun p hp => h1 lam xs hxs p (hm p hp)))

theorem theorem_4_3_of_two_key_bundle (T : Family) (c : ℕ)
    (hc : ∀ (lam : ℕ) (xs : Str), xs.length = lam → ∀ p ∈ (T.pairGen lam xs).support,
      T.eval p.1 xs ≠ T.eval p.2 xs ∧
      ∀ x : Str, x.length = lam → x ≠ xs → T.eval p.1 x = T.eval p.2 x)
    (h0 : ∀ lam : ℕ, ∀ k ∈ (T.keyGen lam).support, k.length ≤ c*(lam+1)^2)
    (h1 : ∀ (lam : ℕ) (xs : Str), xs.length = lam → ∀ p ∈ (T.pairGen lam xs).support,
      p.1.length ≤ c*(lam+1)^2 ∧ p.2.length ≤ c*(lam+1)^2)
    (he : (scheme T).Efficient)
    (hs : ∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible fun lam => |((seprfGame (scheme T) A lam) true).toReal - 1 / 2|) :
    ∃ F : SEPRF, F.Efficient ∧ F.IsSEPRF ∧ ∃ C : ℕ, ∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo →
      (∀ key ∈ (F.setup lam lo).support, key.length ≤ C * (lam + 1) ^ 2 * lo) ∧
        ∀ xs : Str, xs.length = lam → ∀ ek ∈ (F.sim1 lam lo xs).support,
          ∀ ys : Str, ys.length = lo → ∀ key ∈ (F.sim2 ek ys).support,
            key.length ≤ C * (lam + 1) ^ 2 * lo := by
  obtain ⟨hsyn,hcorr⟩ := scheme_correct T hc
  exact ⟨scheme T, he, ⟨hsyn,hcorr,hs⟩, scheme_key_bound T c h0 h1⟩

end TwoKeyBundle

end PPSLattice
end FILE_TwoKeyBundle

section FILE_TwoKeyFamily
set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice

namespace TwoKeyTree

@[simp] theorem nodeWord_length {n : ℕ} (p : Node n) :
    (nodeWord p).length = n+1 := by simp [nodeWord]

@[simp] private theorem parseNode_roundtrip {n : ℕ} (p : Node n) : parseNode n (nodeWord p) = p := by
  apply Prod.ext
  · funext i
    change (List.ofFn p.1 ++ [p.2]).getD i.val false = _
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
    simp
  · change (List.ofFn p.1 ++ [p.2]).getD n false = _
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.sub_self]
    rfl

@[simp] private theorem parseLayer_roundtrip {n : ℕ} (m : Mask n) : parseLayer n (layerWord m) = m := by
  funext x t
  cases x <;> cases t <;> simp [parseLayer, layerWord]

@[simp] private theorem layerWord_length {n : ℕ} (m : Mask n) : (layerWord m).length = 8*n+16 := by
  rw [layerWord, BeyondDS.tup_length_eq]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    nodeWord_length]
  omega

@[simp] private theorem readCarrier_roundtrip {n : ℕ} (p : Node n) (ms : List (Mask n)) :
    readCarrier n (carrier p ms) = (p,ms) := by
  simp [readCarrier, carrier, List.map_map, Function.comp_def, parseLayer_roundtrip]

private theorem carrier_length {n : ℕ} (p : Node n) (ms : List (Mask n)) :
    (carrier p ms).length = 2*((n+1) + (8*n+16)*ms.length + (ms.length+1)) := by
  have hl (ls : List (Mask n)) : ((ls.map layerWord).map List.length).sum = (8*n+16)*ls.length := by
    induction ls with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons, layerWord_length, ih, List.length_cons, Nat.mul_succ]
      exact Nat.add_comm _ _
  rw [carrier, BeyondDS.tup_length_eq]
  simp only [List.map_cons, List.sum_cons, nodeWord_length, hl, List.length_cons, List.length_map]

private theorem carrier_poly {n : ℕ} (p : Node n) (ms : List (Mask n)) (hlen : ms.length = n) :
    (carrier p ms).length ≤ 24*(n+1)^2 := by
  rw [carrier_length, hlen]
  nlinarith

private theorem evalCarrier_roundtrip (g : ExpansionFamily) (x : Str) (p : Node x.length)
    (ms : List (Mask x.length)) : evalCarrier g (carrier p ms) x = evalBit (g x.length) p ms x := by
  simp [evalCarrier]

private theorem evalCarrier_roundtrip' (g : ExpansionFamily) (n : ℕ) (x : Str) (h : x.length = n)
    (p : Node n) (ms : List (Mask n)) : evalCarrier g (carrier p ms) x = evalBit (g n) p ms x := by
  subst n
  exact evalCarrier_roundtrip _ _ _ _

theorem family_correct (g : ExpansionFamily) (n : ℕ) (target : Str) (ht : target.length = n)
    (p : Str × Str) (hp : p ∈ ((family g).pairGen n target).support) :
    (family g).eval p.1 target ≠ (family g).eval p.2 target ∧
      ∀ x : Str, x.length = n → x ≠ target → (family g).eval p.1 x = (family g).eval p.2 x := by
  change p ∈ (equiv g n target).support at hp
  rw [equiv] at hp
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  let s : Node n := (r.1, r.2.2.1)
  let t : Node n := (r.2.1, !r.2.2.1)
  let coins := List.ofFn r.2.2.2
  let shared := masks (g n) s t target coins
  have hst : s.2 ≠ t.2 := by cases h : r.2.2.1 <;> simp [s,t,h]
  constructor
  · change evalCarrier g (carrier s shared) target ≠ evalCarrier g (carrier t shared) target
    rw [evalCarrier_roundtrip' _ _ _ ht, evalCarrier_roundtrip' _ _ _ ht]
    exact target_differs (g n) s t hst target coins
  · intro x hx hne
    change evalCarrier g (carrier s shared) x = evalCarrier g (carrier t shared) x
    rw [evalCarrier_roundtrip' _ _ _ hx, evalCarrier_roundtrip' _ _ _ hx]
    exact congrArg Prod.snd (off_target_agrees (g n) s t hst target x (hx.trans ht.symm) hne coins)

theorem family_honest_key_length (g : ExpansionFamily) (n : ℕ) (k : Str)
    (hk : k ∈ ((family g).keyGen n).support) : k.length ≤ 24*(n+1)^2 := by
  change k ∈ (honest n).support at hk
  rw [honest] at hk
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
  exact carrier_poly _ _ List.length_ofFn

theorem family_pair_key_length (g : ExpansionFamily) (n : ℕ) (target : Str) (ht : target.length = n)
    (p : Str × Str) (hp : p ∈ ((family g).pairGen n target).support) :
    p.1.length ≤ 24*(n+1)^2 ∧ p.2.length ≤ 24*(n+1)^2 := by
  change p ∈ (equiv g n target).support at hp
  rw [equiv] at hp
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  unfold pairFromCoins
  exact ⟨carrier_poly _ _ (by simp [ht]), carrier_poly _ _ (by simp [ht])⟩

theorem theorem_4_3_of_expansion_family (g : ExpansionFamily)
    (he : (TwoKeyBundle.scheme (family g)).Efficient)
    (hs : ∀ A : RestrictedDec.Adversary, A.Valid → NoisyOWMPC.Negligible fun lam =>
       |((seprfGame (TwoKeyBundle.scheme (family g)) A lam) true).toReal - 1 / 2|) :
    ∃ F : SEPRF, F.Efficient ∧ F.IsSEPRF ∧ ∃ C : ℕ, ∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo →
      (∀ key ∈ (F.setup lam lo).support, key.length ≤ C * (lam + 1) ^ 2 * lo) ∧
        ∀ xs : Str, xs.length = lam → ∀ ek ∈ (F.sim1 lam lo xs).support,
          ∀ ys : Str, ys.length = lo → ∀ key ∈ (F.sim2 ek ys).support,
            key.length ≤ C * (lam + 1) ^ 2 * lo :=
  TwoKeyBundle.theorem_4_3_of_two_key_bundle _ 24 (family_correct g) (family_honest_key_length g)
    (family_pair_key_length g) he hs

end TwoKeyTree

end PPSLattice
end FILE_TwoKeyFamily

section FILE_ExactTupleProgram
set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary

namespace BeyondDS
namespace ExactTupleProgram

private def stageField (w : Str) : Str := w.flatMap (fun b => [true, b])
private def stageTuple (ws : List Str) : Str := ws.flatMap (fun w => stageField w ++ [false, false])

private def stage : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => if a = b then (none, [true, b]) else if b then (none, [false, false]) else (none, [])
  finish _ := []

private def unfinished (cur : Str) : Str → Str
  | a :: b :: rest =>
    if a = b then unfinished (b :: cur) rest else if b then unfinished [] rest else unfinished cur rest
  | _ => cur.reverse

private theorem stage_run (cur w : Str) :
    stageField cur.reverse ++ stage.run none w =
      stageTuple (untupAux cur w) ++ stageField (unfinished cur w) := by
  match w with
  | [] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | [a] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | a :: b :: rest =>
    cases a <;> cases b
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (false :: cur) rest
    · have h := stage_run [] rest
      simp [stage, Transducer.run, untupAux, unfinished, stageTuple, List.append_assoc]
      simpa [stageField, stage, stageTuple] using h
    · simpa [stage, Transducer.run, untupAux, unfinished] using stage_run cur rest
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (true :: cur) rest
termination_by w.length

private def trim : Transducer where
  Q := Option (Option Bool)
  initial := some none
  next s b := match s with
    | none => (none, [b])
    | some none => (some (some b), [])
    | some (some a) => if b then (some none, []) else (none, [a, b])
  finish _ := []

private theorem trim_copy (w : Str) : trim.run none w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

private theorem trim_discard_field (w rest : Str) :
    trim.run (some none) ((stageField w).reverse ++ rest) = trim.run (some none) rest := by
  induction w generalizing rest with
  | nil => rfl
  | cons b w ih =>
    simp only [stageField, List.flatMap_cons, List.reverse_append, List.append_assoc] at ih ⊢
    rw [ih]
    rfl

private theorem trim_stageTuple (ws : List Str) :
    trim.run (some none) (stageTuple ws).reverse = (stageTuple ws).reverse := by
  induction ws using List.reverseRecOn with
  | nil => rfl
  | append_singleton ws w _ =>
    simp only [stageTuple, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, List.append_assoc]
    change trim.run (some none) (false :: false :: _) = _
    change false :: false :: trim.run none _ = _
    rw [trim_copy]
    rfl

private def outputFields : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => (none, if a then [true, b] else [false])
  finish _ := []

private theorem outputFields_stage (w rest : Str) :
    outputFields.run none (stageField w ++ [false, false] ++ rest) = quote w ++ outputFields.run none rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: b :: outputFields.run none (stageField w ++ [false, false] ++ rest) = _
    rw [ih]
    rfl

private theorem outputFields_tuple (ws : List Str) :
    outputFields.run none (stageTuple ws) = encodeList id ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change outputFields.run none ((stageField w ++ [false,false]) ++ stageTuple ws) = _
    rw [outputFields_stage, ih]
    rfl

/-- A concrete finite-stack program implementing the published tuple parser on every raw word. -/
noncomputable def program : PolyProgram id (encodeList id) untup :=
  ((((stage.program.comp PolyProgram.reverse).comp trim.program).comp PolyProgram.reverse).comp
    outputFields.program).of_word (fun w => by
      have hs := stage_run [] w
      simp only [List.reverse_nil, stageField, List.flatMap_nil, List.nil_append] at hs
      change outputFields.run none
        (trim.run (some none) (stage.run none w).reverse).reverse = _
      rw [show stage.run none w = stageTuple (untup w) ++ stageField (unfinished [] w) from hs]
      rw [List.reverse_append, trim_discard_field, trim_stageTuple, List.reverse_reverse,
        outputFields_tuple])

end ExactTupleProgram

/-- The exact tuple parser in the published binary-machine list representation. -/
noncomputable def untupPolyProgram : PolyProgram id (encodeList id) untup :=
  ExactTupleProgram.program

end BeyondDS
end FILE_ExactTupleProgram

section FILE_FigureBinaryPrograms
set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace BeyondDS

private def tupleEncodeTransducer : Transducer where
  Q := Bool
  initial := false
  next pending b := if pending then (false, [b,b]) else if b then (true, []) else (false,[false,true])
  finish _ := []

private theorem run_tupleEncode_quote (w rest : Str) :
    tupleEncodeTransducer.run false (quote w ++ rest) =
      selfDelim w ++ tupleEncodeTransducer.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change [b,b] ++ tupleEncodeTransducer.run false (quote w ++ rest) = _
    rw [ih]
    rfl

private theorem run_tupleEncode (ws : List Str) :
    tupleEncodeTransducer.run false (encodeList id ws) = tup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change tupleEncodeTransducer.run false (quote w ++ encodeList id ws) = _
    exact (run_tupleEncode_quote w _).trans (congrArg (selfDelim w ++ ·) ih)

/-- The stock binary-machine encoder for the published tuple encoding. -/
noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

/-- The published tuple parser in the stock element-wise Boolean list encoding. -/
noncomputable def untupPolyProgramPacked : PolyProgram id
    (encodeList (encodeList encodeBool)) untup :=
  (untupPolyProgram.comp (BooleanLists.packProgram.listMap [])).congr _ (fun w => List.map_id (untup w))

/-- Serialize a tuple held in the stock element-wise Boolean list encoding. -/
noncomputable def tupPolyProgramPacked : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
  ((BooleanLists.unpackProgram.listMap []).comp tupPolyProgram).congr _ (fun w => by simp)

private def unaryScan : Transducer where
  Q := Bool
  initial := true
  next active b := if active && b then (true, [true]) else (false, [])
  finish _ := []

private theorem run_unaryScan_false (w : Str) : unaryScan.run false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem run_unaryScan (w : Str) : unaryScan.run true w = w.takeWhile id := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact run_unaryScan_false w
    · exact congrArg (true :: ·) ih

noncomputable def decNatPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decNat :=
  (((BooleanLists.unpackProgram.comp unaryScan.program).comp BooleanLists.packProgram).comp
    (PolyProgram.listLength encodeBool false)).congr _ (fun w => by
      change (unaryScan.run true w).length = _
      rw [run_unaryScan]
      rfl)

@[fun_prop] theorem poly_decNat : Poly decNat := ⟨decNatPolyProgram⟩

end BeyondDS

namespace PPSLattice

private theorem decBin_eq_value (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change Nat.bit b (decBin w) = b.toNat + 2 * Word.value w
    rw [ih, Nat.bit_val, Nat.add_comm]

noncomputable def decBinPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decBin :=
  BooleanLists.valueProgram.congr _ (fun w => (decBin_eq_value w).symm)

@[fun_prop] theorem poly_decBin : Poly decBin := ⟨decBinPolyProgram⟩

theorem clog_two_eq_size_pred (q : ℕ) : Nat.clog 2 q = (q-1).size := by
  by_cases hq : q = 0
  · simp [hq]
  · apply Nat.le_antisymm
    · apply Nat.clog_le_of_le_pow
      have h := Nat.lt_size_self (q-1)
      omega
    · apply Nat.size_le.mpr
      have h := Nat.le_pow_clog (by decide : 1 < 2) q
      omega

@[fun_prop] theorem poly_clog_two : Poly (Nat.clog 2) := by
  refine ⟨(((PolyProgram.identity Nat.bits).fanout (PolyProgram.constant Nat.bits Nat.bits 1)).comp
    PolyProgram.natSub |>.comp PolyProgram.natSize).congr _ ?_⟩
  intro q
  exact (clog_two_eq_size_pred q).symm

end PPSLattice
end FILE_FigureBinaryPrograms

section FILE_TimedLists
set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

@[fun_prop] theorem poly_nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem poly_nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩

@[fun_prop] theorem poly_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩

@[fun_prop] theorem poly_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩

@[fun_prop] theorem poly_getD {α : Type} [Coding α] (a : α) :
    Poly (fun x : List α × ℕ => x.1.getD x.2 a) := by
  simpa only [List.getD_eq_getElem?_getD] using Poly.list_getD a

@[fun_prop] theorem poly_nat_testBit : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  refine ⟨((PolyProgram.natAsList.product (PolyProgram.identity Nat.bits)).comp
    (PolyProgram.listGetD encodeBool false)).congr _ ?_⟩
  intro x
  change (x.1.bits[x.2]?).getD false = x.1.testBit x.2
  rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  rfl

/-- A clock can be used to request at most a specified number of list indices. -/
def boundedRange (clock : Str) (n : ℕ) : List ℕ := (List.range clock.length).take n

theorem boundedRange_of_le (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    boundedRange clock n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left h]

@[fun_prop] theorem poly_boundedRange : Poly (fun x : Str × ℕ => boundedRange x.1 x.2) := by
  exact Poly.comp poly_take (Poly.pair (Poly.comp Poly.list_indices Poly.fst) Poly.snd)

/-- Use the first `n` positions of a clock to write at most `n` copies of a bit. -/
def boundedReplicate (clock : Str) (n : ℕ) (b : Bool) : Str := (clock.take n).map fun _ => b

theorem boundedReplicate_of_le (clock : Str) (n : ℕ) (b : Bool) (h : n ≤ clock.length) :
    boundedReplicate clock n b = List.replicate n b := by
  simp [boundedReplicate, List.map_const', Nat.min_eq_left h]

@[fun_prop] theorem poly_boundedReplicate :
    Poly (fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2) := by
  unfold boundedReplicate
  refine Poly.list_map (f := fun (x : Str × ℕ × Bool) (_ : Bool) => x.2.2)
    (as := fun (x : Str × ℕ × Bool) => x.1.take x.2.1) ?_ ?_
  · exact Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst)
  · exact Poly.comp poly_take (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd))

/-- Construct a clock with squared length, without any large binary-to-unary expansion. -/
def squareClock (w : Str) : Str := w.flatMap fun _ => w

@[simp] theorem length_squareClock (w : Str) : (squareClock w).length = w.length * w.length := by
  have he (xs : Str) : (xs.flatMap fun _ => w).length = xs.length*w.length := by
    induction xs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  exact he w

@[fun_prop] theorem poly_squareClock : Poly squareClock := by
  unfold squareClock
  fun_prop

def cubeClock (w : Str) : Str := w.flatMap fun _ => squareClock w

@[simp] theorem length_cubeClock (w : Str) : (cubeClock w).length = w.length^3 := by
  have he (xs : Str) : (xs.flatMap fun _ => squareClock w).length = xs.length*(squareClock w).length := by
    induction xs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  unfold cubeClock
  rw [he, length_squareClock]
  ring

@[fun_prop] theorem poly_cubeClock : Poly cubeClock := by
  unfold cubeClock
  fun_prop

/-- Write the first test bits of a number, using a clock as the output length bound. -/
def boundedFixedBits (clock : Str) (n x : ℕ) : Str :=
  (boundedRange clock n).map x.testBit

theorem boundedFixedBits_of_le (clock : Str) (n x : ℕ) (h : n ≤ clock.length) :
    boundedFixedBits clock n x = AvoidPlast.fixedBits n x := by
  simp only [boundedFixedBits, boundedRange_of_le _ _ h, AvoidPlast.fixedBits]

@[fun_prop] theorem poly_boundedFixedBits :
    Poly (fun x : Str × ℕ × ℕ => boundedFixedBits x.1 x.2.1 x.2.2) := by
  unfold boundedFixedBits
  fun_prop

end PPSLattice
end FILE_TimedLists

section FILE_NativeTreeEval
set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace TwoKeyTree

abbrev RawNode := Str × Bool
abbrev RawMask := List RawNode
abbrev RawExpansion := Str → RawNode × RawNode

def rawXor (x y : Str) : Str := (x.zip y).map (fun p => xor p.1 p.2)

@[fun_prop] theorem poly_rawXor : Poly (fun x : Str × Str => rawXor x.1 x.2) := by
  unfold rawXor
  refine Poly.list_map (f := fun (_ : Str × Str) (p : Bool × Bool) => xor p.1 p.2) ?_
    Poly.list_zip
  exact Poly.comp (f := fun x : Bool × Bool => xor x.1 x.2) ⟨PolyProgram.boolXor⟩ Poly.snd

@[fun_prop] private theorem poly_bool_nat : Poly (Bool.toNat) := by
  refine ⟨PolyProgram.boolFunction encodeBool Nat.bits Bool.toNat ?_⟩
  intro a b h
  simpa [encodeBool] using h

def rawMaskGet (m : RawMask) (x t : Bool) : RawNode :=
  m.getD (2*x.toNat+t.toNat) ([],false)

@[fun_prop] private theorem poly_rawMaskGet : Poly (fun x : RawMask × Bool × Bool =>
    rawMaskGet x.1 x.2.1 x.2.2) := by
  unfold rawMaskGet
  fun_prop

/-- One evaluator transition on native binary data. The slice bounds the next seed by the
length of its predecessor, even if the expand program receives malformed data. -/
def rawStep (g : RawExpansion) (s : RawNode) (m : RawMask) (b : Bool) : RawNode :=
  let kids := g s.1
  let p := if b then kids.2 else kids.1
  let corr := rawMaskGet m b s.2
  (rawXor (p.1.take s.1.length) corr.1, xor p.2 corr.2)

@[fun_prop] private theorem poly_rawStep (g : RawExpansion) (hg : Poly g) :
    Poly (fun x : RawNode × RawMask × Bool => rawStep g x.1 x.2.1 x.2.2) := by
  unfold rawStep
  dsimp only
  have hk : Poly (fun x : RawNode × RawMask × Bool => g x.1.1) := Poly.comp hg (by fun_prop)
  have hp : Poly (fun x : RawNode × RawMask × Bool => if x.2.2 then (g x.1.1).2 else (g x.1.1).1) :=
    Poly.ite (by fun_prop) (Poly.comp Poly.snd hk) (Poly.comp Poly.fst hk)
  have hm : Poly (fun x : RawNode × RawMask × Bool => rawMaskGet x.2.1 x.2.2 x.1.2) := by fun_prop
  have hx : Poly (fun x : Bool × Bool => xor x.1 x.2) := ⟨PolyProgram.boolXor⟩
  have hs : Poly (fun x : RawNode × RawMask × Bool => x.1.1.length) := by fun_prop
  refine Poly.pair ?_ ?_
  · exact Poly.comp (f := fun p : Str × Str => rawXor p.1 p.2) poly_rawXor (Poly.pair
      (Poly.comp poly_take (Poly.pair (Poly.comp Poly.fst hp) hs)) (Poly.comp Poly.fst hm))
  · exact Poly.comp (f := fun p : Bool × Bool => xor p.1 p.2) hx
      (Poly.pair (Poly.comp Poly.snd hp) (Poly.comp Poly.snd hm))

private theorem rawStep_length (g : RawExpansion) (s : RawNode) (m : RawMask) (b : Bool) :
    (rawStep g s m b).1.length ≤ s.1.length := by
  simp [rawStep, rawXor]

/-- Run the finite-depth tree through a fold with a length-preserving state. -/
def rawFollow (g : RawExpansion) (s : RawNode) (ms : List RawMask) (w : Str) : RawNode :=
  (ms.zip w).foldl (fun p q => rawStep g p q.1 q.2) s

private theorem rawNode_encoding_length (s : RawNode) :
    (enc s).length = 6*s.1.length+2 := by
  cases s with
  | mk seed t =>
    change (encodePair (encodeList encodeBool) encodeBool (seed,t)).length = _
    rw [encodePair_length, BooleanLists.length]
    simp [encodeBool]
    omega

/-- The native tree evaluator has a uniform polynomial-time witness from its single-step
expansion program. The fold state never grows. -/
@[fun_prop] theorem poly_rawFollow (g : RawExpansion) (hg : Poly g) :
    Poly (fun x : RawNode × List RawMask × Str => rawFollow g x.1 x.2.1 x.2.2) := by
  let codeStep : PolyProgram (encodePair enc enc) enc
      (fun x : RawNode × (RawMask × Bool) => rawStep g x.1 x.2.1 x.2.2) := (poly_rawStep g hg).program
  have hStep : ∀ (s : RawNode) (p : RawMask × Bool),
      (enc (rawStep g s p.1 p.2)).length ≤ (enc s).length + 0*(2*(enc p).length+1) := by
    intro s p
    rw [rawNode_encoding_length, rawNode_encoding_length]
    have h := rawStep_length g s p.1 p.2
    omega
  let F := codeStep.listFoldLinear (([],false) : RawMask × Bool) 0 hStep
  have hf : Poly (fun x : List (RawMask × Bool) × RawNode =>
      x.1.foldl (fun p q => rawStep g p q.1 q.2) x.2) := ⟨F⟩
  unfold rawFollow
  have hz : Poly (fun x : RawNode × List RawMask × Str => x.2.1.zip x.2.2) :=
    Poly.comp Poly.list_zip Poly.snd
  exact Poly.comp hf (Poly.pair hz Poly.fst)

end TwoKeyTree
end PPSLattice
end FILE_NativeTreeEval

section FILE_StaticSize
open QAlgorithms.Complexity
namespace BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

theorem decNat_le_length (w : Str) : decNat w ≤ w.length := by
  unfold decNat
  exact List.Sublist.length_le (List.takeWhile_sublist (l := w) id)

end BeyondDS
end FILE_StaticSize

section FILE_StaticWireCode
set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

@[fun_prop] theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩


end PPSLattice
end FILE_StaticWireCode

section FILE_NativeTreeCodec
set_option autoImplicit false
set_option maxHeartbeats 700000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace TwoKeyTree

def toRaw {n : ℕ} (p : Node n) : RawNode := (List.ofFn p.1, p.2)

def toRawMask {n : ℕ} (m : Mask n) : RawMask :=
  [toRaw (m false false), toRaw (m false true), toRaw (m true false), toRaw (m true true)]

@[simp] private theorem rawMaskGet_toRawMask {n : ℕ} (m : Mask n) (b t : Bool) :
    rawMaskGet (toRawMask m) b t = toRaw (m b t) := by
  cases b <;> cases t <;> rfl

private theorem rawXor_ofFn {n : ℕ} (a b : Seed n) :
    rawXor (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => xor (a i) (b i)) := by
  unfold rawXor
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

@[simp] theorem toRaw_xorNode {n : ℕ} (a b : Node n) :
    toRaw (xorNode a b) = (rawXor (toRaw a).1 (toRaw b).1, xor (toRaw a).2 (toRaw b).2) := by
  simp [toRaw, xorNode, rawXor_ofFn]

def nativeExpand (expand : Str → Str) (w : Str) : RawNode × RawNode :=
  let code := expand w
  let n := w.length
  ((code.take n, code.getD n false), ((code.drop (n+1)).take n, code.getD (2*n+1) false))

@[fun_prop] theorem poly_nativeExpand (expand : Str → Str) (h : Poly expand) : Poly (nativeExpand expand) := by
  unfold nativeExpand
  dsimp only
  have hLen : Poly (List.length : Str → ℕ) := Poly.list_length
  have h1 : Poly (fun _ : Str => 1) := OAI.MetricKMedian.Binary.Automatic.Poly.const 1
  have h2 : Poly (fun _ : Str => 2) := OAI.MetricKMedian.Binary.Automatic.Poly.const 2
  have hAdd : Poly (fun w : Str => w.length+1) := Poly.comp (f := fun p : ℕ × ℕ => p.1+p.2) Poly.nat_add (Poly.pair hLen h1)
  have hMul : Poly (fun w : Str => 2*w.length+1) := Poly.comp (f := fun p : ℕ × ℕ => p.1+p.2) Poly.nat_add
    (Poly.pair (Poly.comp Poly.nat_mul (Poly.pair h2 hLen)) h1)
  exact Poly.pair (Poly.pair (Poly.comp poly_take (Poly.pair h hLen))
    (Poly.comp (poly_getD false) (Poly.pair h hLen)))
    (Poly.pair (Poly.comp poly_take (Poly.pair (Poly.comp poly_drop (Poly.pair h hAdd)) hLen))
      (Poly.comp (poly_getD false) (Poly.pair h hMul)))

private theorem decode_two_nodes {n : ℕ} (p q : Node n) :
    let code := nodeWord p ++ nodeWord q
    ((code.take n, code.getD n false), ((code.drop (n+1)).take n, code.getD (2*n+1) false)) =
      (toRaw p, toRaw q) := by
  dsimp only
  have htake (r : Node n) (xs : Str) : (nodeWord r ++ xs).take n = List.ofFn r.1 := by
    unfold nodeWord
    rw [List.append_assoc, List.take_left' List.length_ofFn]
  have hget (r : Node n) (xs : Str) : (nodeWord r ++ xs).getD n false = r.2 := by
    unfold nodeWord
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.sub_self]
    rfl
  rw [htake, hget, List.drop_left' (nodeWord_length p)]
  have hsum : 2*n+1 = (n+1)+n := by omega
  rw [hsum, List.getD_append_right _ _ _ _ (by simp), nodeWord_length, Nat.add_sub_cancel_left]
  rw [← List.append_nil (nodeWord q), htake, hget]
  rfl

private theorem nativeExpand_atLength (g : ExpansionFamily) (w : Str) (n : ℕ) (h : w.length = n) :
    nativeExpand (expansionWord g) w =
      (toRaw (g n (fun i => w.getD i.val false) false),
        toRaw (g n (fun i => w.getD i.val false) true)) := by
  subst n
  exact decode_two_nodes _ _

theorem nativeExpand_roundtrip (g : ExpansionFamily) {n : ℕ} (s : Seed n) :
    nativeExpand (expansionWord g) (List.ofFn s) = (toRaw (g n s false), toRaw (g n s true)) := by
  rw [nativeExpand_atLength g (List.ofFn s) n List.length_ofFn]
  have hs : (fun i : Fin n => (List.ofFn s).getD i.val false) = s := by
    funext i
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [hs]

private theorem rawStep_roundtrip (g : ExpansionFamily) {n : ℕ} (p : Node n) (m : Mask n) (b : Bool) :
    rawStep (nativeExpand (expansionWord g)) (toRaw p) (toRawMask m) b = toRaw (step (g n) p m b) := by
  have hr := nativeExpand_roundtrip g p.1
  unfold rawStep step
  dsimp only
  simp only [show (toRaw p).1 = List.ofFn p.1 from rfl, hr, rawMaskGet_toRawMask, toRaw_xorNode]
  cases b <;> simp [toRaw, List.take_of_length_le]

/-- The bounded native loop exactly realizes the mathematical evaluator for all path/mask lengths. -/
theorem rawFollow_roundtrip (g : ExpansionFamily) {n : ℕ} (p : Node n) (ms : List (Mask n)) (x : Str) :
    rawFollow (nativeExpand (expansionWord g)) (toRaw p) (ms.map toRawMask) x = toRaw (follow (g n) p ms x) := by
  induction ms generalizing p x with
  | nil => rfl
  | cons m ms ih =>
    cases x with
    | nil => rfl
    | cons b x =>
      change rawFollow _ (rawStep _ (toRaw p) (toRawMask m) b) (ms.map toRawMask) x = _
      rw [rawStep_roundtrip]
      exact ih _ _

private def rawParseNode (clock bits : Str) : RawNode :=
  ((boundedRange clock clock.length).map (fun j => bits.getD j false), bits.getD clock.length false)

@[fun_prop] private theorem poly_rawParseNode : Poly (fun p : Str × Str => rawParseNode p.1 p.2) := by
  unfold rawParseNode
  have hr : Poly (fun p : Str × Str => boundedRange p.1 p.1.length) :=
    Poly.comp poly_boundedRange (Poly.pair Poly.fst (Poly.comp Poly.list_length Poly.fst))
  have hs : Poly (fun x : (Str × Str) × ℕ => x.1.2.getD x.2 false) :=
    Poly.comp (poly_getD false) (Poly.pair (Poly.comp Poly.snd Poly.fst) Poly.snd)
  exact Poly.pair (Poly.list_map (f := fun (p : Str × Str) j => p.2.getD j false) hs hr)
    (Poly.comp (poly_getD false) (Poly.pair Poly.snd (Poly.comp Poly.list_length Poly.fst)))

private theorem rawParseNode_eq (w bits : Str) : rawParseNode w bits = toRaw (parseNode w.length bits) := by
  unfold rawParseNode toRaw parseNode
  rw [boundedRange_of_le _ _ le_rfl]
  congr 1
  apply List.ext_getElem <;> simp

private def rawParseLayer (x word : Str) : RawMask :=
  let fs := BeyondDS.untup word
  [rawParseNode x (fs.getD 0 []), rawParseNode x (fs.getD 1 []),
    rawParseNode x (fs.getD 2 []), rawParseNode x (fs.getD 3 [])]

@[fun_prop] private theorem poly_rawParseLayer : Poly (fun p : Str × Str => rawParseLayer p.1 p.2) := by
  unfold rawParseLayer
  dsimp only
  fun_prop

private theorem rawParseLayer_eq (w word : Str) :
    rawParseLayer w word = toRawMask (parseLayer w.length word) := by
  simp [rawParseLayer, rawParseNode_eq, toRawMask, parseLayer]

private def nativeEvalCarrier (expand : Str → Str) (key input : Str) : Bool :=
  let fs := BeyondDS.untup key
  (rawFollow (nativeExpand expand) (rawParseNode input (fs.getD 0 []))
    (fs.tail.map (rawParseLayer input)) input).2

theorem nativeEvalCarrier_correct (g : ExpansionFamily) (key input : Str) :
    nativeEvalCarrier (expansionWord g) key input = evalCarrier g key input := by
  unfold nativeEvalCarrier evalCarrier readCarrier
  dsimp only
  have hm : rawParseLayer input = toRawMask ∘ parseLayer input.length := funext (rawParseLayer_eq input)
  rw [rawParseNode_eq, hm, ← List.map_map, rawFollow_roundtrip]
  rfl

/-- Exact polynomial-time tree evaluation on key and input strings with native expansion. -/
theorem poly_evalCarrier (g : ExpansionFamily) (h : Poly (expansionWord g)) :
    Poly (fun x : Str × Str => evalCarrier g x.1 x.2) := by
  have he : (fun x : Str × Str => evalCarrier g x.1 x.2) = fun x =>
      nativeEvalCarrier (expansionWord g) x.1 x.2 := funext fun x =>
    (nativeEvalCarrier_correct g x.1 x.2).symm
  rw [he]
  unfold nativeEvalCarrier
  dsimp only
  let f := fun p : Str × Str => (BeyondDS.untup p.1).tail
  have hf : Poly f := Poly.comp Poly.list_tail (Poly.comp poly_untup Poly.fst)
  have hm : Poly (fun x : Str × Str => (f x).map (rawParseLayer x.2)) :=
    Poly.list_map (f := fun (p : Str × Str) y => rawParseLayer p.2 y)
      (Poly.comp poly_rawParseLayer (Poly.pair (Poly.comp Poly.snd Poly.fst) Poly.snd)) hf
  have hn : Poly (fun x : Str × Str => rawParseNode x.2 ((BeyondDS.untup x.1).getD 0 [])) := by
    fun_prop
  exact Poly.comp Poly.snd (Poly.comp (poly_rawFollow _ (poly_nativeExpand _ h))
    (Poly.pair hn (Poly.pair hm Poly.snd)))

end TwoKeyTree
end PPSLattice
end FILE_NativeTreeCodec

section FILE_NativeTreeDeterministic
set_option autoImplicit false
set_option maxHeartbeats 700000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace TwoKeyBundle

@[fun_prop] private theorem poly_pairDecode : Poly pairDecode := by
  unfold pairDecode
  fun_prop

@[fun_prop] private theorem poly_getPairs : Poly getPairs := by
  unfold getPairs
  refine Poly.list_map (f := fun (_ : List Str) w => pairDecode w) (Poly.comp poly_pairDecode Poly.snd) ?_
  fun_prop

private def equivTag (fs : List Str) : Bool :=
  let first := fs.getD 0 []
  (decide (first.length = 1)) && first.getD 0 false

private theorem equivTag_true (fs : List Str) : equivTag fs = true ↔ fs.getD 0 [] = [true] := by
  unfold equivTag
  dsimp only
  cases fs.getD 0 [] with
  | nil => decide
  | cons b bs => cases bs <;> simp

@[fun_prop] private theorem poly_equivTag : Poly equivTag := by
  unfold equivTag
  dsimp only
  fun_prop

@[fun_prop] private theorem poly_keys : Poly keys := by
  unfold keys
  dsimp only
  have he : (fun w : Str => if (BeyondDS.untup w).getD 0 [] = [true] then
      (getPairs (BeyondDS.untup w)).map Prod.fst else (BeyondDS.untup w).tail) =
    (fun w : Str => if equivTag (BeyondDS.untup w) then (getPairs (BeyondDS.untup w)).map Prod.fst
      else (BeyondDS.untup w).tail) := by
    funext w
    by_cases h : (BeyondDS.untup w).getD 0 [] = [true]
    · simp only [if_pos h, if_pos ((equivTag_true _).mpr h)]
    · simp only [if_neg h, if_neg (fun ht => h ((equivTag_true _).mp ht))]
  rw [he]
  refine Poly.ite (Poly.comp poly_equivTag poly_untup) ?_ (Poly.comp Poly.list_tail poly_untup)
  exact Poly.list_map (f := fun (_ : Str) (p : Str × Str) => p.1) (Poly.comp Poly.fst Poly.snd)
    (Poly.comp poly_getPairs poly_untup)

@[fun_prop] private theorem poly_normalKey : Poly normalKey := by
  unfold normalKey
  fun_prop

@[fun_prop] private theorem poly_bool_eq : Poly (fun p : Bool × Bool => decide (p.1=p.2)) :=
  ⟨PolyProgram.boolEq⟩

private theorem poly_chosenFields (T : Family) (hT : Poly (fun x : Str × Str => T.eval x.1 x.2)) :
    Poly (fun x : Str × (Str × Str) × Bool => chooseKey T x.1 x.2.1 x.2.2) := by
  unfold chooseKey
  apply Poly.ite_prop (p := fun x : Str × (Str × Str) × Bool => T.eval x.2.1.1 x.1 = x.2.2)
  · have hp : Poly (fun x : Str × (Str × Str) × Bool => T.eval x.2.1.1 x.1) := by
      exact Poly.comp (g := fun x : Str × (Str × Str) × Bool => (x.2.1.1,x.1)) hT (by fun_prop)
    exact Poly.comp poly_bool_eq (Poly.pair hp (Poly.comp Poly.snd Poly.snd))
  · fun_prop
  · fun_prop

/-- The deterministic evaluator of the independent-coordinate bundle runs in polynomial time. -/
theorem poly_bundle_eval (T : Family) (hT : Poly (fun x : Str × Str => T.eval x.1 x.2)) :
    Poly (fun x : Str × Str => (scheme T).eval x.1 x.2) := by
  change Poly (fun x : Str × Str => (keys x.1).map (fun k => T.eval k x.2))
  exact Poly.list_map (f := fun (x : Str × Str) k => T.eval k x.2)
    (Poly.comp hT (Poly.pair Poly.snd (Poly.comp Poly.snd Poly.fst)))
    (Poly.comp poly_keys Poly.fst)

/-- The deterministic Sim2 map runs in polynomial time under the same hypothesis. -/
theorem poly_bundle_equivocate (T : Family) (hT : Poly (fun x : Str × Str => T.eval x.1 x.2)) :
    Poly (fun x : Str × Str => equivocate T x.1 x.2) := by
  let inputs := fun x : Str × Str => (getPairs (BeyondDS.untup x.1)).zip x.2
  let choice := fun (x : Str × Str) (p : (Str × Str) × Bool) =>
    chooseKey T ((BeyondDS.untup x.1).getD 1 []) p.1 p.2
  have he : (fun x : Str × Str => normalKey ((inputs x).map (choice x))) =
      (fun x => equivocate T x.1 x.2) := by
    funext x
    simp only [inputs, choice, List.map_zip_eq_zipWith, equivocate]
    rfl
  rw [← he]
  have hMany : Poly inputs :=
    Poly.comp Poly.list_zip (Poly.pair (Poly.comp poly_getPairs (Poly.comp poly_untup Poly.fst)) Poly.snd)
  have hChoose := poly_chosenFields T hT
  have hp : Poly (fun x : (Str × Str) × ((Str × Str) × Bool) => choice x.1 x.2) := by
    have ht : Poly (fun x : (Str × Str) × ((Str × Str) × Bool) => ((BeyondDS.untup x.1.1).getD 1 [])) := by
      fun_prop
    exact Poly.comp hChoose (Poly.pair ht Poly.snd)
  exact Poly.comp poly_normalKey (Poly.list_map hp hMany)

end TwoKeyBundle
namespace NativeTupleMachines

def decodePair (w : Str) : Str × Str :=
  ((BeyondDS.untup w).getD 0 [], (BeyondDS.untup w).getD 1 [])

@[fun_prop] theorem poly_decodePair : Poly decodePair := by
  unfold decodePair
  fun_prop

@[simp] theorem decodePair_tup (x : Str × Str) : decodePair (BeyondDS.tup [x.1,x.2]) = x := by
  simp [decodePair]

theorem raw_of_poly {f : Str → Str} (hf : Poly f) : PolyTimeComputable f := by
  obtain ⟨M⟩ := hf
  let P : PolyProgram (id : Str → Str) (id : Str → Str) f :=
    ((BooleanLists.packProgram.comp M).comp BooleanLists.unpackProgram).congr f (fun _ => rfl)
  exact ⟨P.stock⟩

theorem polyTimeOn_tup_two_of_native (f : Str × Str → Str) (h : Poly f) :
    PolyTimeOn (fun x : Str × Str => BeyondDS.tup [x.1,x.2]) f := by
  refine ⟨fun w => f (decodePair w), raw_of_poly (Poly.comp h poly_decodePair), ?_⟩
  intro x
  exact congrArg f (decodePair_tup x)

theorem pptSampler_pure_tup_two_of_native (f : Str × Str → Str) (h : Poly f) :
    PPTSampler (fun x : Str × Str => BeyondDS.tup [x.1,x.2]) (fun x => PMF.pure (f x)) := by
  let m : Str → Str := fun w => f (decodePair ((BeyondDS.untup w).getD 0 []))
  have hfirst : Poly (fun w : Str => (BeyondDS.untup w).getD 0 []) := by fun_prop
  refine ⟨m, 0, raw_of_poly (Poly.comp h (Poly.comp poly_decodePair hfirst)), ?_⟩
  intro x
  have he (c : Fin ((0 : Polynomial ℕ).eval (BeyondDS.tup [x.1,x.2]).length) → Bool) :
      m (BeyondDS.tup [BeyondDS.tup [x.1,x.2], List.ofFn c]) = f x := by
    simp [m]
  simp_rw [he]
  exact (PMF.map_const _ _).symm

end NativeTupleMachines

namespace TwoKeyTree

/-- Exact evaluation for the mission's framed evaluator contract, from a native expander. -/
theorem scheme_eval_polyTimeOn (g : ExpansionFamily) (hg : Poly (expansionWord g)) :
    PolyTimeOn (fun x : Str × Str => BeyondDS.tup [x.1,x.2])
      (fun x => (TwoKeyBundle.scheme (family g)).eval x.1 x.2) :=
  NativeTupleMachines.polyTimeOn_tup_two_of_native _
    (TwoKeyBundle.poly_bundle_eval (family g) (poly_evalCarrier g hg))

/-- Exact Sim2, using zero fair coins after a key has been produced by Sim1. -/
theorem scheme_sim2_pptSampler (g : ExpansionFamily) (hg : Poly (expansionWord g)) :
    PPTSampler (fun x : Str × Str => BeyondDS.tup [x.1,x.2])
      (fun x => (TwoKeyBundle.scheme (family g)).sim2 x.1 x.2) :=
  NativeTupleMachines.pptSampler_pure_tup_two_of_native _
    (TwoKeyBundle.poly_bundle_equivocate (family g) (poly_evalCarrier g hg))

end TwoKeyTree

end PPSLattice
end FILE_NativeTreeDeterministic

section FILE_UniformCoinLaws
set_option autoImplicit false

namespace PPSLattice
namespace UniformCoins

/-- Reindexing a finite uniform sample by an equivalence preserves uniformity. -/
theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, ← Fintype.card_congr e]
  rw [tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFintype_apply]
  · intro a ha
    have hb : b ≠ e a := by
      intro h
      exact ha ((e.eq_symm_apply).mpr h.symm)
    simp [hb]

/-- Two independent finite uniform samples are jointly uniform. -/
theorem prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (a, ·)) =
      PMF.uniformOfFintype (α × β) := by
  classical
  ext p
  rw [PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply, tsum_eq_single p.2]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]
    · intro b hb
      simp [Prod.ext_iff, Ne.symm hb]
  · intro a ha
    have hz : (PMF.map (a, ·) (PMF.uniformOfFintype β)) p = 0 := by
      rw [PMF.map_apply]
      simp [Prod.ext_iff, Ne.symm ha]
    simp [hz]

/-- A projection of a uniformly sampled finite product is uniform. -/
theorem map_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  rw [← prod]
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.bind_pure]

/-- Restricting a uniformly sampled Boolean word to its first `a` positions is exactly uniform. -/
theorem map_prefix (a b : ℕ) :
    (PMF.uniformOfFintype (Fin (a+b) → Bool)).map (fun w (i : Fin a) => w (Fin.castAdd b i)) =
      PMF.uniformOfFintype (Fin a → Bool) := by
  let e₁ : (Fin (a+b) → Bool) ≃ (Fin a ⊕ Fin b → Bool) := Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)
  let e₂ : (Fin a ⊕ Fin b → Bool) ≃ ((Fin a → Bool) × (Fin b → Bool)) := Equiv.sumArrowEquivProdArrow _ _ _
  let e := e₁.trans e₂
  have he : (Prod.fst ∘ e) = (fun w (i : Fin a) => w (Fin.castAdd b i)) := rfl
  rw [← he, ← PMF.map_comp, map_equiv, map_fst]

end UniformCoins
end PPSLattice
end FILE_UniformCoinLaws

section FILE_NativeTreeGenerate
set_option autoImplicit false
set_option maxHeartbeats 1000000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace TwoKeyTree

abbrev RawLayerCoins := RawNode × Str × RawNode
abbrev RawRoots := RawNode × RawNode

private def rawPairAfterTarget (coins : RawLayerCoins) : RawRoots :=
  (coins.1, (coins.2.1, !coins.1.2))

@[fun_prop] private theorem poly_rawPairAfterTarget : Poly rawPairAfterTarget := by
  unfold rawPairAfterTarget
  fun_prop

private def rawXorNode (a b : RawNode) : RawNode := (rawXor a.1 b.1, xor a.2 b.2)

@[fun_prop] private theorem poly_rawXorNode : Poly (fun x : RawNode × RawNode => rawXorNode x.1 x.2) := by
  have h : Poly (fun x : Str × Str => rawXor x.1 x.2) := by exact poly_rawXor
  have hb : Poly (fun x : Bool × Bool => xor x.1 x.2) := ⟨PolyProgram.boolXor⟩
  exact Poly.pair (Poly.comp (f := fun x : Str × Str => rawXor x.1 x.2) h
    (show Poly (fun x : RawNode × RawNode => (x.1.1,x.2.1)) from by fun_prop))
    (Poly.comp (f := fun x : Bool × Bool => xor x.1 x.2) hb
      (show Poly (fun x : RawNode × RawNode => (x.1.2,x.2.2)) from by fun_prop))

private def rawLayerMask (g : RawExpansion) (roots : RawRoots) (target : Bool) (coins : RawLayerCoins)
    (branch tag : Bool) : RawNode :=
  let p := if tag = roots.1.2 then roots.1 else roots.2
  let children := g p.1
  let raw := if branch then children.2 else children.1
  let desired := if branch = target then
    (if tag = roots.1.2 then (rawPairAfterTarget coins).1 else (rawPairAfterTarget coins).2) else coins.2.2
  rawXorNode raw desired

private abbrev LayerArgs := RawRoots × Bool × RawLayerCoins × Bool × Bool

@[fun_prop] private theorem poly_rawLayerMask (g : RawExpansion) (hg : Poly g) :
    Poly (fun x : LayerArgs => rawLayerMask g x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold rawLayerMask
  dsimp only
  have hb : Poly (fun z : Bool × Bool => decide (z.1=z.2)) := ⟨PolyProgram.boolEq⟩
  have htag : Poly (fun x : LayerArgs => decide (x.2.2.2.2=x.1.1.2)) := Poly.comp (g := fun x : LayerArgs => (x.2.2.2.2,x.1.1.2)) hb (by fun_prop)
  have hbranch : Poly (fun x : LayerArgs => decide (x.2.2.2.1=x.2.1)) := Poly.comp (g := fun x : LayerArgs => (x.2.2.2.1,x.2.1)) hb (by fun_prop)
  have hp : Poly (fun x : LayerArgs => if x.2.2.2.2=x.1.1.2 then x.1.1 else x.1.2) :=
    Poly.ite_prop htag (by fun_prop) (by fun_prop)
  have hchildren := Poly.comp hg (Poly.comp Poly.fst hp)
  have hraw : Poly (fun x : LayerArgs => if x.2.2.2.1 then
      (g (if x.2.2.2.2=x.1.1.2 then x.1.1 else x.1.2).1).2 else
      (g (if x.2.2.2.2=x.1.1.2 then x.1.1 else x.1.2).1).1) :=
    Poly.ite (by fun_prop) (Poly.comp Poly.snd hchildren) (Poly.comp Poly.fst hchildren)
  have hd : Poly (fun x : LayerArgs => rawPairAfterTarget x.2.2.1) :=
    Poly.comp poly_rawPairAfterTarget (by fun_prop)
  have hgoal : Poly (fun x : LayerArgs => if x.2.2.2.1=x.2.1 then
      (if x.2.2.2.2=x.1.1.2 then (rawPairAfterTarget x.2.2.1).1 else (rawPairAfterTarget x.2.2.1).2)
      else x.2.2.1.2.2) :=
    Poly.ite_prop hbranch (Poly.ite_prop htag (Poly.comp Poly.fst hd) (Poly.comp Poly.snd hd)) (by fun_prop)
  exact Poly.comp poly_rawXorNode (Poly.pair hraw hgoal)

private def rawLayer (g : RawExpansion) (p : RawRoots) (b : Bool) (r : RawLayerCoins) : RawMask :=
  [rawLayerMask g p b r false false, rawLayerMask g p b r false true,
    rawLayerMask g p b r true false, rawLayerMask g p b r true true]

@[fun_prop] private theorem poly_rawLayer (g : RawExpansion) (hg : Poly g) :
    Poly (fun x : RawRoots × Bool × RawLayerCoins => rawLayer g x.1 x.2.1 x.2.2) := by
  unfold rawLayer
  have f (b t : Bool) : Poly (fun x : RawRoots × Bool × RawLayerCoins => rawLayerMask g x.1 x.2.1 x.2.2 b t) := by
    let c (b : Bool) : Poly (fun _ : RawRoots × Bool × RawLayerCoins => b) :=
      OAI.MetricKMedian.Binary.Automatic.Poly.const b
    exact Poly.comp (g := fun x : RawRoots × Bool × RawLayerCoins => (x.1,x.2.1,x.2.2,b,t))
      (poly_rawLayerMask g hg) (Poly.pair Poly.fst (Poly.pair (Poly.comp Poly.fst Poly.snd) (Poly.pair
      (Poly.comp Poly.snd Poly.snd) (Poly.pair (c b) (c t)))))
  let nil : Poly (fun _ : RawRoots × Bool × RawLayerCoins => ([] : RawMask)) :=
    OAI.MetricKMedian.Binary.Automatic.Poly.const []
  let add {f : RawRoots × Bool × RawLayerCoins → RawNode}
      {xs : RawRoots × Bool × RawLayerCoins → RawMask} (hf : Poly f) (hxs : Poly xs) :
      Poly (fun x => f x :: xs x) := Poly.comp Poly.list_cons (Poly.pair hf hxs)
  exact add (f false false) (add (f false true) (add (f true false) (add (f true true) nil)))

private def rawDefaultCoins : RawLayerCoins := (([],false),[],([],false))

private def rawRootsAt (roots : RawRoots) (coins : List RawLayerCoins) (j : ℕ) : RawRoots :=
  if j = 0 then roots else rawPairAfterTarget (coins.getD (j-1) rawDefaultCoins)

@[fun_prop] private theorem poly_rawRootsAt :
    Poly (fun x : RawRoots × List RawLayerCoins × ℕ => rawRootsAt x.1 x.2.1 x.2.2) := by
  unfold rawRootsAt
  fun_prop

abbrev MaskGenArgs := RawRoots × List RawLayerCoins × Str

/-- The states at depth j are fixed by the preceding sampled layer, so mask generation
can evaluate all of its transition work using a single list map. -/
def rawGenerateMasks (g : RawExpansion) (x : MaskGenArgs) : List RawMask :=
  (List.range x.2.2.length).map fun j => rawLayer g (rawRootsAt x.1 x.2.1 j)
      (x.2.2.getD j false) (x.2.1.getD j rawDefaultCoins)

@[fun_prop] theorem poly_rawGenerateMasks (g : RawExpansion) (hg : Poly g) :
    Poly (rawGenerateMasks g) := by
  unfold rawGenerateMasks
  let fields (p : MaskGenArgs × ℕ) : RawRoots × Bool × RawLayerCoins :=
    (rawRootsAt p.1.1 p.1.2.1 p.2, p.1.2.2.getD p.2 false, p.1.2.1.getD p.2 rawDefaultCoins)
  have hf : Poly fields := by unfold fields; fun_prop
  have ht : Poly (fun x : MaskGenArgs => List.range x.2.2.length) :=
    Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (Poly.comp Poly.snd Poly.snd)
  exact Poly.list_map (f := fun x j => (fun y : RawRoots × Bool × RawLayerCoins => rawLayer g y.1 y.2.1 y.2.2)
    (fields (x,j))) (Poly.comp (poly_rawLayer g hg) hf) ht

def toRawCoins {n : ℕ} (r : LayerCoins n) : RawLayerCoins :=
  (toRaw r.1, List.ofFn r.2.1, toRaw r.2.2)

private theorem rawLayerMask_roundtrip (g : ExpansionFamily) {n : ℕ} (s t : Node n) (b a tag : Bool)
    (r : LayerCoins n) :
    rawLayerMask (nativeExpand (expansionWord g)) (toRaw s,toRaw t) b (toRawCoins r) a tag =
      toRaw (layer (g n) s t b r a tag) := by
  have hs : nativeExpand (expansionWord g) (toRaw s).1 =
      (toRaw (g n s.1 false), toRaw (g n s.1 true)) := nativeExpand_roundtrip g s.1
  have ht : nativeExpand (expansionWord g) (toRaw t).1 =
      (toRaw (g n t.1 false), toRaw (g n t.1 true)) := nativeExpand_roundtrip g t.1
  have hcoins : rawPairAfterTarget (toRawCoins r) = (toRaw r.1,toRaw (targetRight r)) := rfl
  have hoff : (toRawCoins r).2.2 = toRaw r.2.2 := rfl
  unfold rawLayerMask layer
  dsimp only
  simp only [show (toRaw s).2 = s.2 from rfl]
  by_cases h : tag = s.2
  · cases a <;> cases b <;> simp [h, hs, hcoins, hoff, rawXorNode]
  · cases a <;> cases b <;> simp [h, ht, hcoins, hoff, rawXorNode]

private theorem rawLayer_roundtrip (g : ExpansionFamily) {n : ℕ} (s t : Node n) (b : Bool)
    (r : LayerCoins n) :
    rawLayer (nativeExpand (expansionWord g)) (toRaw s,toRaw t) b (toRawCoins r) =
      toRawMask (layer (g n) s t b r) := by
  simp only [rawLayer, rawLayerMask_roundtrip, toRawMask]

private theorem rawGenerateMasks_cons (g : RawExpansion) (p : RawRoots) (r : RawLayerCoins)
    (rs : List RawLayerCoins) (b : Bool) (bs : Str) :
    rawGenerateMasks g (p, r::rs, b::bs) =
      rawLayer g p b r :: rawGenerateMasks g (rawPairAfterTarget r, rs, bs) := by
  unfold rawGenerateMasks
  simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [rawRootsAt, List.getD_cons_zero]
  congr 1
  apply congrArg (fun f => (List.range bs.length).map f)
  funext j
  cases j <;> simp

/-- The fold-free machine plan generates the same masks as the mathematical fixed-coin
construction whenever the coin list has one entry for each target bit. -/
theorem rawGenerateMasks_roundtrip (g : ExpansionFamily) {n : ℕ} (s t : Node n)
    (word : Str) (coins : List (LayerCoins n)) (h : coins.length = word.length) :
    rawGenerateMasks (nativeExpand (expansionWord g)) ((toRaw s,toRaw t),coins.map toRawCoins,word) =
      (masks (g n) s t word coins).map toRawMask := by
  induction word generalizing s t coins with
  | nil => rfl
  | cons b bs ih =>
    cases coins with
    | nil => simp at h
    | cons r rs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      change rawGenerateMasks _ ((toRaw s,toRaw t),toRawCoins r :: rs.map toRawCoins,b::bs) = _
      rw [rawGenerateMasks_cons, rawLayer_roundtrip]
      change toRawMask (layer (g n) s t b r) ::
        rawGenerateMasks _ ((toRaw r.1,toRaw (targetRight r)),rs.map toRawCoins,bs) = _
      rw [ih _ _ _ h]
      rfl

end TwoKeyTree
end PPSLattice
end FILE_NativeTreeGenerate

section FILE_LWEPublicEntropy
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem map_uniformOfFintype_equiv {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [map_apply_at_of_injective _ _ e.injective,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]

theorem iidVec_uniformOfFintype {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    iidVec (PMF.uniformOfFintype α) n = PMF.uniformOfFintype (Fin n → α) := by
  classical
  induction n with
  | zero =>
    ext w
    simp [iidVec, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    ext w
    rw [iidVec, PMF.bind_apply, tsum_eq_single (w 0)]
    · have hc : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (w 0) : (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm :
          ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons (w 0))) w =
            iidVec (PMF.uniformOfFintype α) n (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w]
        exact map_apply_at_of_injective _ _ hc _
      rw [hm, ih, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv] <;> simp [mul_comm]
    · intro a ha
      have hz : ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons a)) w = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hw
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        apply ha
        simpa only [Fin.cons_zero] using congrFun hv 0
      rw [hz, mul_zero]


end PPSLattice
end FILE_LWEPublicEntropy

section FILE_LWEFairCoinBlocks
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity

theorem uniformDist_support_length (n : ℕ) {xs : Str} (hx : xs ∈ (AvgPHETH.uniformDist n).support) :
    xs.length = n := by
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  simp

theorem uniformDist_zero : AvgPHETH.uniformDist 0 = PMF.pure [] := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype, iidVec, PMF.pure_map]
  rfl

theorem uniformDist_succ (n : ℕ) :
    AvgPHETH.uniformDist (n+1) =
      (PMF.uniformOfFintype Bool).bind fun b => (AvgPHETH.uniformDist n).map (List.cons b) := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype (α:=Bool) (n+1), iidVec, PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp, PMF.map_comp, iidVec_uniformOfFintype]
  congr 1
  funext v
  simp [List.ofFn_succ]

/-- Concatenation of independent fair tapes is uniform on the sum of their lengths. -/
theorem uniformDist_append (m n : ℕ) :
    (AvgPHETH.uniformDist m).bind (fun a => (AvgPHETH.uniformDist n).map (a ++ ·)) =
      AvgPHETH.uniformDist (m+n) := by
  induction m with
  | zero =>
    simp only [uniformDist_zero, Nat.zero_add, PMF.pure_bind, List.nil_append]
    exact PMF.map_id _
  | succ m ih =>
    rw [uniformDist_succ, PMF.bind_bind, Nat.succ_add, uniformDist_succ]
    congr 1
    funext c
    rw [PMF.bind_map, ← ih, PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp]
    rfl

/-- Taking a prefix of a longer fair tape gives exactly the shorter fair-tape law. -/
theorem uniformDist_take (m n : ℕ) (hm : m ≤ n) :
    (AvgPHETH.uniformDist n).map (List.take m) = AvgPHETH.uniformDist m := by
  induction m generalizing n with
  | zero =>
    change (AvgPHETH.uniformDist n).map (Function.const Str []) = AvgPHETH.uniformDist 0
    rw [PMF.map_const, uniformDist_zero]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [uniformDist_succ, uniformDist_succ, PMF.map_bind]
      congr 1
      funext b
      rw [PMF.map_comp, ← ih n (by omega), PMF.map_comp]
      rfl

private theorem pmf_bind_congr_support {α β : Type}
    (p : PMF α) {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, zero_mul, zero_mul]

/-- Split a tape into fixed-size blocks and run one deterministic sampler on
each block, in increasing block order. -/
def sampleFairChunks {α : Type} (g : Str → α) (k : ℕ) : (m : ℕ) → Str → (Fin m → α)
  | 0, _ => Fin.elim0
  | m+1, bits => Fin.cons (g (bits.take k)) (sampleFairChunks g k m (bits.drop k))

/-- A single tape of k*m fair bits provides exactly m independent k-bit
inputs to the deterministic sampler. -/
theorem sampleFairChunks_law {α : Type} (g : Str → α) (k m : ℕ) :
    (AvgPHETH.uniformDist (k*m)).map (sampleFairChunks g k m) =
      iidVec ((AvgPHETH.uniformDist k).map g) m := by
  induction m with
  | zero => simp [sampleFairChunks,iidVec,uniformDist_zero,PMF.pure_map]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*m) k, ← uniformDist_append, PMF.map_bind, iidVec, PMF.bind_map]
    apply pmf_bind_congr_support
    intro a ha
    have hlen := uniformDist_support_length k ha
    rw [PMF.map_comp, ← ih]
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1
    funext b
    change Fin.cons (α:=fun _ : Fin (m+1) => α) (g ((a++b).take k))
      (sampleFairChunks g k m ((a++b).drop k)) =
      Fin.cons (α:=fun _ : Fin (m+1) => α) (g a) (sampleFairChunks g k m b)
    rw [List.take_left' hlen, List.drop_left' hlen]

end PPSLattice
end FILE_LWEFairCoinBlocks

section FILE_UniformLists
set_option autoImplicit false

namespace PPSLattice
namespace UniformCoins

private def consEquiv (α : Type) (n : ℕ) : (Fin (n+1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by simp

/-- Independent finite uniform draws can be packed as one uniformly sampled tuple. -/
theorem independent_map {α β : Type} [Fintype α] [Nonempty α] (f : α → β) (n : ℕ) :
    TwoKeyBundle.independent ((PMF.uniformOfFintype α).map f) n =
      (PMF.uniformOfFintype (Fin n → α)).map (fun c => List.ofFn (f ∘ c)) := by
  induction n with
  | zero =>
    change PMF.pure [] = (PMF.uniformOfFintype (Fin 0 → α)).map (Function.const _ [])
    rw [PMF.map_const]
  | succ n ih =>
    rw [TwoKeyBundle.independent]
    have he : (fun c : Fin (n+1) → α => List.ofFn (f ∘ c)) =
        (fun p : α × (Fin n → α) => f p.1 :: List.ofFn (f ∘ p.2)) ∘ consEquiv α n := by
      funext c
      rw [List.ofFn_succ]
      rfl
    rw [he, ← PMF.map_comp, map_equiv, ← prod]
    rw [ih]
    simp [PMF.map, PMF.bind_bind, Function.comp_def]

end UniformCoins
end PPSLattice
end FILE_UniformLists

section FILE_SEPRFCoinWire
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

private theorem bindOnSupport {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha,zero_mul,zero_mul]

/-- Split a fixed fair tape into independent native subwords and apply each local decoder. -/
theorem fairSplitMap {α β : Type} (a b : ℕ) (f : Str → α) (g : Str → β) :
    (AvgPHETH.uniformDist (a+b)).map (fun w => (f (w.take a),g (w.drop a))) =
      ((AvgPHETH.uniformDist a).map f).bind fun x =>
        ((AvgPHETH.uniformDist b).map g).map (x, ·) := by
  rw [← uniformDist_append,PMF.map_bind,PMF.bind_map]
  apply bindOnSupport
  intro u hu
  have hLen := uniformDist_support_length a hu
  simp only [PMF.map_comp,Function.comp_def]
  congr 1
  funext v
  rw [List.take_left' hLen,List.drop_left' hLen]

/-- Decode an exact node word, padding default fields if called on malformed input. -/
def readRawNode (n : ℕ) (w : Str) : RawNode := (w.take n,(w.drop n).headD false)

@[fun_prop] theorem readRawNode_poly : Poly (fun p : ℕ × Str => readRawNode p.1 p.2) := by
  unfold readRawNode
  simp only [List.headD_eq_getD]
  have hl : Poly (fun p : ℕ × Str => p.2.take p.1) := Poly.comp poly_take (Poly.pair Poly.snd Poly.fst)
  have hr : Poly (fun p : ℕ × Str => p.2.drop p.1) := Poly.comp poly_drop (Poly.pair Poly.snd Poly.fst)
  exact Poly.pair hl (Poly.list_getD_comp false hr (Automatic.Poly.const 0))

private theorem fair_head_one :
    (AvgPHETH.uniformDist 1).map (fun w => w.headD false) = PMF.uniformOfFintype Bool := by
  rw [show (1 : ℕ) = 0+1 by decide,uniformDist_succ,uniformDist_zero,PMF.map_bind]
  simp [PMF.pure_map]

/-- A single fixed-width raw node tape is the canonical encoding of a uniform node. -/
theorem readRawNode_law (n : ℕ) :
    (AvgPHETH.uniformDist (n+1)).map (readRawNode n) = (PMF.uniformOfFintype (Node n)).map toRaw := by
  unfold readRawNode
  have hs := fairSplitMap n 1 (id : Str → Str) (fun w => w.headD false)
  simp only [id_eq,PMF.map_id] at hs
  rw [hs,fair_head_one,AvgPHETH.uniformDist,PMF.bind_map]
  rw [← (UniformCoins.prod (α:=Seed n) (β:=Bool)), PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

/-- Decode the exact two-child challenge without any dependency on the hidden seed. -/
def readRawKids (n : ℕ) (w : Str) : RawNode × RawNode :=
  (readRawNode n (w.take (n+1)),readRawNode n (w.drop (n+1)))

@[fun_prop] theorem readRawKids_poly : Poly (fun p : ℕ × Str => readRawKids p.1 p.2) := by
  unfold readRawKids
  have hLen : Poly (fun p : ℕ × Str => p.1+1) := by fun_prop
  have hl : Poly (fun p : ℕ × Str => p.2.take (p.1+1)) := Poly.comp poly_take (Poly.pair Poly.snd hLen)
  have hr : Poly (fun p : ℕ × Str => p.2.drop (p.1+1)) := Poly.comp poly_drop (Poly.pair Poly.snd hLen)
  exact Poly.pair (Poly.comp readRawNode_poly (Poly.pair Poly.fst hl)) (Poly.comp readRawNode_poly (Poly.pair Poly.fst hr))

private def branchPairEquiv (n : ℕ) : (Bool → Node n) ≃ Node n × Node n where
  toFun q := (q false,q true)
  invFun p := fun b => if b then p.2 else p.1
  left_inv q := by funext b; cases b <;> rfl
  right_inv _ := rfl

/-- Uniform raw expansion words have exactly the typed two-child ideal law. -/
theorem readRawKids_law (n : ℕ) :
    (AvgPHETH.uniformDist (2*(n+1))).map (readRawKids n) =
      (PMF.uniformOfFintype (Bool → Node n)).map (fun q => (toRaw (q false),toRaw (q true))) := by
  unfold readRawKids
  rw [show 2*(n+1) = (n+1)+(n+1) by omega,fairSplitMap,readRawNode_law]
  have he : (fun q : Bool → Node n => (toRaw (q false),toRaw (q true))) =
    (fun p : Node n × Node n => (toRaw p.1,toRaw p.2)) ∘ branchPairEquiv n := rfl
  rw [he,← PMF.map_comp,UniformCoins.map_equiv,← (UniformCoins.prod (α:=Node n) (β:=Node n)),PMF.map_bind,PMF.bind_map]
  simp only [PMF.map_comp]
  rfl

/-- A mask contains four independent nodes in the canonical branch/tag order. -/
def readRawMask (n : ℕ) (w : Str) : RawMask :=
  let p := readRawKids n (w.take (2*(n+1)))
  let q := readRawKids n (w.drop (2*(n+1)))
  [p.1,p.2,q.1,q.2]

@[fun_prop] theorem readRawMask_poly : Poly (fun p : ℕ × Str => readRawMask p.1 p.2) := by
  unfold readRawMask
  dsimp only
  have hLen : Poly (fun p : ℕ × Str => 2*(p.1+1)) := by fun_prop
  have hl : Poly (fun p : ℕ × Str => p.2.take (2*(p.1+1))) := Poly.comp poly_take (Poly.pair Poly.snd hLen)
  have hr : Poly (fun p : ℕ × Str => p.2.drop (2*(p.1+1))) := Poly.comp poly_drop (Poly.pair Poly.snd hLen)
  have l := Poly.comp (f:=fun p : ℕ × Str => readRawKids p.1 p.2) readRawKids_poly (Poly.pair Poly.fst hl)
  have r := Poly.comp (f:=fun p : ℕ × Str => readRawKids p.1 p.2) readRawKids_poly (Poly.pair Poly.fst hr)
  exact Poly.comp (f:=fun p : (RawNode × RawNode) × (RawNode × RawNode) => [p.1.1,p.1.2,p.2.1,p.2.2])
    (by fun_prop) (Poly.pair l r)

private def maskPairEquiv (n : ℕ) : Mask n ≃ (Bool → Node n) × (Bool → Node n) where
  toFun q := (q false,q true)
  invFun p := fun b => if b then p.2 else p.1
  left_inv q := by funext b; cases b <;> rfl
  right_inv _ := rfl

/-- The raw mask parser preserves the exact four independent uniform nodes. -/
theorem readRawMask_law (n : ℕ) :
    (AvgPHETH.uniformDist (4*(n+1))).map (readRawMask n) = (PMF.uniformOfFintype (Mask n)).map toRawMask := by
  let F (p : (RawNode × RawNode) × (RawNode × RawNode)) : RawMask := [p.1.1,p.1.2,p.2.1,p.2.2]
  have hf : readRawMask n = F ∘ (fun w => (readRawKids n (w.take (2*(n+1))),readRawKids n (w.drop (2*(n+1))))) := rfl
  rw [hf,← PMF.map_comp,show 4*(n+1) = 2*(n+1)+2*(n+1) by omega,fairSplitMap,readRawKids_law]
  have he : (toRawMask : Mask n → RawMask) =
      (fun p : (Bool → Node n) × (Bool → Node n) => F ((toRaw (p.1 false),toRaw (p.1 true)),(toRaw (p.2 false),toRaw (p.2 true)))) ∘
        maskPairEquiv n := rfl
  rw [he,← PMF.map_comp,UniformCoins.map_equiv,← (UniformCoins.prod (α:=Bool → Node n) (β:=Bool → Node n))]
  simp [PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def, F]

/-- The correction layer uses an independent known target node, hidden seed and off-path node. -/
def readRawCoin (n : ℕ) (w : Str) : RawLayerCoins :=
  let r := w.drop (n+1)
  (readRawNode n (w.take (n+1)),r.take n,readRawNode n (r.drop n))

@[fun_prop] theorem readRawCoin_poly : Poly (fun p : ℕ × Str => readRawCoin p.1 p.2) := by
  unfold readRawCoin
  dsimp only
  have hLen : Poly (fun p : ℕ × Str => p.1+1) := by fun_prop
  have hl : Poly (fun p : ℕ × Str => p.2.take (p.1+1)) := Poly.comp poly_take (Poly.pair Poly.snd hLen)
  have hr : Poly (fun p : ℕ × Str => p.2.drop (p.1+1)) := Poly.comp poly_drop (Poly.pair Poly.snd hLen)
  exact Poly.pair (Poly.comp readRawNode_poly (Poly.pair Poly.fst hl))
    (Poly.pair (Poly.comp poly_take (Poly.pair hr Poly.fst))
      (Poly.comp readRawNode_poly (Poly.pair Poly.fst (Poly.comp poly_drop (Poly.pair hr Poly.fst)))))

/-- Raw correction coins and typed correction coins are identically distributed. -/
theorem readRawCoin_law (n : ℕ) :
    (AvgPHETH.uniformDist ((n+1)+n+(n+1))).map (readRawCoin n) =
      (PMF.uniformOfFintype (LayerCoins n)).map toRawCoins := by
  unfold readRawCoin
  dsimp only
  have hs := fairSplitMap n (n+1) (id : Str → Str) (readRawNode n)
  simp only [id_eq,PMF.map_id] at hs
  rw [Nat.add_assoc,fairSplitMap (n+1) (n+(n+1)) (readRawNode n) (fun w => (w.take n,readRawNode n (w.drop n))),
    hs,readRawNode_law,AvgPHETH.uniformDist]
  rw [← (UniformCoins.prod (α:=Node n) (β:=Seed n × Node n)), ← (UniformCoins.prod (α:=Seed n) (β:=Node n))]
  simp [PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,toRawCoins]

private theorem singleFair : AvgPHETH.uniformDist 1 = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
  rw [show (1 : ℕ) = 0+1 by decide,uniformDist_succ,uniformDist_zero]
  simp only [PMF.pure_map]
  rfl

private theorem nodeWord_uniform (n : ℕ) : (PMF.uniformOfFintype (Node n)).map nodeWord = AvgPHETH.uniformDist (n+1) := by
  rw [← (UniformCoins.prod (α:=Seed n) (β:=Bool)),PMF.map_bind,← uniformDist_append,singleFair,AvgPHETH.uniformDist]
  simp [PMF.map_comp,PMF.bind_map,Function.comp_def,nodeWord]

/-- The ideal two-node challenge word has the exact fair-bit distribution. -/
def kidsWord {n : ℕ} (raw : Bool → Node n) : Str := nodeWord (raw false) ++ nodeWord (raw true)

theorem kidsWord_uniform (n : ℕ) : (PMF.uniformOfFintype (Bool → Node n)).map kidsWord = AvgPHETH.uniformDist (2*(n+1)) := by
  have h : (kidsWord : (Bool → Node n) → Str) =
      (fun p : Node n × Node n => nodeWord p.1 ++ nodeWord p.2) ∘ branchPairEquiv n := rfl
  rw [h,← PMF.map_comp,UniformCoins.map_equiv,← (UniformCoins.prod (α:=Node n) (β:=Node n)),
    show 2*(n+1) = (n+1)+(n+1) by omega,← uniformDist_append,← nodeWord_uniform,PMF.map_bind,PMF.bind_map]
  simp only [PMF.map_comp,Function.comp_def]

theorem readRawNode_nodeWord {n : ℕ} (p : Node n) : readRawNode n (nodeWord p) = toRaw p := by
  unfold readRawNode nodeWord toRaw
  rw [List.take_left' List.length_ofFn,List.drop_left' List.length_ofFn]
  rfl

theorem readRawKids_kidsWord {n : ℕ} (p : Bool → Node n) :
    readRawKids n (kidsWord p) = (toRaw (p false),toRaw (p true)) := by
  unfold readRawKids kidsWord
  rw [List.take_left' (nodeWord_length _),List.drop_left' (nodeWord_length _),readRawNode_nodeWord,readRawNode_nodeWord]

theorem expansionWord_kidsWord (g : ExpansionFamily) {n : ℕ} (h : Seed n) :
    expansionWord g (List.ofFn h) = kidsWord (g n h) := by
  unfold expansionWord kidsWord
  generalize hRep : List.ofFn h = w
  have hl : w.length = n := by rw [← hRep,List.length_ofFn]
  subst n
  have hh : (fun i : Fin w.length => w.getD i.val false) = h := by
    funext i
    calc
      w.getD i.val false = (List.ofFn h).getD i.val false := congrArg (fun w : Str => w.getD i.val false) hRep.symm
      _ = h i := by
        rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  rw [hh]

end PPSLattice.TwoKeyTree
end FILE_SEPRFCoinWire

section FILE_TwoKeyHybridLayer
set_option autoImplicit false

namespace PPSLattice
namespace TwoKeyTree

variable {n : ℕ}

/-- Four sampled nodes in target-known, off-target-known, target-hidden, off-target-hidden order. -/
abbrev LayerQuad (n : ℕ) := Node n × Node n × Node n × Node n

private theorem xorNode_cancel_left (a b : Node n) : xorNode a (xorNode a b) = b := by
  apply Prod.ext
  · funext i
    change xor (a.1 i) (xor (a.1 i) (b.1 i)) = b.1 i
    cases a.1 i <;> cases b.1 i <;> rfl
  · change xor a.2 (xor a.2 b.2) = b.2
    cases a.2 <;> cases b.2 <;> rfl

private theorem xorNode_cancel_right (a b : Node n) : xorNode (xorNode a b) b = a := by
  apply Prod.ext
  · funext i
    change xor (xor (a.1 i) (b.1 i)) (b.1 i) = a.1 i
    cases a.1 i <;> cases b.1 i <;> rfl
  · change xor (xor a.2 b.2) b.2 = a.2
    cases a.2 <;> cases b.2 <;> rfl

/-- When the hidden tree's two expansions are replaced by fresh independent nodes,
the four resulting masks are an invertible transform of four uniform nodes.
`targetSeed` may be fixed because the hidden expansion on that edge is itself uniform. -/
def uniformizedMasks (knownTarget knownOff : Node n) (targetSeed : Seed n) : LayerQuad n ≃ LayerQuad n where
  toFun c := (xorNode knownTarget c.1, xorNode knownOff c.2.1,
    xorNode c.2.2.1 (targetSeed,!c.1.2), xorNode c.2.2.2 c.2.1)
  invFun m :=
    let dt := xorNode knownTarget m.1
    let df := xorNode knownOff m.2.1
    (dt, df, xorNode m.2.2.1 (targetSeed,!dt.2), xorNode m.2.2.2 df)
  left_inv c := by simp [xorNode_cancel_right]
  right_inv m := by simp [xorNode_cancel_right]

/-- Place the four canonical mask positions at the correct branch and parent-tag indices. -/
def layerMaskReindex (target knownTag : Bool) : LayerQuad n ≃ Mask n where
  toFun m := fun branch tag => if branch = target then
    (if tag = knownTag then m.1 else m.2.2.1) else (if tag = knownTag then m.2.1 else m.2.2.2)
  invFun m := (m target knownTag, m (!target) knownTag, m target (!knownTag), m (!target) (!knownTag))
  left_inv m := by cases target <;> cases knownTag <;> rfl
  right_inv m := by funext a b; cases a <;> cases b <;> cases target <;> cases knownTag <;> rfl

/-- Conditional on the given state and target, the idealized four-mask word is exactly uniform. -/
theorem uniformized_layer_law (knownTarget knownOff : Node n) (targetSeed : Seed n)
    (branch knownTag : Bool) :
    (PMF.uniformOfFintype (LayerQuad n)).map
      ((uniformizedMasks knownTarget knownOff targetSeed).trans (layerMaskReindex branch knownTag)) =
        PMF.uniformOfFintype (Mask n) :=
  UniformCoins.map_equiv _

/-- The ideal stateful mask walk after every hidden expansion has been replaced. -/
noncomputable def idealMaskedTrace (g : Expand n) (hiddenTargetSeed : Seed n) (known : Node n) :
    QAlgorithms.Complexity.Str → PMF (List (Mask n))
  | [] => PMF.pure []
  | b :: tail =>
    ((PMF.uniformOfFintype (LayerQuad n)).map
      ((uniformizedMasks (g known.1 b) (g known.1 (!b)) hiddenTargetSeed).trans
        (layerMaskReindex b known.2))).bind fun m =>
          (idealMaskedTrace g hiddenTargetSeed (step g known m b) tail).map (m :: ·)

/-- The terminal hybrid generates an honest mask list exactly, even though its visible
state depends on the previously generated masks. -/
theorem idealMaskedTrace_law (g : Expand n) (hiddenTargetSeed : Seed n) (known : Node n)
    (target : QAlgorithms.Complexity.Str) :
    idealMaskedTrace g hiddenTargetSeed known target =
      TwoKeyBundle.independent (PMF.uniformOfFintype (Mask n)) target.length := by
  induction target generalizing known with
  | nil => rfl
  | cons b tail ih =>
    simp only [idealMaskedTrace, uniformized_layer_law, ih, List.length_cons, TwoKeyBundle.independent]

/-- Build one mask layer when the hidden expansion is supplied externally. This is the
map used at a single PRG hybrid boundary. -/
def layerWithHiddenExpansion (g : Expand n) (known : Node n) (target : Bool)
    (hiddenRaw : Bool → Node n) (coins : LayerCoins n) : Mask n :=
  ((uniformizedMasks (g known.1 target) (g known.1 (!target)) coins.2.1).trans
    (layerMaskReindex target known.2))
    (coins.1, coins.2.2, hiddenRaw target, hiddenRaw (!target))

/-- With the real hidden expansion, the externally supplied layer is literally the key
sampler's original correction-word computation. -/
theorem layerWithHiddenExpansion_real (g : Expand n) (known hidden : Node n)
    (h : known.2 ≠ hidden.2) (target : Bool) (coins : LayerCoins n) :
    layerWithHiddenExpansion g known target (g hidden.1) coins = layer g known hidden target coins := by
  funext a t
  have htag : (!known.2) = hidden.2 := by cases hk : known.2 <;> cases hh : hidden.2 <;> simp_all
  by_cases h1 : a = target
  · subst a
    by_cases h2 : t = known.2
    · simp [layerWithHiddenExpansion, uniformizedMasks, layerMaskReindex, layer, h2]
    · simp [layerWithHiddenExpansion, uniformizedMasks, layerMaskReindex, layer, h2, targetRight]
  · have hna : a = !target := by cases a <;> cases target <;> simp_all
    rw [hna]
    have hnt : (!target) ≠ target := by cases target <;> decide
    by_cases h2 : t = known.2
    · simp [layerWithHiddenExpansion, uniformizedMasks, layerMaskReindex, layer, h2, hnt]
    · simp [layerWithHiddenExpansion, uniformizedMasks, layerMaskReindex, layer, h2, hnt]

/-- The mask and fresh hidden seed are jointly uniform after an ideal layer. This supplies
independence of the next hidden seed from the emitted ideal prefix. -/
theorem uniformized_layer_with_seed (knownTarget knownOff : Node n) (branch knownTag : Bool) :
    (PMF.uniformOfFintype (LayerQuad n × Seed n)).map (fun p =>
      (((uniformizedMasks knownTarget knownOff p.2).trans (layerMaskReindex branch knownTag)) p.1,p.2)) =
        PMF.uniformOfFintype (Mask n × Seed n) := by
  let e (s : Seed n) := (uniformizedMasks knownTarget knownOff s).trans (layerMaskReindex branch knownTag)
  let f : LayerQuad n × Seed n ≃ Mask n × Seed n :=
    ⟨fun p => (e p.2 p.1,p.2), fun p => ((e p.2).symm p.1,p.2),
      fun p => by simp, fun p => by simp⟩
  exact UniformCoins.map_equiv f

end TwoKeyTree
end PPSLattice
end FILE_TwoKeyHybridLayer

section FILE_SEPRFTreeHybridLaw
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity

variable {n : ℕ}

private theorem layer_coin_update (g : Expand n) (s : Node n) (b : Bool) (raw : Bool → Node n)
    (r : LayerCoins n) : step g s (layerWithHiddenExpansion g s b raw r) b = r.1 := by
  rcases s with ⟨u,t⟩
  rcases r with ⟨v,h,o⟩
  apply Prod.ext
  · funext i
    have hf := congrFun (show (layerWithHiddenExpansion g (u,t) b raw (v,h,o) b t).1 =
        (xorNode (g u b) v).1 from by simp [layerWithHiddenExpansion,uniformizedMasks,layerMaskReindex]) i
    change xor ((g u b).1 i) ((layerWithHiddenExpansion g (u,t) b raw (v,h,o) b t).1 i) = v.1 i
    rw [hf]
    change xor ((g u b).1 i) (xor ((g u b).1 i) (v.1 i)) = _
    cases (g u b).1 i <;> cases v.1 i <;> rfl
  · have ht : (layerWithHiddenExpansion g (u,t) b raw (v,h,o) b t).2 =
        (xorNode (g u b) v).2 := by simp [layerWithHiddenExpansion,uniformizedMasks,layerMaskReindex]
    change xor (g u b).2 (layerWithHiddenExpansion g (u,t) b raw (v,h,o) b t).2 = _
    rw [ht]
    change xor (g u b).2 (xor (g u b).2 v.2) = _
    cases (g u b).2 <;> cases v.2 <;> rfl

/-- The exact real suffix preserves the implicit opposite tag of the fresh hidden seed. -/
noncomputable def realSuffix (g : Expand n) (s : Node n) (hidden : Seed n) : Str → PMF (List (Mask n))
  | [] => PMF.pure []
  | b::bs => (PMF.uniformOfFintype (LayerCoins n)).bind fun r =>
      (realSuffix g r.1 r.2.1 bs).map
        (layerWithHiddenExpansion g s b (g hidden) r :: ·)

/-- The first k layers are ideal. The remaining layers use the hidden expansion. -/
noncomputable def mixedSuffix (g : Expand n) : ℕ → Node n → Seed n → Str → PMF (List (Mask n))
  | 0, s, h, bs => realSuffix g s h bs
  | _+1, _, _, [] => PMF.pure []
  | k+1, s, _, b::bs => (PMF.uniformOfFintype (Mask n)).bind fun m =>
      (PMF.uniformOfFintype (Seed n)).bind fun h =>
        (mixedSuffix g k (step g s m b) h bs).map (m :: ·)

/-- At one chosen boundary the hidden expansion is replaced by an input word. -/
noncomputable def suppliedSuffix (g : Expand n) (raw : Bool → Node n) : ℕ → Node n → Str → PMF (List (Mask n))
  | _, _, [] => PMF.pure []
  | 0, s, b::bs => (PMF.uniformOfFintype (LayerCoins n)).bind fun r =>
      (realSuffix g r.1 r.2.1 bs).map (layerWithHiddenExpansion g s b raw r :: ·)
  | k+1, s, b::bs => (PMF.uniformOfFintype (Mask n)).bind fun m =>
      (suppliedSuffix g raw k (step g s m b) bs).map (m :: ·)

/-- Original paired mask suffix as one independent list of layer coins, with every
fresh opposite-tag state threaded by the defining corrector. -/
theorem realSuffix_eq_masks (g : Expand n) (s : Node n) (h : Seed n) (bs : Str) :
    realSuffix g s h bs =
      (TwoKeyBundle.independent (PMF.uniformOfFintype (LayerCoins n)) bs.length).map
        (masks g s (h,!s.2) bs) := by
  induction bs generalizing s h with
  | nil => simp [realSuffix,TwoKeyBundle.independent,PMF.pure_map,masks]
  | cons b bs ih =>
      have htag : s.2 ≠ (h,!s.2).2 := by change s.2 ≠ !s.2; cases s.2 <;> simp
      simp only [realSuffix,ih,List.length_cons,TwoKeyBundle.independent,
        PMF.map_bind,PMF.map_comp,Function.comp_apply,masks,List.headD_cons,List.tail_cons]
      apply congrArg (fun f => (PMF.uniformOfFintype (LayerCoins n)).bind f)
      funext r
      rw [layerWithHiddenExpansion_real g s (h,!s.2) htag]
      rfl

/-- A supplied honest expansion at degree k implements the k-th mixed suffix.
The unused hidden seeds of earlier ideal layers integrate out. -/
theorem suppliedSuffix_real (g : Expand n) (k : ℕ) (s : Node n) (bs : Str) :
    (PMF.uniformOfFintype (Seed n)).bind (fun h => suppliedSuffix g (g h) k s bs) =
      (PMF.uniformOfFintype (Seed n)).bind (fun h => mixedSuffix g k s h bs) := by
  induction k generalizing s bs with
  | zero => cases bs <;> rfl
  | succ k ih =>
    cases bs with
    | nil => simp [mixedSuffix,suppliedSuffix]
    | cons b bs =>
      simp only [suppliedSuffix,mixedSuffix,PMF.bind_const,PMF.map_bind,PMF.bind_bind]
      rw [PMF.bind_comm]
      apply congrArg (fun f => (PMF.uniformOfFintype (Mask n)).bind f)
      funext m
      simpa only [PMF.map_bind] using congrArg (fun p : PMF (List (Mask n)) => p.map (m :: ·))
        (ih (step g s m b) bs)

private def idealLayerCoinEquiv (b : Bool) :
    (LayerCoins n × (Bool → Node n)) ≃ (LayerQuad n × Seed n) where
  toFun x := ((x.1.1,x.1.2.2,x.2 b,x.2 (!b)),x.1.2.1)
  invFun x := ((x.1.1,x.2,x.1.2.1),fun a => if a=b then x.1.2.2.1 else x.1.2.2.2)
  left_inv x := by
    apply Prod.ext
    · rfl
    · funext a
      cases a <;> cases b <;> rfl
  right_inv x := by cases b <;> simp

private theorem idealLayerPair (g : Expand n) (s : Node n) (b : Bool) :
    (PMF.uniformOfFintype (LayerCoins n × (Bool → Node n))).map
      (fun x => (layerWithHiddenExpansion g s b x.2 x.1,x.1.2.1)) =
        PMF.uniformOfFintype (Mask n × Seed n) := by
  have h : (fun x : LayerCoins n × (Bool → Node n) =>
      (layerWithHiddenExpansion g s b x.2 x.1,x.1.2.1)) =
      (fun x : LayerQuad n × Seed n =>
        (((uniformizedMasks (g s.1 b) (g s.1 (!b)) x.2).trans (layerMaskReindex b s.2)) x.1,x.2)) ∘
        idealLayerCoinEquiv b := rfl
  rw [h,← PMF.map_comp,UniformCoins.map_equiv,uniformized_layer_with_seed]

/-- A uniform fixed-width expansion makes exactly the next mixed suffix.
The new hidden seed is independent of the mask and of the prior ideal prefix. -/
theorem suppliedSuffix_ideal (g : Expand n) (k : ℕ) (s : Node n) (bs : Str) :
    (PMF.uniformOfFintype (Bool → Node n)).bind (fun raw => suppliedSuffix g raw k s bs) =
      (PMF.uniformOfFintype (Seed n)).bind (fun h => mixedSuffix g (k+1) s h bs) := by
  induction k generalizing s bs with
  | zero =>
    cases bs with
    | nil => simp [suppliedSuffix,mixedSuffix]
    | cons b bs =>
      simp only [suppliedSuffix,mixedSuffix,PMF.bind_const]
      let finish (m : Mask n × Seed n) : PMF (List (Mask n)) :=
        (realSuffix g (step g s m.1 b) m.2 bs).map (m.1 :: ·)
      have h₁ : (PMF.uniformOfFintype (Bool → Node n)).bind (fun raw =>
          (PMF.uniformOfFintype (LayerCoins n)).bind fun r =>
            (realSuffix g r.1 r.2.1 bs).map (layerWithHiddenExpansion g s b raw r :: ·)) =
          ((PMF.uniformOfFintype (LayerCoins n × (Bool → Node n))).map
            (fun x => (layerWithHiddenExpansion g s b x.2 x.1,x.1.2.1))).bind finish := by
        rw [← (UniformCoins.prod (α:=LayerCoins n) (β:=Bool → Node n))]
        simp only [PMF.bind_map,PMF.bind_bind]
        rw [PMF.bind_comm]
        apply congrArg (fun f => (PMF.uniformOfFintype (LayerCoins n)).bind f)
        funext r
        apply congrArg (fun f => (PMF.uniformOfFintype (Bool → Node n)).bind f)
        funext raw
        simp only [Function.comp_def,finish,layer_coin_update]
      rw [h₁,idealLayerPair,← (UniformCoins.prod (α:=Mask n) (β:=Seed n)),PMF.bind_bind]
      simp [PMF.bind_map,finish,Function.comp_def]
  | succ k ih =>
    cases bs with
    | nil => simp [mixedSuffix,suppliedSuffix]
    | cons b bs =>
      simp only [suppliedSuffix,mixedSuffix,PMF.bind_const]
      rw [PMF.bind_comm]
      apply congrArg (fun f => (PMF.uniformOfFintype (Mask n)).bind f)
      funext m
      simpa only [PMF.map_bind] using congrArg (fun p : PMF (List (Mask n)) => p.map (m :: ·))
        (ih (step g s m b) bs)

/-- The last mixed suffix contains independent uniformly sampled mask words. -/
theorem mixedSuffix_terminal (g : Expand n) (k : ℕ) (s : Node n) (h : Seed n) (bs : Str)
    (hk : bs.length ≤ k) : mixedSuffix g k s h bs =
      TwoKeyBundle.independent (PMF.uniformOfFintype (Mask n)) bs.length := by
  induction bs generalizing s h k with
  | nil => cases k <;> rfl
  | cons b bs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hk' : bs.length ≤ k := by simpa using hk
      simp [mixedSuffix,TwoKeyBundle.independent,fun s h => ih k s h hk']

end PPSLattice.TwoKeyTree
end FILE_SEPRFTreeHybridLaw

section FILE_SEPRFTreeFiniteTrace
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity

variable {n : ℕ}

private def zeroMask : Mask n := fun _ _ => (fun _ => false,false)
private def zeroCoin : LayerCoins n := ((fun _ => false,false),fun _ => false,(fun _ => false,false))

/-- Deterministic trace with one supplied challenge and preallocated coins for
both kinds of mask at each depth. Ideal prefix layers discard their real coins. -/
def suppliedMasks (g : Expand n) (raw : Bool → Node n) :
    ℕ → Node n → Str → List (Mask n) → List (LayerCoins n) → List (Mask n)
  | _,_,[],_,_ => []
  | 0,s,b::bs,_,cs =>
      let r := cs.headD zeroCoin
      layerWithHiddenExpansion g s b raw r :: masks g r.1 (targetRight r) bs cs.tail
  | k+1,s,b::bs,ms,cs =>
      let m := ms.headD zeroMask
      m :: suppliedMasks g raw k (step g s m b) bs ms.tail cs.tail

/-- The two fixed tapes realize the full exact supplied suffix law. -/
theorem suppliedMasks_law (g : Expand n) (raw : Bool → Node n) (k : ℕ) (s : Node n) (bs : Str) :
    ((TwoKeyBundle.independent (PMF.uniformOfFintype (Mask n)) bs.length).bind fun ms =>
      (TwoKeyBundle.independent (PMF.uniformOfFintype (LayerCoins n)) bs.length).map
        (suppliedMasks g raw k s bs ms)) = suppliedSuffix g raw k s bs := by
  induction k generalizing s bs with
  | zero =>
    cases bs with
    | nil => simp [TwoKeyBundle.independent,suppliedMasks,suppliedSuffix,PMF.pure_map]
    | cons b bs =>
      simp only [List.length_cons,TwoKeyBundle.independent,PMF.map_bind,PMF.map_comp,
        PMF.bind_bind,PMF.bind_map,suppliedSuffix]
      simp only [Function.comp_def,suppliedMasks,List.headD_cons,List.tail_cons,PMF.bind_const]
      apply congrArg (fun f => (PMF.uniformOfFintype (LayerCoins n)).bind f)
      funext r
      have hr := realSuffix_eq_masks g r.1 r.2.1 bs
      rw [hr,PMF.map_comp]
      rfl
  | succ k ih =>
    cases bs with
    | nil => simp [TwoKeyBundle.independent,suppliedMasks,suppliedSuffix,PMF.pure_map]
    | cons b bs =>
      simp only [List.length_cons,TwoKeyBundle.independent,PMF.bind_bind,PMF.bind_map,
        PMF.map_bind,PMF.map_comp,Function.comp_def,suppliedMasks,List.headD_cons,List.tail_cons,suppliedSuffix]
      apply congrArg (fun f => (PMF.uniformOfFintype (Mask n)).bind f)
      funext m
      have hh (ms : List (Mask n)) : (PMF.uniformOfFintype (LayerCoins n)).bind
          (fun _ => (TwoKeyBundle.independent (PMF.uniformOfFintype (LayerCoins n)) bs.length).map
            (fun cs => m :: suppliedMasks g raw k (step g s m b) bs ms cs)) = _ := PMF.bind_const _ _
      simp only [PMF.bind_const]
      rw [← ih (step g s m b) bs,PMF.map_bind]
      simp only [PMF.map_comp,Function.comp_def]

/-- Split at the mathematical boundary using list operations, to implement the
random trace with the existing bounded native follow and real mask programs. -/
theorem suppliedMasks_split (g : Expand n) (raw : Bool → Node n) (k : ℕ) (s : Node n) (bs : Str)
    (ms : List (Mask n)) (cs : List (LayerCoins n)) (hm : bs.length ≤ ms.length) (hc : bs.length ≤ cs.length) :
    suppliedMasks g raw k s bs ms cs =
      let ms' := ms.take (min k bs.length)
      let s' := follow g s ms' (bs.take k)
      match bs.drop k,cs.drop k with
      | b::tail,r::rs => ms' ++ (layerWithHiddenExpansion g s' b raw r :: masks g r.1 (targetRight r) tail rs)
      | _,_ => ms' := by
  induction k generalizing s bs ms cs with
  | zero =>
    cases bs with
    | nil => simp [suppliedMasks]
    | cons b bs =>
      cases cs with
      | nil => simp at hc
      | cons r rs => rfl
  | succ k ih =>
    cases bs with
    | nil => simp [suppliedMasks]
    | cons b bs =>
      cases ms with
      | nil => simp at hm
      | cons m ms =>
        cases cs with
        | nil => simp at hc
        | cons r rs =>
          simp only [List.length_cons,Nat.succ_le_succ_iff] at hm hc
          have hmin : min (k+1) (bs.length+1) = min k bs.length + 1 := by omega
          simp only [suppliedMasks,List.headD_cons,List.tail_cons,List.length_cons,hmin,List.take_succ_cons,
            List.drop_succ_cons,follow]
          rw [ih _ _ _ _ hm hc]
          cases bs.drop k <;> cases rs.drop k <;> rfl

end PPSLattice.TwoKeyTree
end FILE_SEPRFTreeFiniteTrace

section FILE_SEPRFTreeBoundaryMachine
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

abbrev BoundaryKids := RawNode × RawNode
abbrev BoundaryArgs := RawNode × Bool × BoundaryKids × RawLayerCoins

private def selectBranch (raw : BoundaryKids) (b : Bool) : RawNode := if b then raw.2 else raw.1

@[local fun_prop] private theorem selectBranch_poly : Poly (fun z : BoundaryKids × Bool => selectBranch z.1 z.2) := by
  unfold selectBranch
  fun_prop

private def boundaryXor (a b : RawNode) : RawNode := (rawXor a.1 b.1,xor a.2 b.2)

@[local fun_prop] private theorem boundaryXor_poly : Poly (fun p : RawNode × RawNode => boundaryXor p.1 p.2) := by
  have hx : Poly (fun p : Bool × Bool => xor p.1 p.2) := ⟨PolyProgram.boolXor⟩
  exact Poly.pair
    (Poly.comp (f:=fun p : Str × Str => rawXor p.1 p.2) (g:=fun p : RawNode × RawNode => (p.1.1,p.2.1)) poly_rawXor (by fun_prop))
    (Poly.comp (f:=fun p : Bool × Bool => xor p.1 p.2) (g:=fun p : RawNode × RawNode => (p.1.2,p.2.2)) hx (by fun_prop))

private def boundaryCell (g : RawExpansion) (x : BoundaryArgs) (a tag : Bool) : RawNode :=
  let r := x.2.2.2
  let known := tag = x.1.2
  let src := selectBranch (if known then g x.1.1 else x.2.2.1) a
  let dst := if a = x.2.1 then (if known then r.1 else (r.2.1,!r.1.2)) else r.2.2
  boundaryXor src dst

private theorem boundaryCell_poly (g : RawExpansion) (hg : Poly g) (a tag : Bool) :
    Poly (fun x : BoundaryArgs => boundaryCell g x a tag) := by
  unfold boundaryCell
  dsimp only
  have hEq : Poly (fun p : Bool × Bool => decide (p.1=p.2)) := ⟨PolyProgram.boolEq⟩
  have hc : Poly (fun x : BoundaryArgs => decide (tag=x.1.2)) := Poly.comp (g:=fun x : BoundaryArgs => (tag,x.1.2)) hEq (by fun_prop)
  have ha : Poly (fun x : BoundaryArgs => decide (a=x.2.1)) := Poly.comp (g:=fun x : BoundaryArgs => (a,x.2.1)) hEq (by fun_prop)
  have hSrc := Poly.ite_prop hc
    (Poly.comp (f:=g) hg (show Poly (fun x : BoundaryArgs => x.1.1) by fun_prop))
    (show Poly (fun x : BoundaryArgs => x.2.2.1) by fun_prop)
  have hs := Poly.comp selectBranch_poly (Poly.pair hSrc (Automatic.Poly.const a))
  have hDest : Poly (fun x : BoundaryArgs => if a = x.2.1 then
    (if tag=x.1.2 then x.2.2.2.1 else (x.2.2.2.2.1,!x.2.2.2.1.2)) else x.2.2.2.2.2) :=
      Poly.ite_prop ha (Poly.ite_prop hc (by fun_prop) (by fun_prop)) (by fun_prop)
  exact Poly.comp boundaryXor_poly (Poly.pair hs hDest)

/-- Raw boundary cells use the challenge only at the hidden tag, even if the
visible and hidden seeds happen to coincide. -/
def boundaryMask (g : RawExpansion) (x : BoundaryArgs) : RawMask :=
  [boundaryCell g x false false,boundaryCell g x false true,
    boundaryCell g x true false,boundaryCell g x true true]

@[fun_prop] theorem boundaryMask_poly (g : RawExpansion) (hg : Poly g) : Poly (boundaryMask g) := by
  unfold boundaryMask
  exact Poly.comp Poly.list_cons (Poly.pair (boundaryCell_poly g hg false false)
    (Poly.comp Poly.list_cons (Poly.pair (boundaryCell_poly g hg false true)
      (Poly.comp Poly.list_cons (Poly.pair (boundaryCell_poly g hg true false)
        (Poly.comp Poly.list_cons (Poly.pair (boundaryCell_poly g hg true true) (Automatic.Poly.const []))))))))

private theorem suppliedLayer_cell {n : ℕ} (g : Expand n) (s : Node n) (b : Bool)
    (raw : Bool → Node n) (r : LayerCoins n) (a tag : Bool) :
    layerWithHiddenExpansion g s b raw r a tag =
      xorNode (if tag=s.2 then g s.1 a else raw a)
        (if a=b then (if tag=s.2 then r.1 else targetRight r) else r.2.2) := by
  cases a <;> cases b <;> cases tag <;> rcases s with ⟨s,t⟩ <;> cases t <;> rfl

/-- Native supplied-layer wire agrees with the typed honest or random challenge layer. -/
theorem boundaryMask_roundtrip (g : ExpansionFamily) {n : ℕ} (s : Node n) (b : Bool)
    (raw : Bool → Node n) (r : LayerCoins n) :
    boundaryMask (nativeExpand (expansionWord g)) (toRaw s,b,(toRaw (raw false),toRaw (raw true)),toRawCoins r) =
      toRawMask (layerWithHiddenExpansion (g n) s b raw r) := by
  have h (a tag : Bool) : boundaryCell (nativeExpand (expansionWord g))
      (toRaw s,b,(toRaw (raw false),toRaw (raw true)),toRawCoins r) a tag =
      toRaw (layerWithHiddenExpansion (g n) s b raw r a tag) := by
    rw [suppliedLayer_cell,toRaw_xorNode]
    unfold boundaryCell boundaryXor
    dsimp only
    rw [show (toRaw s).1 = List.ofFn s.1 from rfl,nativeExpand_roundtrip]
    cases a <;> by_cases ht : tag = s.2 <;> by_cases hb : false = b <;>
      simp [selectBranch,ht,hb, toRaw, toRawCoins,targetRight] <;> cases b <;> simp_all
  simp only [boundaryMask,toRawMask,h]

end PPSLattice.TwoKeyTree
end FILE_SEPRFTreeBoundaryMachine

section FILE_SEPRFTreeTraceMachine
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

abbrev RawTraceArgs := RawNode × ℕ × Str × BoundaryKids × List RawMask × List RawLayerCoins

private def defaultLayers : RawLayerCoins := (([],false),[],([],false))
private def tracePrefix (p : RawTraceArgs) := p.2.2.2.2.1.take (min p.2.1 p.2.2.1.length)
private def tracePath (p : RawTraceArgs) := p.2.2.1.take p.2.1
private def traceCoin (p : RawTraceArgs) := p.2.2.2.2.2.getD p.2.1 defaultLayers

@[local fun_prop] private theorem tracePrefix_poly : Poly tracePrefix := by
  unfold tracePrefix
  have h : Poly (fun p : RawTraceArgs => min p.2.1 p.2.2.1.length) := by simp only [min_def]; fun_prop
  exact Poly.comp poly_take (Poly.pair (by fun_prop) h)

@[local fun_prop] private theorem tracePath_poly : Poly tracePath := by
  unfold tracePath
  exact Poly.comp poly_take (Poly.pair (by fun_prop) (by fun_prop))
@[local fun_prop] private theorem traceCoin_poly : Poly traceCoin := by unfold traceCoin; fun_prop

private def traceBoundary (g : RawExpansion) (p : RawTraceArgs) : BoundaryArgs :=
  (rawFollow g p.1 (tracePrefix p) (tracePath p),p.2.2.1.getD p.2.1 false,p.2.2.2.1,traceCoin p)

private def traceRest (p : RawTraceArgs) : MaskGenArgs :=
  let r := traceCoin p
  ((r.1,(r.2.1,!r.1.2)),p.2.2.2.2.2.drop (p.2.1+1),p.2.2.1.drop (p.2.1+1))

private theorem traceBoundary_poly (g : RawExpansion) (hg : Poly g) : Poly (traceBoundary g) := by
  unfold traceBoundary
  have h := Poly.comp (f:=fun x : RawNode × List RawMask × Str => rawFollow g x.1 x.2.1 x.2.2)
    (poly_rawFollow g hg) (show Poly (fun x : RawTraceArgs => (x.1,tracePrefix x,tracePath x)) by fun_prop)
  exact Poly.pair h (by fun_prop)

@[local fun_prop] private theorem traceRest_poly : Poly traceRest := by
  unfold traceRest
  dsimp only
  have hi : Poly (fun p : RawTraceArgs => p.2.1+1) := by fun_prop
  have hc : Poly (fun p : RawTraceArgs => ((traceCoin p).1,(traceCoin p).2.1,!(traceCoin p).1.2)) := by fun_prop
  exact Poly.pair hc (Poly.pair (Poly.comp poly_drop (Poly.pair (by fun_prop) hi))
    (Poly.comp poly_drop (Poly.pair (by fun_prop) hi)))

/-- Native fixed-trace implementation with one externally supplied two-child expansion. -/
def rawSuppliedMasks (g : RawExpansion) (p : RawTraceArgs) : List RawMask :=
  if p.2.1 < p.2.2.1.length then
    tracePrefix p ++ boundaryMask g (traceBoundary g p) :: rawGenerateMasks g (traceRest p)
  else tracePrefix p

@[fun_prop] theorem rawSuppliedMasks_poly (g : RawExpansion) (hg : Poly g) : Poly (rawSuppliedMasks g) := by
  unfold rawSuppliedMasks
  have hb := Poly.comp (f:=boundaryMask g) (boundaryMask_poly g hg) (traceBoundary_poly g hg)
  have hr := Poly.comp (f:=rawGenerateMasks g) (poly_rawGenerateMasks g hg) traceRest_poly
  have hc := Poly.comp Poly.list_cons (Poly.pair hb hr)
  exact Poly.ite_prop (by fun_prop) (Poly.comp Poly.list_append (Poly.pair tracePrefix_poly hc)) tracePrefix_poly

/-- The native path clips the prefix at the actual target length and agrees with
the typed trace on every fully allocated finite tape. -/
theorem rawSuppliedMasks_roundtrip (g : ExpansionFamily) {n : ℕ} (s : Node n) (k : ℕ)
    (xs : Str) (raw : Bool → Node n) (ms : List (Mask n)) (cs : List (LayerCoins n))
    (hm : ms.length = xs.length) (hc : cs.length = xs.length) :
    rawSuppliedMasks (nativeExpand (expansionWord g))
      (toRaw s,k,xs,(toRaw (raw false),toRaw (raw true)),ms.map toRawMask,cs.map toRawCoins) =
      (suppliedMasks (g n) raw k s xs ms cs).map toRawMask := by
  rw [suppliedMasks_split _ _ _ _ _ _ _ hm.ge hc.ge]
  unfold rawSuppliedMasks traceBoundary traceRest traceCoin tracePrefix tracePath
  dsimp only
  simp only [← List.map_take]
  by_cases hk : k < xs.length
  · rw [if_pos hk]
    have hkc : k < cs.length := by omega
    let c := cs[k]
    have hcg : (cs.map toRawCoins).getD k defaultLayers = toRawCoins c := by
      rw [List.getD_eq_getElem _ _ (by simpa using hkc),List.getElem_map]
    rw [hcg,rawFollow_roundtrip]
    have he : xs.drop k = xs.getD k false :: xs.drop (k+1) := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.drop_eq_getElem_cons hk
    have hec : cs.drop k = c :: cs.drop (k+1) := List.drop_eq_getElem_cons hkc
    rw [he,hec,boundaryMask_roundtrip,← List.map_drop]
    have hLen : (cs.drop (k+1)).length = (xs.drop (k+1)).length := by simp [hc]
    have hRoots : ((toRawCoins c).1, (toRawCoins c).2.1, !(toRawCoins c).1.2) = (toRaw c.1,toRaw (targetRight c)) := rfl
    rw [hRoots,rawGenerateMasks_roundtrip _ _ _ _ _ hLen]
    simp
  · rw [if_neg hk, List.drop_eq_nil_of_le (by omega : xs.length ≤ k)]

end PPSLattice.TwoKeyTree
end FILE_SEPRFTreeTraceMachine

section FILE_SEPRFKeyWire
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

@[local fun_prop] private theorem suffixListApply_SEPRFKeyWire {σ α : Type} [Coding σ] [Coding α] [Inhabited α]
    {f : σ → List α} {len : σ → ℕ} (hf : Poly f) (hl : Poly len) :
    Poly (fun x => (f x).drop (len x)) := Poly.comp poly_drop (Poly.pair hf hl)

@[local fun_prop] private theorem prefixListApply_SEPRFKeyWire {σ α : Type} [Coding σ] [Coding α] [Inhabited α]
    {f : σ → List α} {len : σ → ℕ} (hf : Poly f) (hl : Poly len) :
    Poly (fun x => (f x).take (len x)) := Poly.comp poly_take (Poly.pair hf hl)


private theorem list_chunks_exact {α : Type} (f : Str → α) (w : Str) (width k : ℕ) :
    (List.range k).map (fun i => f ((w.drop (width*i)).take width)) =
      List.ofFn (sampleFairChunks f width k w) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ_eq_map,List.ofFn_succ]
    simp only [List.map_cons,List.map_map,Function.comp_apply,Nat.mul_zero,List.drop_zero,sampleFairChunks,
      Fin.cons_zero,Fin.cons_succ]
    congr 1
    rw [← ih (w.drop width)]
    simp [Nat.mul_succ,List.drop_drop,Function.comp_def,Nat.add_comm]

/-- Use a single variable-width coin partition witnessed by bounded list maps. -/
def mapCoinBlocks {α : Type} (f : Str → α) (width count : ℕ) (w : Str) : List α :=
  (List.range count).map fun i => f ((w.drop (width*i)).take width)

theorem mapCoinBlocks_law {α : Type} (f : Str → α) (width count : ℕ) :
    (AvgPHETH.uniformDist (width*count)).map (mapCoinBlocks f width count) =
      TwoKeyBundle.independent ((AvgPHETH.uniformDist width).map f) count := by
  have he : mapCoinBlocks f width count = List.ofFn ∘ sampleFairChunks f width count :=
    funext (fun w => list_chunks_exact f w width count)
  rw [he,← PMF.map_comp,sampleFairChunks_law]
  generalize (AvgPHETH.uniformDist width).map f = P
  clear he
  induction count with
  | zero => simp [iidVec,TwoKeyBundle.independent,PMF.pure_map]
  | succ k ih =>
    rw [iidVec,TwoKeyBundle.independent,PMF.map_bind]
    apply congrArg (fun h => P.bind h)
    funext a
    rw [← ih,PMF.map_comp,PMF.map_comp]
    congr 1
    funext v
    simp [List.ofFn_succ]

private def rawCarrierNode (p : RawNode) : Str := p.1 ++ [p.2]
@[local fun_prop] private theorem rawCarrierNode_poly : Poly rawCarrierNode := by unfold rawCarrierNode; fun_prop
private def rawCarrierMask (m : RawMask) : Str := BeyondDS.tup (m.map rawCarrierNode)
@[local fun_prop] private theorem rawCarrierMask_poly : Poly rawCarrierMask := by
  exact Poly.comp (f:=BeyondDS.tup) poly_tup
    (Poly.list_map (f:=fun (_ : RawMask) p => rawCarrierNode p) (Poly.comp rawCarrierNode_poly Poly.snd) Poly.identity)

def rawCarrier (p : RawNode × List RawMask) : Str := BeyondDS.tup (rawCarrierNode p.1 :: p.2.map rawCarrierMask)
@[fun_prop] theorem rawCarrier_poly : Poly rawCarrier := by
  have hm : Poly (fun p : RawNode × List RawMask => p.2.map rawCarrierMask) :=
    Poly.list_map (f:=fun (_ : RawNode × List RawMask) m => rawCarrierMask m)
      (Poly.comp rawCarrierMask_poly Poly.snd) Poly.snd
  exact Poly.comp (f:=BeyondDS.tup) poly_tup (Poly.comp Poly.list_cons (Poly.pair (Poly.comp rawCarrierNode_poly Poly.fst) hm))

theorem rawCarrier_roundtrip {n : ℕ} (s : Node n) (ms : List (Mask n)) :
    rawCarrier (toRaw s,ms.map toRawMask) = carrier s ms := by
  unfold rawCarrier carrier
  congr 1
  simp only [List.map_map]
  rfl

/-- Each output key receives an independent root, a seed for the real tree,
and a pair of fixed-width candidate layer tapes. -/
def keyCoinCount (n : ℕ) : ℕ := ((n+1)+n)+((4*(n+1))*n+(((n+1)+n+(n+1))*n))

@[fun_prop] theorem keyCoinCount_poly : Poly keyCoinCount := by unfold keyCoinCount; fun_prop

abbrev KeyCoinFields := RawNode × Str × List RawMask × List RawLayerCoins

private def rawChunksMask (n : ℕ) (w : Str) : List RawMask :=
  (List.range n).map fun i => readRawMask n ((w.drop ((4*(n+1))*i)).take (4*(n+1)))

private def rawChunksCoin (n : ℕ) (w : Str) : List RawLayerCoins :=
  let len := (n+1)+n+(n+1)
  (List.range n).map fun i => readRawCoin n ((w.drop (len*i)).take len)

/-- Decode all the randomness needed to produce a raw key in any hybrid. -/
def readKeyCoin (n : ℕ) (w : Str) : KeyCoinFields :=
  let n1 := n+1
  let maskStart := n1+n
  let corrStart := maskStart+4*n1*n
  (readRawNode n (w.take n1),(w.drop n1).take n,
    rawChunksMask n ((w.drop maskStart).take (4*n1*n)),rawChunksCoin n (w.drop corrStart))

private theorem rawChunksMask_poly : Poly (fun x : Str × Str => rawChunksMask x.1.length x.2) := by
  unfold rawChunksMask
  let f (p : (Str × Str) × ℕ) := (p.1.1.length,(p.1.2.drop (4*(p.1.1.length+1)*p.2)).take (4*(p.1.1.length+1)))
  have hf : Poly f := by unfold f; fun_prop
  refine Poly.list_map (f:=fun (x : Str × Str) i => readRawMask (f (x,i)).1 (f (x,i)).2)
    (as:=fun x => List.range x.1.length) ?_ ?_
  · exact Poly.comp (f:=fun p : ℕ × Str => readRawMask p.1 p.2) readRawMask_poly hf
  · exact Poly.comp (f:=fun w : Str => List.range w.length) Poly.list_indices Poly.fst

private theorem rawChunksCoin_poly : Poly (fun x : Str × Str => rawChunksCoin x.1.length x.2) := by
  unfold rawChunksCoin
  dsimp only
  let f (p : (Str × Str) × ℕ) :=
    let n := p.1.1.length
    let k := (n+1)+n+(n+1)
    (n,(p.1.2.drop (k*p.2)).take k)
  have hf : Poly f := by unfold f; dsimp only; fun_prop
  refine Poly.list_map (f:=fun (x : Str × Str) i => readRawCoin (f (x,i)).1 (f (x,i)).2)
    (as:=fun x => List.range x.1.length) ?_ ?_
  · exact Poly.comp (f:=fun p : ℕ × Str => readRawCoin p.1 p.2) readRawCoin_poly hf
  · exact Poly.comp (f:=fun w : Str => List.range w.length) Poly.list_indices Poly.fst

@[fun_prop] theorem readKeyCoin_poly : Poly (fun x : Str × Str => readKeyCoin x.1.length x.2) := by
  unfold readKeyCoin
  dsimp only
  refine Poly.pair ?_ (Poly.pair (by fun_prop) (Poly.pair ?_ ?_))
  · exact Poly.comp (f:=fun p : ℕ × Str => readRawNode p.1 p.2) readRawNode_poly
      (show Poly (fun p : Str × Str => (p.1.length,p.2.take (p.1.length+1))) by fun_prop)
  · exact Poly.comp (f:=fun p : Str × Str => rawChunksMask p.1.length p.2) rawChunksMask_poly
      (show Poly (fun p : Str × Str => (p.1,(p.2.drop (p.1.length+1+p.1.length)).take (4*(p.1.length+1)*p.1.length))) by fun_prop)
  · exact Poly.comp (f:=fun p : Str × Str => rawChunksCoin p.1.length p.2) rawChunksCoin_poly
      (show Poly (fun p : Str × Str => (p.1,p.2.drop (p.1.length+1+p.1.length+4*(p.1.length+1)*p.1.length))) by fun_prop)

private theorem independent_map_map {α β : Type} (p : PMF α) (f : α → β) (n : ℕ) :
    TwoKeyBundle.independent (p.map f) n = (TwoKeyBundle.independent p n).map (List.map f) := by
  induction n with
  | zero => simp [TwoKeyBundle.independent,PMF.pure_map]
  | succ n ih =>
    simp only [TwoKeyBundle.independent,ih,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,List.map_cons]

/-- The four decoded coin fields have the exact independent typed laws used by
both the honest key and supplied-challenge trace. -/
theorem readKeyCoin_law (n : ℕ) :
    (AvgPHETH.uniformDist (keyCoinCount n)).map (readKeyCoin n) =
    (PMF.uniformOfFintype (Node n)).bind fun root =>
      (PMF.uniformOfFintype (Seed n)).bind fun hidden =>
        (TwoKeyBundle.independent (PMF.uniformOfFintype (Mask n)) n).bind fun ms =>
          (TwoKeyBundle.independent (PMF.uniformOfFintype (LayerCoins n)) n).map fun cs =>
            (toRaw root,List.ofFn hidden,ms.map toRawMask,cs.map toRawCoins) := by
  let a := n+1
  let b := 4*a*n
  let c := (a+n+a)*n
  let layer (w : Str) := (rawChunksMask n (w.take b),rawChunksCoin n (w.drop b))
  let rest (w : Str) := (w.take n,layer (w.drop n))
  have he : readKeyCoin n = fun w => (readRawNode n (w.take a),rest (w.drop a)) := by
    funext w
    simp [readKeyCoin,rest,layer,a,b,c,List.drop_drop,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  have hm : (AvgPHETH.uniformDist b).map (rawChunksMask n) =
      (TwoKeyBundle.independent (PMF.uniformOfFintype (Mask n)) n).map (List.map toRawMask) := by
    change (AvgPHETH.uniformDist (4*(n+1)*n)).map (mapCoinBlocks (readRawMask n) (4*(n+1)) n) = _
    rw [mapCoinBlocks_law,readRawMask_law,independent_map_map]
  have hc : (AvgPHETH.uniformDist c).map (rawChunksCoin n) =
      (TwoKeyBundle.independent (PMF.uniformOfFintype (LayerCoins n)) n).map (List.map toRawCoins) := by
    change (AvgPHETH.uniformDist (((n+1)+n+(n+1))*n)).map
      (mapCoinBlocks (readRawCoin n) ((n+1)+n+(n+1)) n) = _
    rw [mapCoinBlocks_law,readRawCoin_law,independent_map_map]
  rw [he,show keyCoinCount n = a+(n+(b+c)) by simp [keyCoinCount,a,b,c,Nat.add_assoc],
    fairSplitMap a (n+(b+c)) (readRawNode n) rest]
  have hl : (AvgPHETH.uniformDist (b+c)).map layer =
      ((AvgPHETH.uniformDist b).map (rawChunksMask n)).bind fun ms =>
        ((AvgPHETH.uniformDist c).map (rawChunksCoin n)).map (ms, ·) :=
    fairSplitMap b c _ _
  have hr : (AvgPHETH.uniformDist (n+(b+c))).map rest =
      (AvgPHETH.uniformDist n).bind fun h => ((AvgPHETH.uniformDist (b+c)).map layer).map (h, ·) := by
    rw [show rest = (fun w => (id (w.take n),layer (w.drop n))) from rfl,
      fairSplitMap n (b+c) id layer, PMF.map_id]
  rw [readRawNode_law,hr,hl,hm,hc,AvgPHETH.uniformDist]
  simp [PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]

end PPSLattice.TwoKeyTree
end FILE_SEPRFKeyWire

section FILE_TwoKeySelectionLaw
set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice
namespace TwoKeyBundle

private def agreeBit (b : Bool) : Bool ≃ Bool where
  toFun y := decide (y = b)
  invFun a := if a then b else !b
  left_inv y := by cases b <;> cases y <;> rfl
  right_inv y := by cases b <;> cases y <;> rfl

private def chooseBranch (p : Str × Str) (b : Bool) : Str := if b then p.1 else p.2

private theorem chooseKey_branch (T : Family) (xs : Str) (p : Str × Str) (y : Bool) :
    chooseKey T xs p y = chooseBranch p (agreeBit (T.eval p.1 xs) y) := by
  unfold chooseKey chooseBranch agreeBit
  simp [eq_comm]

/-- Once the pair list is fixed, uniformly random target outputs select independent uniform
branches. This exact distributional identity is the starting point for the key-game hybrid. -/
theorem uniform_outputs_select_uniform_branches (T : Family) (xs : Str) (ps : List (Str × Str)) :
    (AvgPHETH.uniformDist ps.length).map (fun ys => normalKey (ps.zipWith (chooseKey T xs) ys)) =
      (AvgPHETH.uniformDist ps.length).map (fun ys => normalKey (ps.zipWith chooseBranch ys)) := by
  let e : (Fin ps.length → Bool) ≃ (Fin ps.length → Bool) :=
    Equiv.piCongrRight (fun j => agreeBit (T.eval (ps[j.val]'j.isLt).1 xs))
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp, PMF.map_comp]
  have h (ys : Fin ps.length → Bool) :
      ps.zipWith (chooseKey T xs) (List.ofFn ys) = ps.zipWith chooseBranch (List.ofFn (e ys)) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      have hjp : j < ps.length := by simpa using hj
      simp only [List.getElem_zipWith,List.getElem_ofFn]
      exact chooseKey_branch T xs (ps[j]'hjp) (ys ⟨j,hjp⟩)
  have he : (fun ys : Fin ps.length → Bool => normalKey (ps.zipWith (chooseKey T xs) (List.ofFn ys))) =
      (fun ys : Fin ps.length → Bool => normalKey (ps.zipWith chooseBranch (List.ofFn ys))) ∘ e := by
    funext ys
    exact congrArg normalKey (h ys)
  change (PMF.uniformOfFintype _).map (fun ys => normalKey (ps.zipWith (chooseKey T xs) (List.ofFn ys))) = _
  rw [he, ← PMF.map_comp, UniformCoins.map_equiv]
  rfl

private noncomputable def branchDraw (p : Str × Str) : PMF Str :=
  (PMF.uniformOfFintype Bool).map (chooseBranch p)

private noncomputable def drawList {α β : Type} (f : α → PMF β) : List α → PMF (List β)
  | [] => PMF.pure []
  | a :: xs => (f a).bind fun b => (drawList f xs).map (b :: ·)

private theorem drawList_branch (ps : List (Str × Str)) :
    (AvgPHETH.uniformDist ps.length).map (fun bits => ps.zipWith chooseBranch bits) =
      drawList branchDraw ps := by
  have h0 (n : ℕ) : AvgPHETH.uniformDist n = independent (PMF.uniformOfFintype Bool) n := by
    simpa [AvgPHETH.uniformDist, PMF.map_id] using (UniformCoins.independent_map (id : Bool → Bool) n).symm
  induction ps with
  | nil => simp [h0, independent, drawList, PMF.pure_map]
  | cons p ps ih =>
    rw [h0] at ih
    rw [h0]
    change ((PMF.uniformOfFintype Bool).bind fun a => (independent (PMF.uniformOfFintype Bool) ps.length).map (a :: ·)).map
      (fun bits => List.zipWith chooseBranch (p :: ps) bits) = _
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply, List.zipWith_cons_cons,
      drawList, branchDraw] at ih ⊢
    rw [← ih]
    simp [PMF.bind_bind, PMF.pure_bind, Function.comp_apply]

private theorem drawList_independent {α β : Type} (p : PMF α) (q : α → PMF β) (n : ℕ) :
    (independent p n).bind (drawList q) = independent (p.bind q) n := by
  induction n with
  | zero => simp [independent, drawList]
  | succ n ih =>
    simp only [independent, PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind, drawList] at ih ⊢
    rw [← ih]
    simp only [PMF.bind_bind]
    apply congrArg (fun f => p.bind f)
    funext a
    exact PMF.bind_comm _ _ _

private theorem support_bind_congr {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hzero : p a = 0 := by simpa using ha
    simp [hzero]

/-- The simulated key law is a product of independently chosen branch marginals. -/
theorem simulated_keys_independent_mixture (T : Family) (lam lo : ℕ) (xs : Str) :
    ((scheme T).sim1 lam lo xs).bind (fun ek =>
      (AvgPHETH.uniformDist lo).bind ((scheme T).sim2 ek)) =
        (independent ((T.pairGen lam xs).bind branchDraw) lo).map normalKey := by
  change ((independent (T.pairGen lam xs) lo).map (equivKey xs)).bind
    (fun ek => (AvgPHETH.uniformDist lo).bind (fun ys => PMF.pure (equivocate T ek ys))) = _
  rw [← drawList_independent]
  simp only [PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind, equivocate_eq]
  apply support_bind_congr
  intro ps hps
  have hs := (independent_support _ _ _ hps).1
  rw [← hs]
  change (AvgPHETH.uniformDist ps.length).map (fun ys => normalKey (ps.zipWith (chooseKey T xs) ys)) =
    (drawList branchDraw ps).map normalKey
  rw [uniform_outputs_select_uniform_branches, ← drawList_branch, PMF.map_comp]
  rfl

end TwoKeyBundle
end PPSLattice
end FILE_TwoKeySelectionLaw

section FILE_SEPRFTreeSymmetry
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity

variable {n : ℕ}

private def flipLayerCoin (c : LayerCoins n) : LayerCoins n :=
  (targetRight c,c.1.1,c.2.2)

private theorem flipLayerCoin_flip (c : LayerCoins n) : flipLayerCoin (flipLayerCoin c) = c := by
  rcases c with ⟨⟨u,t⟩,v,o⟩
  cases t <;> rfl

@[simp] private theorem right_flipLayerCoin (c : LayerCoins n) : targetRight (flipLayerCoin c) = c.1 := by
  rcases c with ⟨⟨u,t⟩,v,o⟩
  cases t <;> rfl

private def flipLayerEquiv (n : ℕ) : LayerCoins n ≃ LayerCoins n :=
  ⟨flipLayerCoin,flipLayerCoin,flipLayerCoin_flip,flipLayerCoin_flip⟩

private theorem layer_swap (g : Expand n) (s t : Node n) (h : s.2 ≠ t.2)
    (b : Bool) (c : LayerCoins n) : layer g t s b (flipLayerCoin c) = layer g s t b c := by
  funext a tag
  rcases s with ⟨u,st⟩
  rcases t with ⟨v,tt⟩
  cases st <;> cases tt <;> cases tag <;> simp_all [layer,right_flipLayerCoin,show (flipLayerCoin c).2.2 = c.2.2 from rfl,show (flipLayerCoin c).1 = targetRight c from rfl]

private theorem masks_swap (g : Expand n) (s t : Node n) (h : s.2 ≠ t.2)
    (x : Str) (coins : List (LayerCoins n)) (hlen : coins.length = x.length) :
    masks g t s x (coins.map flipLayerCoin) = masks g s t x coins := by
  induction x generalizing s t coins with
  | nil => rfl
  | cons b tail ih =>
    cases coins with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.map_cons,masks,List.headD_cons,List.tail_cons,layer_swap g s t h,
        right_flipLayerCoin]
      change layer g s t b c :: masks g (targetRight c) c.1 tail (cs.map flipLayerCoin) = _
      congr 1
      apply ih
      · simp [targetRight]
      · simpa using hlen

private def pairCoinSwap (n d : ℕ) : PairCoins n d ≃ PairCoins n d where
  toFun c := (c.2.1,c.1,!c.2.2.1,fun i => flipLayerCoin (c.2.2.2 i))
  invFun c := (c.2.1,c.1,!c.2.2.1,fun i => flipLayerCoin (c.2.2.2 i))
  left_inv c := by simp [flipLayerCoin_flip]
  right_inv c := by simp [flipLayerCoin_flip]

private theorem pairFromCoins_swap (g : ExpansionFamily) (n : ℕ) (x : Str) (c : PairCoins n x.length) :
    pairFromCoins g n x (pairCoinSwap n x.length c) = (pairFromCoins g n x c).swap := by
  unfold pairFromCoins pairCoinSwap Prod.swap
  dsimp only [Equiv.coe_fn_mk]
  rw [Bool.not_not]
  have hm : List.ofFn (fun i => flipLayerCoin (c.2.2.2 i)) =
      (List.ofFn c.2.2.2).map flipLayerCoin := by rw [List.map_ofFn]; rfl
  rw [hm,masks_swap]
  · change c.2.2.1 ≠ !c.2.2.1
    cases c.2.2.1 <;> simp
  · simp

/-- Either coordinate of an exact paired tree sampler has the same marginal law. -/
theorem equiv_swap (g : ExpansionFamily) (n : ℕ) (x : Str) :
    (equiv g n x).map Prod.swap = equiv g n x := by
  unfold equiv
  rw [PMF.map_comp]
  have hh : Prod.swap ∘ pairFromCoins g n x = pairFromCoins g n x ∘ pairCoinSwap n x.length := by
    funext c
    exact (pairFromCoins_swap g n x c).symm
  rw [hh, ← PMF.map_comp, UniformCoins.map_equiv]

/-- The randomized branch draw reduces to the exact first-coordinate marginal. -/
theorem equiv_pick_branch (g : ExpansionFamily) (n : ℕ) (x : Str) (b : Bool) :
    (equiv g n x).map (fun p => if b then p.1 else p.2) = (equiv g n x).map Prod.fst := by
  cases b
  · change (equiv g n x).map (Prod.fst ∘ Prod.swap) = _
    rw [← PMF.map_comp,equiv_swap]
  · rfl

end PPSLattice.TwoKeyTree
end FILE_SEPRFTreeSymmetry

section FILE_SEPRFTreeGameLaw
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity

/-- The visible root and initial hidden seed are independent in every single-key hybrid. -/
noncomputable def mixedKey (g : ExpansionFamily) (n k : ℕ) (xs : Str) : PMF Str :=
  (PMF.uniformOfFintype (Node n)).bind fun s =>
    (PMF.uniformOfFintype (Seed n)).bind fun h =>
      (mixedSuffix (g n) k s h xs).map (carrier s)

/-- Hybrid depth k counts layers across the independent output keys in order. -/
noncomputable def mixedKeyList (g : ExpansionFamily) (n : ℕ) (xs : Str) : ℕ → ℕ → PMF (List Str)
  | 0,_ => PMF.pure []
  | lo+1,k => (mixedKey g n k xs).bind fun key =>
      (mixedKeyList g n xs lo (k-xs.length)).map (key :: ·)

noncomputable def mixedBundle (g : ExpansionFamily) (n lo k : ℕ) (xs : Str) : PMF Str :=
  (mixedKeyList g n xs lo k).map TwoKeyBundle.normalKey

private def pairRootEquiv (n d : ℕ) : PairCoins n d ≃ Node n × Seed n × (Fin d → LayerCoins n) where
  toFun c := ((c.1,c.2.2.1),c.2.1,c.2.2.2)
  invFun c := (c.1.1,c.2.1,c.1.2,c.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Depth zero is exactly the marginal of the real equivocation pair. -/
theorem mixedKey_zero (g : ExpansionFamily) (n : ℕ) (xs : Str) :
    mixedKey g n 0 xs = (equiv g n xs).map Prod.fst := by
  let finish (p : Node n × Seed n × (Fin xs.length → LayerCoins n)) :=
    carrier p.1 (masks (g n) p.1 (p.2.1,!p.1.2) xs (List.ofFn p.2.2))
  have he : Prod.fst ∘ pairFromCoins g n xs = finish ∘ pairRootEquiv n xs.length := rfl
  unfold mixedKey equiv
  rw [PMF.map_comp,he,← PMF.map_comp,UniformCoins.map_equiv]
  simp only [mixedSuffix,realSuffix_eq_masks]
  have h : TwoKeyBundle.independent (PMF.uniformOfFintype (LayerCoins n)) xs.length =
      (PMF.uniformOfFintype (Fin xs.length → LayerCoins n)).map List.ofFn := by
    simpa only [PMF.map_id,Function.id_comp] using UniformCoins.independent_map (id : LayerCoins n → LayerCoins n) xs.length
  simp only [h,PMF.map_comp]
  rw [← (UniformCoins.prod (α:=Node n) (β:=Seed n × (Fin xs.length → LayerCoins n)))]
  simp only [PMF.map_bind,PMF.map_comp]
  apply congrArg (fun f => (PMF.uniformOfFintype (Node n)).bind f)
  funext s
  rw [← (UniformCoins.prod (α:=Seed n) (β:=Fin xs.length → LayerCoins n))]
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,finish]

/-- An all-ideal key uses independent uniform masks, exactly as the honest key sampler. -/
theorem mixedKey_terminal (g : ExpansionFamily) (n k : ℕ) (xs : Str) (hx : xs.length = n)
    (hk : n ≤ k) : mixedKey g n k xs = honest n := by
  unfold mixedKey honest
  simp only [mixedSuffix_terminal (g n) k _ _ xs (hx ▸ hk),PMF.bind_const,hx]
  have h : TwoKeyBundle.independent (PMF.uniformOfFintype (Mask n)) n =
      (PMF.uniformOfFintype (Fin n → Mask n)).map List.ofFn := by
    simpa only [PMF.map_id,Function.id_comp] using UniformCoins.independent_map (id : Mask n → Mask n) n
  simp only [h,PMF.map_comp]
  rw [← (UniformCoins.prod (α:=Node n) (β:=Fin n → Mask n)),PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

private theorem equiv_uniform_pick (g : ExpansionFamily) (n : ℕ) (xs : Str) :
    ((equiv g n xs).bind fun p => (PMF.uniformOfFintype Bool).map (fun b => if b then p.1 else p.2)) =
      (equiv g n xs).map Prod.fst := by
  simp only [PMF.map]
  rw [PMF.bind_comm]
  have h : (fun b : Bool => (equiv g n xs).bind (fun p => PMF.pure (if b then p.1 else p.2))) =
      fun _ => (equiv g n xs).map Prod.fst := funext (equiv_pick_branch g n xs)
  simp only [Function.comp_def]
  rw [h,PMF.bind_const]
  rfl

/-- Depth zero gives the actual simulated challenge interface. -/
theorem mixedBundle_zero (g : ExpansionFamily) (n lo : ℕ) (xs : Str) :
    mixedBundle g n lo 0 xs =
      ((TwoKeyBundle.scheme (family g)).sim1 n lo xs).bind fun ek =>
        (AvgPHETH.uniformDist lo).bind ((TwoKeyBundle.scheme (family g)).sim2 ek) := by
  unfold mixedBundle
  rw [TwoKeyBundle.simulated_keys_independent_mixture]
  congr 1
  change _ = TwoKeyBundle.independent _ lo
  have eq : mixedKeyList g n xs lo 0 = TwoKeyBundle.independent ((equiv g n xs).map Prod.fst) lo := by
    induction lo with
    | zero => rfl
    | succ lo ih => simp [mixedKeyList,TwoKeyBundle.independent,mixedKey_zero,ih]
  rw [eq]
  congr 1
  exact (equiv_uniform_pick g n xs).symm

/-- An adequately deep hybrid gives the actual honest setup interface. -/
theorem mixedBundle_terminal (g : ExpansionFamily) (n lo k : ℕ) (xs : Str) (hx : xs.length = n)
    (hk : lo*n ≤ k) : mixedBundle g n lo k xs = (TwoKeyBundle.scheme (family g)).setup n lo := by
  unfold mixedBundle
  congr 1
  change _ = TwoKeyBundle.independent (honest n) lo
  induction lo generalizing k with
  | zero => rfl
  | succ lo ih =>
    suffices ht : lo*n ≤ k-xs.length by
      have hk' : n ≤ k := by rw [Nat.succ_mul] at hk; omega
      simp only [mixedKeyList,mixedKey_terminal g n k xs hx hk',TwoKeyBundle.independent,ih _ ht]
    rw [hx,Nat.succ_mul] at *
    omega

end PPSLattice.TwoKeyTree
end FILE_SEPRFTreeGameLaw

section FILE_SEPRFTreeBundleSwitch
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity

noncomputable def suppliedKey (g : ExpansionFamily) (n k : ℕ) (xs : Str)
    (raw : Bool → Node n) : PMF Str :=
  (PMF.uniformOfFintype (Node n)).bind fun root => (suppliedSuffix (g n) raw k root xs).map (carrier root)

private theorem suppliedKey_real (g : ExpansionFamily) (n k : ℕ) (xs : Str) :
    (PMF.uniformOfFintype (Seed n)).bind (fun h => suppliedKey g n k xs (g n h)) = mixedKey g n k xs := by
  unfold suppliedKey mixedKey
  rw [PMF.bind_comm]
  apply congrArg (fun f => (PMF.uniformOfFintype (Node n)).bind f)
  funext s
  rw [← PMF.map_bind,suppliedSuffix_real,PMF.map_bind]

private theorem suppliedKey_ideal (g : ExpansionFamily) (n k : ℕ) (xs : Str) :
    (PMF.uniformOfFintype (Bool → Node n)).bind (suppliedKey g n k xs) = mixedKey g n (k+1) xs := by
  unfold suppliedKey mixedKey
  rw [PMF.bind_comm]
  apply congrArg (fun f => (PMF.uniformOfFintype (Node n)).bind f)
  funext s
  rw [← PMF.map_bind,suppliedSuffix_ideal,PMF.map_bind]

/-- Expose the one expansion selected by concatenating the layer positions of
all output keys. Positions after the last output leave the bundle ideal. -/
noncomputable def suppliedKeyList (g : ExpansionFamily) (n : ℕ) (xs : Str)
    (raw : Bool → Node n) : ℕ → ℕ → PMF (List Str)
  | 0,_ => PMF.pure []
  | lo+1,k => if k < xs.length then
      (suppliedKey g n k xs raw).bind fun key =>
        (mixedKeyList g n xs lo 0).map (key :: ·)
    else (mixedKey g n k xs).bind fun key =>
      (suppliedKeyList g n xs raw lo (k-xs.length)).map (key :: ·)

noncomputable def suppliedBundle (g : ExpansionFamily) (n lo k : ℕ) (xs : Str)
    (raw : Bool → Node n) : PMF Str :=
  (suppliedKeyList g n xs raw lo k).map TwoKeyBundle.normalKey

private theorem suppliedList_real (g : ExpansionFamily) (n lo k : ℕ) (xs : Str) :
    (PMF.uniformOfFintype (Seed n)).bind (fun h => suppliedKeyList g n xs (g n h) lo k) =
      mixedKeyList g n xs lo k := by
  induction lo generalizing k with
  | zero => simp [suppliedKeyList,mixedKeyList,PMF.bind_const]
  | succ lo ih =>
    rw [mixedKeyList]
    by_cases h : k < xs.length
    · simp only [suppliedKeyList,if_pos h,Nat.sub_eq_zero_of_le h.le,← PMF.bind_bind,suppliedKey_real]
    · simp only [suppliedKeyList,if_neg h]
      rw [PMF.bind_comm]
      apply congrArg (fun f => (mixedKey g n k xs).bind f)
      funext key
      rw [← PMF.map_bind,ih]

private theorem suppliedList_ideal (g : ExpansionFamily) (n lo k : ℕ) (xs : Str) (hx : xs.length = n) :
    (PMF.uniformOfFintype (Bool → Node n)).bind (fun raw => suppliedKeyList g n xs raw lo k) =
      mixedKeyList g n xs lo (k+1) := by
  induction lo generalizing k with
  | zero => simp [suppliedKeyList,mixedKeyList]
  | succ lo ih =>
    rw [mixedKeyList]
    by_cases h : k < xs.length
    · have hk : k+1-xs.length = 0 := by omega
      simp only [suppliedKeyList,if_pos h,hk,← PMF.bind_bind,suppliedKey_ideal]
    · have hk : k+1-xs.length = k-xs.length+1 := by omega
      have hk' : n ≤ k := by omega
      simp only [suppliedKeyList,if_neg h,hk]
      rw [PMF.bind_comm,mixedKey_terminal g n k xs hx hk',mixedKey_terminal g n (k+1) xs hx (by omega)]
      apply congrArg (fun f => (honest n).bind f)
      funext key
      rw [← PMF.map_bind,ih]

/-- The two exact sides of the single expansion challenge in a key bundle. -/
theorem suppliedBundle_endpoints (g : ExpansionFamily) (n lo k : ℕ) (xs : Str) (hx : xs.length = n) :
    (PMF.uniformOfFintype (Seed n)).bind (fun h => suppliedBundle g n lo k xs (g n h)) = mixedBundle g n lo k xs ∧
    (PMF.uniformOfFintype (Bool → Node n)).bind (suppliedBundle g n lo k xs) = mixedBundle g n lo (k+1) xs := by
  unfold suppliedBundle mixedBundle
  constructor
  · rw [← PMF.map_bind,suppliedList_real]
  · rw [← PMF.map_bind,suppliedList_ideal g n lo k xs hx]

end PPSLattice.TwoKeyTree
end FILE_SEPRFTreeBundleSwitch

section FILE_SEPRFNativeBundle
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

@[local fun_prop] private theorem suffixListApply_SEPRFNativeBundle {σ α : Type} [Coding σ] [Coding α] [Inhabited α]
    {f : σ → List α} {len : σ → ℕ} (hf : Poly f) (hl : Poly len) :
    Poly (fun x => (f x).drop (len x)) := Poly.comp poly_drop (Poly.pair hf hl)

@[local fun_prop] private theorem prefixListApply_SEPRFNativeBundle {σ α : Type} [Coding σ] [Coding α] [Inhabited α]
    {f : σ → List α} {len : σ → ℕ} (hf : Poly f) (hl : Poly len) :
    Poly (fun x => (f x).take (len x)) := Poly.comp poly_take (Poly.pair hf hl)


abbrev ReadKeyArgs := Str × ℕ × ℕ × BoundaryKids × Str

private def idealMaskBranch (x : ReadKeyArgs) : Prop := x.2.2.1 * x.1.length + x.1.length ≤ x.2.1
private def laterMaskBranch (x : ReadKeyArgs) : Prop := x.2.1 < x.2.2.1 * x.1.length
private instance (x : ReadKeyArgs) : Decidable (idealMaskBranch x) := inferInstanceAs (Decidable (_ ≤ _))
private instance (x : ReadKeyArgs) : Decidable (laterMaskBranch x) := inferInstanceAs (Decidable (_ < _))

/-- One key of the native trace. The challenge is read only for the key
whose half-open layer interval contains the selected global boundary. -/
def rawBundleKey (g : RawExpansion) (x : ReadKeyArgs) : Str :=
  let n := x.1.length
  let c := readKeyCoin n x.2.2.2.2
  let j := x.2.2.1 * n
  let ms := if idealMaskBranch x then c.2.2.1
    else if laterMaskBranch x then rawGenerateMasks g ((c.1,(c.2.1,!c.1.2)),c.2.2.2,x.1)
    else rawSuppliedMasks g (c.1,x.2.1-j,x.1,x.2.2.2.1,c.2.2.1,c.2.2.2)
  rawCarrier (c.1,ms)

@[fun_prop] theorem rawBundleKey_poly (g : RawExpansion) (hg : Poly g) : Poly (rawBundleKey g) := by
  let C (x : ReadKeyArgs) := readKeyCoin x.1.length x.2.2.2.2
  have hC : Poly C := Poly.comp (f:=fun p : Str × Str => readKeyCoin p.1.length p.2) readKeyCoin_poly (show Poly (fun x : ReadKeyArgs => (x.1,x.2.2.2.2)) by fun_prop)
  have hI : Poly (fun x : ReadKeyArgs => decide (idealMaskBranch x)) := by unfold idealMaskBranch; fun_prop
  have hR : Poly (fun x : ReadKeyArgs => decide (laterMaskBranch x)) := by unfold laterMaskBranch; fun_prop
  have hHead : Poly (fun x : ReadKeyArgs => (C x).1) := Poly.comp Poly.fst hC
  have hIdeal : Poly (fun x : ReadKeyArgs => (C x).2.2.1) := Poly.comp (f:=fun c : KeyCoinFields => c.2.2.1) (by fun_prop) hC
  have hReal : Poly (fun x : ReadKeyArgs => rawGenerateMasks g (((C x).1,((C x).2.1,!(C x).1.2)),(C x).2.2.2,x.1)) := by
    let W (p : ReadKeyArgs × KeyCoinFields) : MaskGenArgs := ((p.2.1,(p.2.2.1,!p.2.1.2)),p.2.2.2.2,p.1.1)
    exact Poly.comp (f:=rawGenerateMasks g) (poly_rawGenerateMasks g hg)
      (Poly.comp (f:=W) (by unfold W; fun_prop) (Poly.pair Poly.identity hC))
  have hSupply : Poly (fun x : ReadKeyArgs => rawSuppliedMasks g ((C x).1,x.2.1-x.2.2.1*x.1.length,x.1,
    x.2.2.2.1,(C x).2.2.1,(C x).2.2.2)) := by
    let W (p : ReadKeyArgs × KeyCoinFields) : RawTraceArgs :=
      (p.2.1,p.1.2.1-p.1.2.2.1*p.1.1.length,p.1.1,p.1.2.2.2.1,p.2.2.2.1,p.2.2.2.2)
    exact Poly.comp (f:=rawSuppliedMasks g) (rawSuppliedMasks_poly g hg)
      (Poly.comp (f:=W) (by unfold W; fun_prop) (Poly.pair Poly.identity hC))
  exact Poly.comp (f:=rawCarrier) rawCarrier_poly
    (Poly.pair hHead (Poly.ite_prop hI hIdeal (Poly.ite_prop hR hReal hSupply)))

private theorem independent_support_length {α : Type} (p : PMF α) (n : ℕ) (ms : List α)
    (h : ms ∈ (TwoKeyBundle.independent p n).support) : ms.length = n :=
  (TwoKeyBundle.independent_support p n ms h).1

private theorem bindKeySupport {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha,zero_mul,zero_mul]

private theorem mapKeySupport {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  unfold PMF.map
  apply bindKeySupport
  intro a ha
  rw [Function.comp_apply,Function.comp_apply,h a ha]

private theorem bindPureMap {α β : Type} (p : PMF α) (f : α → β) :
    p.bind (fun a => PMF.pure (f a)) = p.map f := rfl

/-- The exact native law of each key, including padded boundaries after all ideal layers. -/
theorem rawBundleKey_law (g : ExpansionFamily) (n k j : ℕ) (xs : Str) (hx : xs.length = n)
    (raw : Bool → Node n) :
    (AvgPHETH.uniformDist (keyCoinCount n)).map
      (fun w => rawBundleKey (nativeExpand (expansionWord g)) (xs,k,j,(toRaw (raw false),toRaw (raw true)),w)) =
      if j*n+n ≤ k then honest n else if k < j*n then mixedKey g n 0 xs
      else suppliedKey g n (k-j*n) xs raw := by
  let play (c : KeyCoinFields) : Str :=
    let ms := if j*n+n ≤ k then c.2.2.1
      else if k < j*n then rawGenerateMasks (nativeExpand (expansionWord g)) ((c.1,(c.2.1,!c.1.2)),c.2.2.2,xs)
      else rawSuppliedMasks (nativeExpand (expansionWord g))
        (c.1,k-j*n,xs,(toRaw (raw false),toRaw (raw true)),c.2.2.1,c.2.2.2)
    rawCarrier (c.1,ms)
  have he : (fun w => rawBundleKey (nativeExpand (expansionWord g))
      (xs,k,j,(toRaw (raw false),toRaw (raw true)),w)) = play ∘ readKeyCoin n := by
    funext w
    simp [rawBundleKey,play,idealMaskBranch,laterMaskBranch,hx,Function.comp_def]
  rw [he,← PMF.map_comp,readKeyCoin_law]
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def]
  let U := PMF.uniformOfFintype (Node n)
  let seeds := PMF.uniformOfFintype (Seed n)
  let masksLaw := TwoKeyBundle.independent (PMF.uniformOfFintype (Mask n)) n
  let correctionLaw := TwoKeyBundle.independent (PMF.uniformOfFintype (LayerCoins n)) n
  by_cases hI : j*n+n ≤ k
  · rw [if_pos hI,← mixedKey_terminal g n n xs hx le_rfl]
    unfold mixedKey
    have hc (v : Str) : correctionLaw.map (fun _ => v) = PMF.pure v := by
      change correctionLaw.map (Function.const _ v) = _
      apply PMF.map_const
    simp only [mixedSuffix_terminal _ _ _ _ _ (by omega : xs.length ≤ n),hx,play,if_pos hI,rawCarrier_roundtrip]
    apply congrArg (fun f => U.bind f)
    funext root
    apply congrArg (fun f => seeds.bind f)
    funext hidden
    change masksLaw.bind (fun ms => correctionLaw.map (fun _ => carrier root ms)) = _
    have heq : (fun ms => correctionLaw.map (fun _ => carrier root ms)) =
        fun ms => PMF.pure (carrier root ms) := funext (fun ms => hc _)
    rw [heq]
    rfl
  · rw [if_neg hI]
    by_cases hL : k < j*n
    · rw [if_pos hL]
      unfold mixedKey
      simp only [mixedSuffix,realSuffix_eq_masks,hx,PMF.map_comp]
      apply congrArg (fun f => U.bind f)
      funext root
      apply congrArg (fun f => seeds.bind f)
      funext hidden
      calc
        _ = masksLaw.bind (fun _ => correctionLaw.map (carrier root ∘ masks (g n) root (hidden,!root.2) xs)) := by
          apply bindKeySupport
          intro ms hm
          apply mapKeySupport
          intro cs hc
          have hLen : cs.length = xs.length := (independent_support_length _ _ _ hc).trans hx.symm
          simp only [play,if_neg hI,if_pos hL,Function.comp_def]
          rw [show ((toRaw root), ((List.ofFn hidden),!(toRaw root).2)) = (toRaw root,toRaw (hidden,!root.2)) from rfl,
            rawGenerateMasks_roundtrip _ _ _ _ _ hLen,rawCarrier_roundtrip]
        _ = _ := PMF.bind_const _ _
    · rw [if_neg hL]
      unfold suppliedKey
      apply congrArg (fun f => U.bind f)
      funext root
      have hh := suppliedMasks_law (g n) raw (k-j*n) root xs
      rw [← hh,hx,PMF.map_bind]
      simp only [PMF.map_comp,Function.comp_def]
      -- The initial hidden seed is unused in the one supplied challenge trace.
      simp only [play,if_neg hI,if_neg hL,PMF.bind_const]
      apply bindKeySupport
      intro ms hm
      apply mapKeySupport
      intro cs hc
      have hmLen : ms.length = xs.length := (independent_support_length _ _ _ hm).trans hx.symm
      have hcLen : cs.length = xs.length := (independent_support_length _ _ _ hc).trans hx.symm
      rw [rawSuppliedMasks_roundtrip _ _ _ _ _ _ _ hmLen hcLen,rawCarrier_roundtrip]

end PPSLattice.TwoKeyTree
end FILE_SEPRFNativeBundle

section FILE_SEPRFNativeBundleList
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

@[local fun_prop] private theorem suffixListApply_SEPRFNativeBundleList {σ α : Type} [Coding σ] [Coding α] [Inhabited α]
    {f : σ → List α} {len : σ → ℕ} (hf : Poly f) (hl : Poly len) :
    Poly (fun x => (f x).drop (len x)) := Poly.comp poly_drop (Poly.pair hf hl)

@[local fun_prop] private theorem prefixListApply_SEPRFNativeBundleList {σ α : Type} [Coding σ] [Coding α] [Inhabited α]
    {f : σ → List α} {len : σ → ℕ} (hf : Poly f) (hl : Poly len) :
    Poly (fun x => (f x).take (len x)) := Poly.comp poly_take (Poly.pair hf hl)


private def generateKeys (f : ℕ → Str → Str) (start width count : ℕ) (w : Str) : List Str :=
  (List.range count).map fun i => f (start+i) ((w.drop (width*i)).take width)

private noncomputable def sequential (f : ℕ → PMF Str) : ℕ → ℕ → PMF (List Str)
  | 0,_ => PMF.pure []
  | lo+1,i => (f i).bind fun a => (sequential f lo (i+1)).map (a :: ·)

theorem finiteKeySupport {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha,zero_mul,zero_mul]

private theorem generateKeys_law (f : ℕ → Str → Str) (start width count : ℕ) :
    (AvgPHETH.uniformDist (width*count)).map (generateKeys f start width count) =
      sequential (fun i => (AvgPHETH.uniformDist width).map (f i)) count start := by
  induction count generalizing start with
  | zero => simp [generateKeys,sequential,uniformDist_zero,PMF.pure_map]
  | succ lo ih =>
    rw [Nat.mul_succ,Nat.add_comm (width*lo) width,← uniformDist_append,PMF.map_bind,sequential,PMF.bind_map]
    apply finiteKeySupport
    intro u hu
    have hLen := uniformDist_support_length width hu
    simp only [← ih (start+1),Function.comp_def,PMF.map_comp]
    congr 1
    funext v
    simp only [generateKeys,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_apply,
      Nat.mul_zero,List.drop_zero,Nat.add_zero]
    rw [List.take_left' hLen]
    congr 1
    apply List.map_congr_left
    intro i hi
    have he : width*(i+1) = u.length+width*i := by rw [Nat.mul_succ,hLen]; omega
    have hs : start+(i+1) = start+1+i := by omega
    have hd : (u++v).drop (width*(i+1)) = v.drop (width*i) := by
      rw [he,← List.drop_drop,List.drop_left]
    simp only [Function.comp_def,Nat.succ_eq_add_one,hs,hd]

private theorem sequential_real (g : ExpansionFamily) (n lo start k : ℕ) (xs : Str) (hx : xs.length = n)
    (raw : Bool → Node n) (h : k < start*n) :
    sequential (fun j => if j*n+n ≤ k then honest n else if k < j*n then mixedKey g n 0 xs
      else suppliedKey g n (k-j*n) xs raw) lo start = mixedKeyList g n xs lo 0 := by
  induction lo generalizing start with
  | zero => rfl
  | succ lo ih =>
    simp only [sequential,mixedKeyList,if_neg (by omega : ¬start*n+n ≤ k),if_pos h,Nat.zero_sub]
    rw [ih (start+1) (by rw [Nat.add_mul]; omega)]

private theorem sequential_supply (g : ExpansionFamily) (n lo start k : ℕ) (xs : Str) (hx : xs.length = n)
    (raw : Bool → Node n) (h : start*n ≤ k) :
    sequential (fun j => if j*n+n ≤ k then honest n else if k < j*n then mixedKey g n 0 xs
      else suppliedKey g n (k-j*n) xs raw) lo start = suppliedKeyList g n xs raw lo (k-start*n) := by
  induction lo generalizing start with
  | zero => rfl
  | succ lo ih =>
    by_cases hk : start*n+n ≤ k
    · have e : ¬k-start*n < xs.length := by omega
      have ht : n ≤ k-start*n := by omega
      simp only [sequential,suppliedKeyList,if_pos hk,if_neg e,mixedKey_terminal g n _ xs hx ht]
      rw [ih (start+1) (by simpa [Nat.add_mul] using hk),Nat.add_mul,one_mul,hx,Nat.sub_sub]
    · have he : k-start*n < xs.length := by omega
      simp only [sequential,suppliedKeyList,if_neg hk,if_neg (by omega : ¬k<start*n),if_pos he]
      rw [sequential_real g n lo (start+1) k xs hx raw (by rw [Nat.add_mul]; omega)]

/-- The actual finite coin key bundle from a fixed tape of independent per-key records. -/
def nativeBundle (g : RawExpansion) (x : Str × Str × ℕ × BoundaryKids × Str) : Str :=
  let f := fun j w => rawBundleKey g (x.1,x.2.2.1,j,x.2.2.2.1,w)
  TwoKeyBundle.normalKey (generateKeys f 0 (keyCoinCount x.1.length) x.2.1.length x.2.2.2.2)

private theorem normalKeyStock : Poly TwoKeyBundle.normalKey := by
  unfold TwoKeyBundle.normalKey
  exact Poly.comp (f:=BeyondDS.tup) poly_tup
    (Poly.comp (f:=fun p : Str × List Str => p.1 :: p.2) Poly.list_cons
      (Poly.pair (Automatic.Poly.const ([false] : Str)) (Poly.identity : Poly (id : List Str → List Str))))

@[fun_prop] theorem nativeBundle_poly (g : RawExpansion) (hg : Poly g) : Poly (nativeBundle g) := by
  unfold nativeBundle generateKeys
  dsimp only
  apply Poly.comp (f:=TwoKeyBundle.normalKey) normalKeyStock
  have hs : Poly (fun p : (Str × Str × ℕ × BoundaryKids × Str) × ℕ =>
      (p.1.2.2.2.2.drop (keyCoinCount p.1.1.length*p.2)).take (keyCoinCount p.1.1.length)) := by
    have hK : Poly (fun p : (Str × Str × ℕ × BoundaryKids × Str) × ℕ => keyCoinCount p.1.1.length) :=
      Poly.comp (f:=keyCoinCount) keyCoinCount_poly (by fun_prop)
    have ht : Poly (fun p : (Str × Str × ℕ × BoundaryKids × Str) × ℕ => p.1.2.2.2.2) := by fun_prop
    have hI : Poly (fun p : (Str × Str × ℕ × BoundaryKids × Str) × ℕ => p.2) := Poly.snd
    have hDrop := Poly.comp poly_drop (Poly.pair ht (Poly.comp Poly.nat_mul (Poly.pair hK hI)))
    exact Poly.comp poly_take (Poly.pair hDrop hK)
  have hF := Poly.comp (f:=rawBundleKey g) (rawBundleKey_poly g hg)
    (show Poly (fun p : (Str × Str × ℕ × BoundaryKids × Str) × ℕ =>
      (p.1.1,p.1.2.2.1,p.2,p.1.2.2.2.1,(p.1.2.2.2.2.drop (keyCoinCount p.1.1.length*p.2)).take (keyCoinCount p.1.1.length))) from
        Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (Poly.pair Poly.snd (Poly.pair (by fun_prop) hs))))
  simp only [Nat.zero_add]
  exact Poly.list_map hF (Poly.comp (f:=fun w : Str => List.range w.length) Poly.list_indices (by fun_prop))

/-- Extra fixed tape beyond the declared number of output keys is ignored. -/
theorem nativeBundle_take (g : RawExpansion) (xs clock : Str) (k : ℕ) (raw : BoundaryKids) (w : Str) :
    nativeBundle g (xs,clock,k,raw,w.take (keyCoinCount xs.length*clock.length)) =
      nativeBundle g (xs,clock,k,raw,w) := by
  unfold nativeBundle generateKeys
  dsimp only
  congr 1
  apply List.map_congr_left
  intro j hj
  have hl : j < clock.length := List.mem_range.mp hj
  have ht : keyCoinCount xs.length ≤ keyCoinCount xs.length*clock.length-keyCoinCount xs.length*j := by
    have h := Nat.mul_le_mul_left (keyCoinCount xs.length) (Nat.succ_le_of_lt hl)
    rw [Nat.mul_succ] at h
    omega
  simp only [List.drop_take,List.take_take,min_eq_left ht]

/-- A longer unary output-width clock changes only the public number of sampled subkeys. -/
theorem nativeBundle_law (g : ExpansionFamily) (n k : ℕ) (xs clock : Str) (hx : xs.length = n)
    (raw : Bool → Node n) :
    (AvgPHETH.uniformDist (keyCoinCount n*clock.length)).map (fun w =>
      nativeBundle (nativeExpand (expansionWord g)) (xs,clock,k,(toRaw (raw false),toRaw (raw true)),w)) =
      suppliedBundle g n clock.length k xs raw := by
  let f (j : ℕ) (w : Str) := rawBundleKey (nativeExpand (expansionWord g))
    (xs,k,j,(toRaw (raw false),toRaw (raw true)),w)
  unfold nativeBundle suppliedBundle
  dsimp only
  rw [hx]
  change (AvgPHETH.uniformDist (keyCoinCount n*clock.length)).map
    (TwoKeyBundle.normalKey ∘ generateKeys f 0 (keyCoinCount n) clock.length) = _
  rw [← PMF.map_comp,generateKeys_law]
  have hF : (fun j => (AvgPHETH.uniformDist (keyCoinCount n)).map (f j)) =
      fun j => if j*n+n ≤ k then honest n else if k < j*n then mixedKey g n 0 xs
        else suppliedKey g n (k-j*n) xs raw := funext (fun j => rawBundleKey_law g n k j xs hx raw)
  rw [hF,sequential_supply g n clock.length 0 k xs hx raw (by simp)]
  simp

end PPSLattice.TwoKeyTree
end FILE_SEPRFNativeBundleList

section FILE_SEPRFFairIndex
set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice.HILLBridge

private theorem decBin_bound (w : Str) : decBin w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    change Nat.bit b (decBin bs) < 2^(bs.length+1)
    exact Nat.bit_lt_two_pow_succ_iff.mpr ih

private theorem fixedBits_as_ofFn (k d : ℕ) :
    List.ofFn (fun i : Fin d => k.testBit i.val) = AvoidPlast.fixedBits d k := by
  apply List.ext_getElem
  · simp [AvoidPlast.fixedBits]
  · intro i hi hj
    simp [AvoidPlast.fixedBits]

/-- Fixed-width little-endian decoding indexes exactly the fair coin sample space. -/
noncomputable def bitsIndex (d : ℕ) : (Fin d → Bool) ≃ Fin (2^d) := by
  let f : (Fin d → Bool) → Fin (2^d) := fun r =>
    ⟨decBin (List.ofFn r), by simpa using decBin_bound (List.ofFn r)⟩
  have hs : Function.Surjective f := by
    intro k
    refine ⟨fun i => k.val.testBit i.val,?_⟩
    apply Fin.ext
    exact (congrArg decBin (fixedBits_as_ofFn k.val d)).trans (decBin_fixedBits_of_lt d k.val k.isLt)
  apply Equiv.ofBijective f
  exact (Fintype.bijective_iff_surjective_and_card f).2 ⟨hs,by simp⟩

theorem bitsIndex_value (d : ℕ) (r : Fin d → Bool) :
    (bitsIndex d r).val = decBin (List.ofFn r) := rfl

theorem uniform_decBin (d : ℕ) :
    (AvgPHETH.uniformDist d).map decBin = (PMF.uniformOfFintype (Fin (2^d))).map Fin.val := by
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  have he : decBin ∘ List.ofFn = Fin.val ∘ bitsIndex d := by
    funext r
    exact (bitsIndex_value d r).symm
  rw [he,← PMF.map_comp,UniformCoins.map_equiv]

theorem uniformFin_bind_mass (d : ℕ) (q : Fin (2^d) → PMF Bool) :
    (((PMF.uniformOfFintype (Fin (2^d))).bind q) true).toReal =
      (∑ i, ((q i) true).toReal)/((2^d : ℕ) : ℝ) := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,PMF.uniformOfFintype_apply,Fintype.card_fin,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · intro i hi
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

theorem two_pow_size_le (B : ℕ) : 2^B.size ≤ 2*(B+1) := by
  cases h : B.size with
  | zero => omega
  | succ k =>
    have hk : k < B.size := by rw [h]; omega
    have hb := Nat.lt_size.mp hk
    rw [pow_succ]
    omega

theorem size_le_budget (B : ℕ) : B.size ≤ B := Nat.size_le.mpr Nat.lt_two_pow_self

end PPSLattice.HILLBridge
end FILE_SEPRFFairIndex

section FILE_SEPRFTreeAverage
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity

def selectWidth (r : Str × Str) : ℕ := BeyondDS.decNat ((BeyondDS.untup r.2).getD 0 [])
def selectInput (r : Str × Str) : Str := (BeyondDS.untup r.2).getD 1 []
def stageOkay (n : ℕ) (r : Str × Str) : Prop := 1 ≤ selectWidth r ∧ (selectInput r).length = n
private instance (n : ℕ) (r : Str × Str) : Decidable (stageOkay n r) := by unfold stageOkay; infer_instance

noncomputable def finish (A : RestrictedDec.Adversary) (n : ℕ) (r : Str × Str) (key : Str) : PMF Bool :=
  (A.activate n r.1 key).map fun out => out.2.headD false

noncomputable def guessDepth (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n k : ℕ) : PMF Bool :=
  (A.activate n [] (BeyondDS.tup [])).bind fun r =>
    if stageOkay n r then (mixedBundle g n (selectWidth r) k (selectInput r)).bind (finish A n r)
    else PMF.uniformOfFintype Bool

noncomputable def guessSupplied (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n k : ℕ)
    (raw : Bool → Node n) : PMF Bool :=
  (A.activate n [] (BeyondDS.tup [])).bind fun r =>
    if stageOkay n r then (suppliedBundle g n (selectWidth r) k (selectInput r) raw).bind (finish A n r)
    else PMF.uniformOfFintype Bool

private theorem guessSupplied_real (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n k : ℕ) :
    (PMF.uniformOfFintype (Seed n)).bind (fun h => guessSupplied g A n k (g n h)) = guessDepth g A n k := by
  unfold guessSupplied guessDepth
  rw [PMF.bind_comm]
  apply congrArg (fun f => (A.activate n [] (BeyondDS.tup [])).bind f)
  funext r
  by_cases hr : stageOkay n r
  · simp only [if_pos hr,← PMF.bind_bind,(suppliedBundle_endpoints g n (selectWidth r) k (selectInput r) hr.2).1]
  · simp [hr]

private theorem guessSupplied_ideal (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n k : ℕ) :
    (PMF.uniformOfFintype (Bool → Node n)).bind (guessSupplied g A n k) = guessDepth g A n (k+1) := by
  unfold guessSupplied guessDepth
  rw [PMF.bind_comm]
  apply congrArg (fun f => (A.activate n [] (BeyondDS.tup [])).bind f)
  funext r
  by_cases hr : stageOkay n r
  · simp only [if_pos hr,← PMF.bind_bind,(suppliedBundle_endpoints g n (selectWidth r) k (selectInput r) hr.2).2]
  · simp [hr]

noncomputable def averageSupplied (g : ExpansionFamily) (A : RestrictedDec.Adversary)
    (n bits : ℕ) (challenge : PMF (Bool → Node n)) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (2^bits))).bind fun k => challenge.bind (guessSupplied g A n k.val)

private theorem sum_adjacent (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (f j-f (j+1))) = f 0-f m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih]; ring

/-- The signed endpoint difference telescopes under a single uniformly selected
fixed-width expansion challenge, including choices after the last active layer. -/
theorem averageSupplied_gap (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n bits : ℕ) :
    let real := (PMF.uniformOfFintype (Seed n)).map (g n)
    let ideal := PMF.uniformOfFintype (Bool → Node n)
    (((averageSupplied g A n bits real) true).toReal - ((averageSupplied g A n bits ideal) true).toReal) =
      (((guessDepth g A n 0) true).toReal - ((guessDepth g A n (2^bits)) true).toReal) / (2^bits : ℕ) := by
  dsimp only
  simp only [averageSupplied,HILLBridge.uniformFin_bind_mass,PMF.bind_map,Function.comp_def,guessSupplied_real,
    guessSupplied_ideal]
  rw [← sub_div,← Finset.sum_sub_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((guessDepth g A n k) true).toReal - ((guessDepth g A n (k+1)) true).toReal),
    sum_adjacent]

end PPSLattice.TwoKeyTree
end FILE_SEPRFTreeAverage

section FILE_GuessAdvantage
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice

/-- Turn the adversary's guess into a success bit for a fixed hidden bit. -/
def scoreGuess (bit : Bool) (guess : Bool) : Bool := decide (guess = bit)

/-- A random guess scores a random success bit for either challenge value. -/
theorem uniform_scoreGuess (bit : Bool) :
    (PMF.uniformOfFintype Bool).map (scoreGuess bit) = PMF.uniformOfFintype Bool := by
  apply PMF.ext
  intro b
  cases bit <;> cases b <;>
    simp [PMF.map_apply, tsum_fintype, scoreGuess]

private theorem bool_masses (p : PMF Bool) : p false + p true = 1 := by
  simpa [tsum_fintype, Fintype.sum_bool, add_comm] using p.tsum_coe

private theorem bool_masses_real (p : PMF Bool) : (p false).toReal + (p true).toReal = 1 := by
  rw [← ENNReal.toReal_add (p.apply_ne_top false) (p.apply_ne_top true), bool_masses]
  simp

/-- A uniform binary challenge has success advantage exactly half the difference in
acceptance probabilities of its two fixed-challenge experiments. -/
theorem guessAdvantage_eq_half (guesses : Bool → PMF Bool) :
    |(((PMF.uniformOfFintype Bool).bind (fun bit => (guesses bit).map (scoreGuess bit))) true).toReal -
        1 / 2| =
      |((guesses true) true).toReal - ((guesses false) true).toReal| / 2 := by
  have hfalse : ((guesses false).map (scoreGuess false)) true = guesses false false := by
    simp [PMF.map_apply, tsum_fintype, scoreGuess]
  have htrue : ((guesses true).map (scoreGuess true)) true = guesses true true := by
    simp [PMF.map_apply, tsum_fintype, scoreGuess]
  have hmix :
      ((PMF.uniformOfFintype Bool).bind (fun bit => (guesses bit).map (scoreGuess bit))) true =
        (2:ℝ≥0∞)⁻¹ * guesses false false + (2:ℝ≥0∞)⁻¹ * guesses true true := by
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool, hfalse, htrue]
    simp [add_comm]
  rw [hmix, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul]
  · have hmass := bool_masses_real (guesses false)
    have htwo : ((2:ℝ≥0∞)⁻¹).toReal = 1/2 := by norm_num
    rw [htwo, show 1 / 2 * (guesses false false).toReal +
        1 / 2 * (guesses true true).toReal - 1 / 2 =
        ((guesses true true).toReal - (guesses false true).toReal) / 2 by linarith]
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  · exact ENNReal.mul_ne_top (by norm_num) ((guesses false).apply_ne_top false)
  · exact ENNReal.mul_ne_top (by norm_num) ((guesses true).apply_ne_top true)

end PPSLattice
end FILE_GuessAdvantage

section FILE_HybridAverages
set_option autoImplicit false
open scoped BigOperators

namespace PPSLattice
namespace HybridAverages

/-- A signed, uniformly averaged adjacent gap telescopes to the endpoint gap divided
by the number of hybrid positions. -/
theorem adjacent_average (L : ℕ) (A : ℕ → ℝ) :
    (∑ j ∈ Finset.range L, (A (j+1)-A j)) / (L : ℝ) = (A L-A 0) / (L : ℝ) := by
  congr 1
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; ring

/-- Round an arbitrary positive number of positions to a fair-bit sample space at most twice
as large. This supports exact hybrid-index selection with a bounded number of coins. -/
theorem fair_positions_bound (t : ℕ) :
    t+1 ≤ 2^(Nat.clog 2 (t+1)) ∧ 2^(Nat.clog 2 (t+1)) ≤ 2*(t+1) := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  cases he : Nat.clog 2 (t+1) with
  | zero => simp <;> omega
  | succ k =>
    have hk : k < Nat.clog 2 (t+1) := by rw [he]; omega
    have hi := Nat.pow_lt_of_lt_clog hk
    rw [pow_succ]
    omega

/-- Polynomial loss in the number of hybrid positions preserves negligibility. -/
theorem negligible_mul_of_polyBounded {a : ℕ → ℕ} {v : ℕ → ℝ}
    (ha : NoisyOWMPC.PolyBounded a) (hv : NoisyOWMPC.Negligible v) :
    NoisyOWMPC.Negligible (fun n => (a n : ℝ) * v n) := by
  obtain ⟨d,hd⟩ := ha
  refine ⟨fun n => mul_nonneg (Nat.cast_nonneg _) (hv.1 n), ?_⟩
  intro c hc
  obtain ⟨N, hN⟩ := hv.2 (c+2*d) (by positivity)
  refine ⟨max N 2, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq : n+2 ≤ n*n := by nlinarith
  have hda : a n ≤ n^(2*d) := by
    calc
      _ ≤ (n+2)^d := hd n
      _ ≤ (n*n)^d := Nat.pow_le_pow_left hsq d
      _ = _ := by rw [← pow_two, pow_mul]
  have hcast : (a n : ℝ) ≤ (n : ℝ)^(2*d : ℕ) := by exact_mod_cast hda
  calc
    _ ≤ (n : ℝ)^(2*d : ℕ) * (n : ℝ)^(-(c+2*d)) :=
      mul_le_mul hcast (hN n hnN) (hv.1 n) (by positivity)
    _ = (n : ℝ)^((2*d : ℕ) + (-(c+2*d))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hnpos]
    _ = _ := by push_cast; congr 1; ring

end HybridAverages
end PPSLattice
end FILE_HybridAverages

section FILE_SizeComposition
set_option autoImplicit false

namespace EncodedSize

/-- Compose a natural-coefficient polynomial bound with a power bound for the input size.
The lower bound on the base absorbs all fixed coefficients into one exponent. -/
theorem uniformPowBound_of_polynomial {ι : Type*}
    (p : Polynomial ℕ) (inputSize outputSize base : ι → ℕ) (d : ℕ)
    (hbase : ∀ a, 2 ≤ base a)
    (hinput : ∀ a, inputSize a ≤ base a ^ d)
    (houtput : ∀ a, outputSize a ≤ p.eval (inputSize a)) :
    ∃ c : ℕ, ∀ a, outputSize a ≤ base a ^ c := by
  classical
  refine ⟨p.eval 1 + d*p.natDegree, ?_⟩
  intro a
  have hcap (i : ℕ) (hi : i ∈ Finset.range (p.natDegree+1)) :
      inputSize a ^ i ≤ base a ^ (d*p.natDegree) := by
    calc
      _ ≤ (base a ^ d)^i := Nat.pow_le_pow_left (hinput a) i
      _ ≤ (base a ^ d)^p.natDegree :=
        Nat.pow_le_pow_right (Nat.pow_pos ((by decide : 0 < 2).trans_le (hbase a)))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := (pow_mul (base a) d p.natDegree).symm
  have hsum : (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i) = p.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  have hcoeff : p.eval 1 ≤ base a ^ p.eval 1 :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hbase a) _)
  calc
    outputSize a ≤ p.eval (inputSize a) := houtput a
    _ = ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * inputSize a ^ i :=
      Polynomial.eval_eq_sum_range _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * base a ^ (d*p.natDegree) :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hcap i hi)
    _ = p.eval 1 * base a ^ (d*p.natDegree) := by rw [←Finset.sum_mul,hsum]
    _ ≤ base a ^ p.eval 1 * base a ^ (d*p.natDegree) := Nat.mul_le_mul_right _ hcoeff
    _ = _ := (pow_add _ _ _).symm

end EncodedSize
end FILE_SizeComposition

section FILE_PPTComposition
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem poly_nat_power (k : ℕ) : Poly (fun n : ℕ => n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (OAI.MetricKMedian.Binary.Automatic.Poly.const (1 : ℕ) : Poly (fun _ : ℕ => 1))
  | succ k ih =>
    simp only [pow_succ]
    exact Poly.comp Poly.nat_mul (Poly.pair ih Poly.identity)

@[fun_prop] theorem poly_eval_nat (p : Polynomial ℕ) : Poly (fun n : ℕ => p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.comp Poly.nat_add (Poly.pair hp hq)
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have pa : Poly (fun _ : ℕ => a) := OAI.MetricKMedian.Binary.Automatic.Poly.const a
    have h : Poly ((fun z : ℕ × ℕ => z.1 * z.2) ∘ (fun b : ℕ => (a, b ^ n))) :=
      Poly.comp (f := fun z : ℕ × ℕ => z.1 * z.2) (g := fun b : ℕ => (a, b ^ n))
        Poly.nat_mul (Poly.pair pa (poly_nat_power n))
    exact h


end PPSLattice.FiniteCoins
end FILE_PPTComposition

section FILE_SEPRFReductionProgram
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice.TwoKeyTree

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Polynomial

@[local fun_prop] private theorem suffixListApply_SEPRFReductionProgram {σ α : Type} [Coding σ] [Coding α] [Inhabited α]
    {f : σ → List α} {len : σ → ℕ} (hf : Poly f) (hl : Poly len) :
    Poly (fun x => (f x).drop (len x)) := Poly.comp poly_drop (Poly.pair hf hl)

@[local fun_prop] private theorem prefixListApply_SEPRFReductionProgram {σ α : Type} [Coding σ] [Coding α] [Inhabited α]
    {f : σ → List α} {len : σ → ℕ} (hf : Poly f) (hl : Poly len) :
    Poly (fun x => (f x).take (len x)) := Poly.comp poly_take (Poly.pair hf hl)


private def field (i : ℕ) (w : Str) := (BeyondDS.untup w).getD i []
@[local fun_prop] private theorem field_poly (i : ℕ) : Poly (field i) := by
  unfold field
  exact Poly.list_getD_comp [] poly_untup (Automatic.Poly.const i)

private def unaryClock (w : Str) : Str := w.map (fun _ => true) ++ [false]
@[local fun_prop] private theorem unaryClock_poly : Poly unaryClock := by unfold unaryClock; fun_prop
private theorem unaryClock_eq (w : Str) : unaryClock w = encNat w.length := by
  simp [unaryClock,encNat,List.map_const']

abbrev ActData := Str × Str × Str × Str
private def activationCode (x : ActData) : Str := BeyondDS.tup [unaryClock x.1,x.2.1,x.2.2.1,x.2.2.2]
@[local fun_prop] private theorem activationCode_poly : Poly activationCode := by
  unfold activationCode
  fun_prop

private def nativeActivate (A : RestrictedDec.Adversary) (x : ActData) : Str × Str :=
  let o := A.f (activationCode x)
  let cut := A.p.eval x.1.length
  ((field 0 o).take cut,(field 1 o).take cut)

private theorem nativeActivate_poly (A : RestrictedDec.Adversary) (hf : Poly A.f) : Poly (nativeActivate A) := by
  unfold nativeActivate
  dsimp only
  have hc := Poly.comp (f:=A.p.eval) (FiniteCoins.poly_eval_nat A.p)
    (show Poly (fun x : ActData => x.1.length) by fun_prop)
  have ho := Poly.comp (f:=A.f) hf activationCode_poly
  exact Poly.pair
    (Poly.comp poly_take (Poly.pair (Poly.comp (field_poly 0) ho) hc))
    (Poly.comp poly_take (Poly.pair (Poly.comp (field_poly 1) ho) hc))

private theorem nativeActivate_law (A : RestrictedDec.Adversary) (clk state input : Str) :
    (AvgPHETH.uniformDist (A.p.eval clk.length)).map (fun coins => nativeActivate A (clk,state,input,coins)) =
      A.activate clk.length state input := by
  unfold AvgPHETH.uniformDist RestrictedDec.Adversary.activate nativeActivate activationCode field
  rw [PMF.map_comp]
  simp [unaryClock_eq,Function.comp_def]

private noncomputable def keyCoinPoly : ℕ[X] := ((X+1)+X)+((4*(X+1))*X+(((X+1)+X+(X+1))*X))
private noncomputable def indexCoinPoly (A : RestrictedDec.Adversary) : ℕ[X] := X*A.p+1
private noncomputable def switchBits (A : RestrictedDec.Adversary) (n : ℕ) : ℕ := ((indexCoinPoly A).eval n).size
private noncomputable def totalCoinPoly (A : RestrictedDec.Adversary) : ℕ[X] := indexCoinPoly A+A.p+keyCoinPoly*A.p+A.p+1

private theorem keyCoinPoly_exact (n : ℕ) : keyCoinPoly.eval n = keyCoinCount n := by
  simp [keyCoinPoly,keyCoinCount]

private theorem totalCoinPoly_exact (A : RestrictedDec.Adversary) (n : ℕ) :
    (totalCoinPoly A).eval n = (indexCoinPoly A).eval n+A.p.eval n+keyCoinCount n*A.p.eval n + A.p.eval n+1 := by
  simp [totalCoinPoly,keyCoinPoly_exact]

private noncomputable def activeIndex (A : RestrictedDec.Adversary) (n : ℕ) (w : Str) : ℕ := decBin (w.take (switchBits A n))
private theorem activeIndex_poly (A : RestrictedDec.Adversary) : Poly (fun p : ℕ × Str => activeIndex A p.1 p.2) := by
  unfold activeIndex switchBits
  have hn := Poly.comp (f:=(indexCoinPoly A).eval) (FiniteCoins.poly_eval_nat _) (Poly.fst : Poly (Prod.fst : ℕ × Str → ℕ))
  have hSize : Poly Nat.size := by
    simpa only [Nat.size_eq_bits_len] using
      (Poly.comp Poly.list_length (show Poly (Nat.bits : ℕ → List Bool) from ⟨PolyProgram.natAsList⟩))
  exact Poly.comp (f:=decBin) poly_decBin
    (Poly.comp poly_take (Poly.pair Poly.snd (Poly.comp (f:=Nat.size) hSize hn)))

private def outputClock (r : Str × Str) : Str := let w := field 0 r.2; w.take (BeyondDS.decNat w)
private def targetWord (r : Str × Str) : Str := field 1 r.2
private theorem outputClock_poly : Poly outputClock := by
  unfold outputClock
  dsimp only
  have hf := Poly.comp (field_poly 0) (Poly.snd : Poly (Prod.snd : Str × Str → Str))
  exact Poly.comp poly_take (Poly.pair hf (Poly.comp BeyondDS.poly_decNat hf))
private theorem targetWord_poly : Poly targetWord := by
  unfold targetWord
  exact Poly.comp (field_poly 1) Poly.snd

abbrev PlayArgs := Str × Str × ℕ × (Str × Str) × Str × Str × Bool

/-- Run the actual two SEPRF activations using disjoint finite fair tape portions. -/
private def finishSEPRF (g : RawExpansion) (A : RestrictedDec.Adversary) (x : PlayArgs) : Bool :=
  let r := x.2.2.2.1
  let n := x.1.length
  let out := outputClock r
  let target := targetWord r
  if 1 ≤ out.length ∧ target.length = n then
    let key := nativeBundle g (target,out,x.2.2.1,readRawKids n x.2.1,x.2.2.2.2.1)
    (nativeActivate A (x.1,r.1,key,x.2.2.2.2.2.1)).2.headD false
  else x.2.2.2.2.2.2

private theorem finishSEPRF_poly (g : RawExpansion) (hg : Poly g) (A : RestrictedDec.Adversary)
    (hf : Poly A.f) : Poly (finishSEPRF g A) := by
  unfold finishSEPRF
  dsimp only
  let r (x : PlayArgs) := x.2.2.2.1
  have hOut := Poly.comp outputClock_poly (show Poly r by unfold r; fun_prop)
  have hTarget := Poly.comp targetWord_poly (show Poly r by unfold r; fun_prop)
  have hn : Poly (fun x : PlayArgs => x.1.length) := by fun_prop
  have hGood : Poly (fun x : PlayArgs => decide (1 ≤ (outputClock (r x)).length ∧ (targetWord (r x)).length = x.1.length)) := by
    simp only [Bool.decide_and]
    exact Poly.comp (f:=fun p : Bool × Bool => p.1 && p.2) Poly.bool_and
      (Poly.pair (Poly.nat_le_comp (Automatic.Poly.const 1) (Poly.comp Poly.list_length hOut))
        (Poly.nat_eq_comp (Poly.comp Poly.list_length hTarget) hn))
  have hChallenge : Poly (fun x : PlayArgs => x.2.1) := by fun_prop
  have hKids := Poly.comp (f:=fun p : ℕ × Str => readRawKids p.1 p.2) readRawKids_poly (Poly.pair hn hChallenge)
  have hIdx : Poly (fun x : PlayArgs => x.2.2.1) := by fun_prop
  have hKeyTape : Poly (fun x : PlayArgs => x.2.2.2.2.1) := by fun_prop
  have hKey := Poly.comp (f:=nativeBundle g) (nativeBundle_poly g hg)
    (Poly.pair hTarget (Poly.pair hOut (Poly.pair hIdx (Poly.pair hKids hKeyTape))))
  have hSt : Poly (fun x : PlayArgs => (r x).1) := by unfold r; fun_prop
  have hLT : Poly (fun x : PlayArgs => x.2.2.2.2.2.1) := by fun_prop
  have hLast := Poly.comp (f:=nativeActivate A) (nativeActivate_poly A hf)
    (Poly.pair (Poly.fst : Poly (Prod.fst : PlayArgs → Str)) (Poly.pair hSt (Poly.pair hKey hLT)))
  have hBit : Poly (fun x : PlayArgs => (nativeActivate A (x.1,(r x).1,
      nativeBundle g (targetWord (r x),outputClock (r x),x.2.2.1, readRawKids x.1.length x.2.1,x.2.2.2.2.1),
      x.2.2.2.2.2.1)).2.headD false) := by
    simp only [List.headD_eq_getD]
    exact Poly.list_getD_comp false (Poly.comp Poly.snd hLast) (Automatic.Poly.const 0)
  exact Poly.ite_prop hGood hBit (by fun_prop)

/-- The exact native challenge computation as a function of the original clock,
public challenge word, and full fixed tape. -/
noncomputable def reduceSEPRF (g : RawExpansion) (A : RestrictedDec.Adversary) (p : Str × Str × Str) : Bool :=
  let n := p.1.length
  let kc := (indexCoinPoly A).eval n
  let ac := A.p.eval n
  let bc := keyCoinCount n*ac
  let tape := p.2.2
  let first := tape.drop kc
  let keys := first.drop ac
  let last := keys.drop bc
  finishSEPRF g A (p.1,p.2.1,activeIndex A n (tape.take kc),
    nativeActivate A (p.1,[],BeyondDS.tup [],first.take ac),keys.take bc,last.take ac,(last.drop ac).headD false)

@[fun_prop] theorem reduceSEPRF_poly (g : RawExpansion) (hg : Poly g) (A : RestrictedDec.Adversary)
    (hf : Poly A.f) : Poly (reduceSEPRF g A) := by
  let k (p : Str × Str × Str) := (indexCoinPoly A).eval p.1.length
  let a (p : Str × Str × Str) := A.p.eval p.1.length
  let b (p : Str × Str × Str) := keyCoinCount p.1.length*a p
  let first (p : Str × Str × Str) := p.2.2.drop (k p)
  let keys (p : Str × Str × Str) := (first p).drop (a p)
  let last (p : Str × Str × Str) := (keys p).drop (b p)
  have hn : Poly (fun p : Str × Str × Str => p.1.length) := by fun_prop
  have hk : Poly k := Poly.comp (f:=(indexCoinPoly A).eval) (FiniteCoins.poly_eval_nat _) hn
  have ha : Poly a := Poly.comp (f:=A.p.eval) (FiniteCoins.poly_eval_nat _) hn
  have hb : Poly b := Poly.comp Poly.nat_mul (Poly.pair (Poly.comp keyCoinCount_poly hn) ha)
  have hTape : Poly (fun p : Str × Str × Str => p.2.2) := by fun_prop
  have hF : Poly first := Poly.comp poly_drop (Poly.pair hTape hk)
  have hK : Poly keys := Poly.comp poly_drop (Poly.pair hF ha)
  have hL : Poly last := Poly.comp poly_drop (Poly.pair hK hb)
  have hi := Poly.comp (f:=fun p : ℕ × Str => activeIndex A p.1 p.2) (activeIndex_poly A)
    (Poly.pair hn (Poly.comp poly_take (Poly.pair hTape hk)))
  have hClock : Poly (fun p : Str × Str × Str => p.1) := Poly.fst
  have hStart := Poly.comp (f:=nativeActivate A) (nativeActivate_poly A hf) (Poly.pair hClock
    (Poly.pair (Automatic.Poly.const ([] : Str)) (Poly.pair (Automatic.Poly.const (BeyondDS.tup [])) (Poly.comp poly_take (Poly.pair hF ha)))))
  have hLast := Poly.comp poly_take (Poly.pair hL ha)
  have hNoise : Poly (fun p : Str × Str × Str => ((last p).drop (a p)).headD false) := by
    simp only [List.headD_eq_getD]
    exact Poly.list_getD_comp false (Poly.comp poly_drop (Poly.pair hL ha)) (Automatic.Poly.const 0)
  have hKeys := Poly.comp poly_take (Poly.pair hK hb)
  have hw : Poly (fun p : Str × Str × Str => p.2.1) := by fun_prop
  exact Poly.comp (f:=finishSEPRF g A) (finishSEPRF_poly g hg A hf)
    (Poly.pair Poly.fst (Poly.pair hw (Poly.pair hi (Poly.pair hStart (Poly.pair hKeys (Poly.pair hLast hNoise))))))

private noncomputable def expansionAdversary (g : RawExpansion) (A : RestrictedDec.Adversary) : RestrictedDec.Adversary where
  f := fun w => BeyondDS.tup [[],[reduceSEPRF g A ((field 0 w).drop 1,field 2 w,field 3 w)]]
  p := totalCoinPoly A

private theorem expansionAdversary_valid (g : RawExpansion) (hg : Poly g) (A : RestrictedDec.Adversary)
    (hf : Poly A.f) : (expansionAdversary g A).Valid := by
  apply NativeTupleMachines.raw_of_poly
  have hc := Poly.comp poly_drop (Poly.pair (field_poly 0) (Automatic.Poly.const 1))
  have hPlay := Poly.comp (f:=reduceSEPRF g A) (reduceSEPRF_poly g hg A hf)
    (Poly.pair hc (Poly.pair (field_poly 2) (field_poly 3)))
  exact Poly.comp (f:=BeyondDS.tup) poly_tup
    (Poly.comp (f:=fun b : Bool => [[],[b]]) (by fun_prop) hPlay)

private theorem decodeNatLength (w : Str) : BeyondDS.decNat w ≤ w.length := by
  exact BeyondDS.decNat_le_length w

private theorem outputClock_length (r : Str × Str) : (outputClock r).length = selectWidth r := by
  unfold outputClock selectWidth field
  rw [List.length_take,min_eq_left (decodeNatLength _)]

private theorem targetWord_eq (r : Str × Str) : targetWord r = selectInput r := rfl

private theorem moveWidth_le (A : RestrictedDec.Adversary) (n : ℕ) (r : Str × Str)
    (hr : r ∈ (A.activate n [] (BeyondDS.tup [])).support) : selectWidth r ≤ A.p.eval n := by
  have hm : r.2.length ≤ A.p.eval n := by
    unfold RestrictedDec.Adversary.activate at hr
    obtain ⟨t,ht,hEq⟩ := PMF.mem_support_map_iff _ _ _ |>.mp hr
    rw [← hEq]
    simp
  have hField : ((BeyondDS.untup r.2).getD 0 []).length ≤ r.2.length := BeyondDS.untup_field_length_le r.2 0
  exact (decodeNatLength _).trans (hField.trans hm)

/-- For a fixed valid first move and challenge word, the two remaining tape
sections realize the exact supplied-key experiment. -/
private theorem finishSEPRF_law (g : ExpansionFamily) (A : RestrictedDec.Adversary) (clk challenge : Str)
    (k : ℕ) (raw : Bool → Node clk.length) (r : Str × Str)
    (hw : readRawKids clk.length challenge = (toRaw (raw false),toRaw (raw true)))
    (hr : r ∈ (A.activate clk.length [] (BeyondDS.tup [])).support) :
    (AvgPHETH.uniformDist (keyCoinCount clk.length*A.p.eval clk.length)).bind (fun keys =>
      (AvgPHETH.uniformDist (A.p.eval clk.length)).bind fun last =>
        (PMF.uniformOfFintype Bool).map (fun b => finishSEPRF (nativeExpand (expansionWord g)) A (clk,challenge,k,r,keys,last,b))) =
      if stageOkay clk.length r then (suppliedBundle g clk.length (selectWidth r) k (selectInput r) raw).bind (finish A clk.length r)
      else PMF.uniformOfFintype Bool := by
  unfold finishSEPRF
  dsimp only
  let n := clk.length
  let out := outputClock r
  let xs := targetWord r
  have hout : out.length = selectWidth r := outputClock_length r
  have hcap : out.length ≤ A.p.eval n := hout ▸ moveWidth_le A n r hr
  have hst : (1 ≤ out.length ∧ xs.length = n) ↔ stageOkay n r := by
    unfold stageOkay
    exact show (1 ≤ out.length ∧ (targetWord r).length = n) ↔ _ from by
      rw [hout,targetWord_eq]
  by_cases hValid : stageOkay n r
  · rw [if_pos hValid]
    have hgood : 1 ≤ (outputClock r).length ∧ (targetWord r).length = clk.length := hst.mpr hValid
    have hnoise (a : Bool) : (PMF.uniformOfFintype Bool).map (fun _ => a) = PMF.pure a := by
      change (PMF.uniformOfFintype Bool).map (Function.const Bool a) = _
      apply PMF.map_const
    simp only [if_pos hgood,hnoise,hw]
    let key (w : Str) := nativeBundle (nativeExpand (expansionWord g)) (xs,out,k,(toRaw (raw false),toRaw (raw true)),w)
    let answer (ky : Str) (t : Str) := (nativeActivate A (clk,r.1,ky,t)).2.headD false
    change (AvgPHETH.uniformDist _).bind (fun w => (AvgPHETH.uniformDist _).map (answer (key w))) = _
    have hAns (ky : Str) : (AvgPHETH.uniformDist (A.p.eval n)).map (answer ky) = finish A n r ky := by
      unfold answer finish
      rw [← nativeActivate_law A clk r.1 ky,PMF.map_comp]
      rfl
    have he : (fun w => (AvgPHETH.uniformDist (A.p.eval n)).map (answer (key w))) =
        fun w => finish A n r (key w) := funext (fun w => hAns (key w))
    rw [he]
    have hmap : ((AvgPHETH.uniformDist (keyCoinCount n*A.p.eval n)).map key).bind (finish A n r) =
        (AvgPHETH.uniformDist (keyCoinCount n*A.p.eval n)).bind (fun w => finish A n r (key w)) :=
      PMF.bind_map _ _ _
    rw [← hmap]
    have hkey : (AvgPHETH.uniformDist (keyCoinCount n*A.p.eval n)).map key =
        suppliedBundle g n (selectWidth r) k (selectInput r) raw := by
      have ht (w : Str) : key (w.take (keyCoinCount n*out.length)) = key w := by
        have hLen : xs.length = n := hgood.2
        exact (show nativeBundle (nativeExpand (expansionWord g))
          (xs,out,k,(toRaw (raw false),toRaw (raw true)),w.take (keyCoinCount n*out.length)) =
          nativeBundle (nativeExpand (expansionWord g)) (xs,out,k,(toRaw (raw false),toRaw (raw true)),w) from
          by simpa only [hLen] using nativeBundle_take (nativeExpand (expansionWord g)) xs out k
              (toRaw (raw false),toRaw (raw true)) w)
      rw [show key = key ∘ List.take (keyCoinCount n*out.length) from funext (fun w => (ht w).symm),
        ← PMF.map_comp,uniformDist_take _ _ (Nat.mul_le_mul_left _ hcap)]
      have hK := nativeBundle_law g n k xs out hgood.2 raw
      simpa only [key,hout,show xs = selectInput r from rfl] using hK
    rw [hkey]
  · rw [if_neg hValid]
    have hbad : ¬(1 ≤ (outputClock r).length ∧ (targetWord r).length = clk.length) := hst.not.mpr hValid
    simp only [if_neg hbad,PMF.bind_const]
    exact PMF.map_id _

private def takePart (k : ℕ) (f : Str → Str) (w : Str) : Str × Str := (f (w.take k),w.drop k)

private theorem fair_head_last :
    (AvgPHETH.uniformDist 1).map (fun w => w.headD false) = PMF.uniformOfFintype Bool := by
  rw [show (1 : ℕ) = 0+1 by decide,uniformDist_succ,uniformDist_zero,PMF.map_bind]
  simp [PMF.pure_map]

private theorem indexLaw (A : RestrictedDec.Adversary) (n : ℕ) :
    (AvgPHETH.uniformDist ((indexCoinPoly A).eval n)).map (activeIndex A n) =
      (PMF.uniformOfFintype (Fin (2^switchBits A n))).map Fin.val := by
  unfold activeIndex
  change (AvgPHETH.uniformDist _).map (decBin ∘ List.take (switchBits A n)) = _
  rw [← PMF.map_comp,uniformDist_take _ _ (by unfold switchBits; exact HILLBridge.size_le_budget _),HILLBridge.uniform_decBin]

/-- Independent section laws for the one polynomial tape handed to the reduction. -/
private theorem reduceSEPRF_law (g : ExpansionFamily) (A : RestrictedDec.Adversary) (clk challenge : Str)
    (raw : Bool → Node clk.length) (hw : readRawKids clk.length challenge = (toRaw (raw false),toRaw (raw true))) :
    (AvgPHETH.uniformDist ((totalCoinPoly A).eval clk.length)).map (fun tape =>
      reduceSEPRF (nativeExpand (expansionWord g)) A (clk,challenge,tape)) =
      (PMF.uniformOfFintype (Fin (2^switchBits A clk.length))).bind fun k =>
        guessSupplied g A clk.length k.val raw := by
  let n := clk.length
  let i := (indexCoinPoly A).eval n
  let a := A.p.eval n
  let b := keyCoinCount n*a
  let φ₄ (w : Str) := (w.take a,(w.drop a).headD false)
  let φ₃ (w : Str) := (w.take b,φ₄ (w.drop b))
  let φ₂ (w : Str) := (w.take a,φ₃ (w.drop a))
  let φ₁ (w : Str) := (activeIndex A n (w.take i),φ₂ (w.drop i))
  let play (p : ℕ × Str × Str × Str × Bool) :=
    finishSEPRF (nativeExpand (expansionWord g)) A (clk,challenge,p.1,
      nativeActivate A (clk,[],BeyondDS.tup [],p.2.1),p.2.2.1,p.2.2.2.1,p.2.2.2.2)
  have e : (fun w => reduceSEPRF (nativeExpand (expansionWord g)) A (clk,challenge,w)) = play ∘ φ₁ := rfl
  have h₁ := fairSplitMap i (a+(b+(a+1))) (activeIndex A n) φ₂
  have h₂ := fairSplitMap a (b+(a+1)) id φ₃
  have h₃ := fairSplitMap b (a+1) id φ₄
  have h₄ := fairSplitMap a 1 id (fun w => w.headD false)
  simp only [id_eq,PMF.map_id] at h₂ h₃ h₄
  change (AvgPHETH.uniformDist (a+1)).map φ₄ = _ at h₄
  change (AvgPHETH.uniformDist (b+(a+1))).map φ₃ = _ at h₃
  change (AvgPHETH.uniformDist (a+(b+(a+1)))).map φ₂ = _ at h₂
  change (AvgPHETH.uniformDist (i+(a+(b+(a+1))))).map φ₁ = _ at h₁
  rw [e,totalCoinPoly_exact,show i+a+b+a+1 = i+(a+(b+(a+1))) by omega,← PMF.map_comp,h₁,h₂,h₃,h₄,fair_head_last,indexLaw]
  simp only [PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,play]
  apply congrArg (fun f => (PMF.uniformOfFintype (Fin (2^switchBits A n))).bind f)
  funext k
  unfold guessSupplied
  rw [← nativeActivate_law A clk [] (BeyondDS.tup []),PMF.bind_map]
  apply finiteKeySupport
  intro t ht
  have hr : nativeActivate A (clk,[],BeyondDS.tup [],t) ∈ (A.activate n [] (BeyondDS.tup [])).support := by
    rw [← nativeActivate_law A clk [] (BeyondDS.tup [])]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨t,ht,rfl⟩
  exact finishSEPRF_law g A clk challenge k.val raw _ hw hr

private theorem reduction_act (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n : ℕ)
    (raw : Bool → Node n) :
    (((expansionAdversary (nativeExpand (expansionWord g)) A).activate n [] (kidsWord raw)).map
        (fun r => r.2.headD false)) =
      (PMF.uniformOfFintype (Fin (2^switchBits A n))).bind (fun k => guessSupplied g A n k.val raw) := by
  let clk := (encNat n).drop 1
  have hclk : clk.length = n := by simp [clk,encNat]
  have hLen : 1 ≤ (totalCoinPoly A).eval n := by rw [totalCoinPoly_exact]; omega
  have he : (((expansionAdversary (nativeExpand (expansionWord g)) A).activate n [] (kidsWord raw)).map
        (fun r => r.2.headD false)) =
    (AvgPHETH.uniformDist ((totalCoinPoly A).eval n)).map (fun t =>
      reduceSEPRF (nativeExpand (expansionWord g)) A (clk,kidsWord raw,t)) := by
    unfold RestrictedDec.Adversary.activate expansionAdversary AvgPHETH.uniformDist
    rw [PMF.map_comp,PMF.map_comp]
    congr 1
    funext t
    simp [Function.comp_def,field,BeyondDS.untup_tup_checked,clk,List.take_of_length_le,hLen]
  rw [he]
  have help (clock : Str) (m : ℕ) (h : clock.length = m) (r : Bool → Node m) :
      (AvgPHETH.uniformDist ((totalCoinPoly A).eval m)).map (fun t =>
        reduceSEPRF (nativeExpand (expansionWord g)) A (clock,kidsWord r,t)) =
      (PMF.uniformOfFintype (Fin (2^switchBits A m))).bind (fun k => guessSupplied g A m k.val r) := by
    subst m
    exact reduceSEPRF_law g A clock (kidsWord r) r (readRawKids_kidsWord r)
  exact help clk n hclk raw

private theorem finishDepth_law (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n : ℕ) :
    guessDepth g A n (2^switchBits A n) =
    (A.activate n [] (BeyondDS.tup [])).bind fun r =>
      if stageOkay n r then ((TwoKeyBundle.scheme (family g)).setup n (selectWidth r)).bind (finish A n r)
      else PMF.uniformOfFintype Bool := by
  unfold guessDepth
  apply finiteKeySupport
  intro r hr
  by_cases h : stageOkay n r
  · have hSup := moveWidth_le A n r hr
    have hMul := Nat.mul_le_mul_right n hSup
    have hBound := Nat.lt_size_self ((indexCoinPoly A).eval n)
    have h' : selectWidth r*n ≤ 2^switchBits A n := by
      have hC : A.p.eval n*n ≤ (indexCoinPoly A).eval n := by simp [indexCoinPoly,Nat.mul_comm]
      exact hMul.trans (hC.trans hBound.le)
    simp only [if_pos h,mixedBundle_terminal g n (selectWidth r) _ (selectInput r) h.2 h']
  · simp [h]

private theorem treeGame_eq_mixture (g : ExpansionFamily) (A : RestrictedDec.Adversary) (n : ℕ) :
    seprfGame (TwoKeyBundle.scheme (family g)) A n =
      (PMF.uniformOfFintype Bool).bind (fun b => (guessDepth g A n (if b then 0 else 2^switchBits A n)).map (scoreGuess b)) := by
  have hReal := finishDepth_law g A n
  let M := fun r : Str × Str => if stageOkay n r then
      ((TwoKeyBundle.scheme (family g)).setup n (selectWidth r)).bind (finish A n r)
    else PMF.uniformOfFintype Bool
  have hZero : guessDepth g A n 0 = (A.activate n [] (BeyondDS.tup [])).bind fun r =>
      if stageOkay n r then
        (((TwoKeyBundle.scheme (family g)).sim1 n (selectWidth r) (selectInput r)).bind fun ek =>
          (AvgPHETH.uniformDist (selectWidth r)).bind ((TwoKeyBundle.scheme (family g)).sim2 ek)).bind (finish A n r)
      else PMF.uniformOfFintype Bool := by simp [guessDepth,mixedBundle_zero]
  unfold seprfGame
  have h (b : Bool) : (guessDepth g A n (if b then 0 else 2^switchBits A n)).map (scoreGuess b) =
      (A.activate n [] (BeyondDS.tup [])).bind fun r =>
        if stageOkay n r then
          (if b then (((TwoKeyBundle.scheme (family g)).sim1 n (selectWidth r) (selectInput r)).bind fun ek =>
            (AvgPHETH.uniformDist (selectWidth r)).bind ((TwoKeyBundle.scheme (family g)).sim2 ek))
          else (TwoKeyBundle.scheme (family g)).setup n (selectWidth r)).bind fun key =>
            (A.activate n r.1 key).map (fun r1 => decide (r1.2.headD false = b))
        else PMF.uniformOfFintype Bool := by
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.true_eq, hZero,hReal,PMF.map_bind] <;>
      apply congrArg (fun f => (A.activate n [] (BeyondDS.tup [])).bind f) <;> funext r <;>
      by_cases hr : stageOkay n r <;> simp [hr,finish,PMF.map_bind,PMF.map_comp,
        Function.comp_def,scoreGuess,uniform_scoreGuess]
  simp only [h]
  rw [PMF.bind_comm]
  apply congrArg (fun f => (A.activate n [] (BeyondDS.tup [])).bind f)
  funext r
  by_cases hr : stageOkay n r
  · have hw : 1 ≤ BeyondDS.decNat ((BeyondDS.untup r.2).getD 0 []) ∧
      ((BeyondDS.untup r.2).getD 1 []).length = n := hr
    rw [if_pos hw]
    simp only [if_pos hr]
    rfl
  · have hw : ¬(1 ≤ BeyondDS.decNat ((BeyondDS.untup r.2).getD 0 []) ∧
      ((BeyondDS.untup r.2).getD 1 []).length = n) := hr
    rw [if_neg hw]
    simp only [if_neg hr,PMF.bind_const]

private theorem lossBound (A : RestrictedDec.Adversary) : NoisyOWMPC.PolyBounded (fun n => 2^switchBits A n) := by
  let B : ℕ[X] := 2*(indexCoinPoly A+1)
  obtain ⟨d,hd⟩ := EncodedSize.uniformPowBound_of_polynomial B (fun n : ℕ => n)
    (fun n => B.eval n) (fun n => n+2) 1 (fun _ => by omega) (fun _ => by simp) (fun _ => le_rfl)
  refine ⟨d,fun n => le_trans ?_ (hd n)⟩
  simpa [B,switchBits] using HILLBridge.two_pow_size_le ((indexCoinPoly A).eval n)

/-- Exact computational security of the concrete equivocable tree, using the
fixed-width expansion hypothesis and one uniform finite-coin adversary. -/
theorem treeKeyGame_secure (g : ExpansionFamily) (hg : PolyTimeComputable (expansionWord g))
    (hp : ExpansionPseudorandom g) : ∀ A : RestrictedDec.Adversary, A.Valid → NoisyOWMPC.Negligible fun n =>
      |((seprfGame (TwoKeyBundle.scheme (family g)) A n) true).toReal - 1/2| := by
  intro A hA
  let D := expansionAdversary (nativeExpand (expansionWord g)) A
  let conv := @PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable
  have hD : D.Valid := expansionAdversary_valid _ (poly_nativeExpand _ (conv hg)) A (conv hA)
  have h := hp D hD
  let avg (n : ℕ) : ℝ :=
    |((averageSupplied g A n (switchBits A n) ((PMF.uniformOfFintype (Seed n)).map (g n))) true).toReal -
      ((averageSupplied g A n (switchBits A n) (PMF.uniformOfFintype (Bool → Node n))) true).toReal|
  have he (n : ℕ) :
      ((AvgPHETH.uniformDist n).bind fun w => (D.activate n [] (expansionWord g w)).map (fun r => r.2.headD false)) =
        averageSupplied g A n (switchBits A n) ((PMF.uniformOfFintype (Seed n)).map (g n)) := by
    unfold AvgPHETH.uniformDist averageSupplied
    simp only [PMF.bind_map,Function.comp_def,expansionWord_kidsWord]
    simp only [D,reduction_act]
    exact PMF.bind_comm _ _ _
  have hi (n : ℕ) :
      ((AvgPHETH.uniformDist (2*(n+1))).bind fun w => (D.activate n [] w).map (fun r => r.2.headD false)) =
        averageSupplied g A n (switchBits A n) (PMF.uniformOfFintype (Bool → Node n)) := by
    rw [← kidsWord_uniform,PMF.bind_map]
    simp only [D,Function.comp_def,reduction_act,averageSupplied]
    exact PMF.bind_comm _ _ _
  have hAvg : NoisyOWMPC.Negligible avg := by
    simp only [ExpansionPseudorandom,he,hi] at h
    exact h
  have hLoss := HybridAverages.negligible_mul_of_polyBounded (lossBound A) hAvg
  refine ⟨fun _ => abs_nonneg _,?_⟩
  intro c hc
  obtain ⟨t,ht⟩ := hLoss.2 c hc
  refine ⟨t,fun n hn => ?_⟩
  dsimp only
  rw [treeGame_eq_mixture,guessAdvantage_eq_half]
  have ha := ht n hn
  have hGap := averageSupplied_gap g A n (switchBits A n)
  dsimp only at hGap
  simp only [avg,hGap,abs_div,abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2^switchBits A n : ℕ) : ℝ))] at ha
  have hPos : (0 : ℝ) < ((2^switchBits A n : ℕ) : ℝ) := by positivity
  rw [mul_div_cancel₀ _ hPos.ne'] at ha
  have h0 : (0 : ℝ) ≤ |((guessDepth g A n 0) true).toReal - ((guessDepth g A n (2^switchBits A n)) true).toReal| := abs_nonneg _
  simp only [if_true,Bool.false_eq_true,if_false]
  linarith

end PPSLattice.TwoKeyTree
end FILE_SEPRFReductionProgram

open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem solution (g : TwoKeyTree.ExpansionFamily) (hg : PolyTimeComputable (TwoKeyTree.expansionWord g))
    (hp : TwoKeyTree.ExpansionPseudorandom g) :
    ∀ A : RestrictedDec.Adversary, A.Valid → NoisyOWMPC.Negligible fun lam =>
      |((seprfGame (TwoKeyBundle.scheme (TwoKeyTree.family g)) A lam) true).toReal - 1 / 2| := by
  exact TwoKeyTree.treeKeyGame_secure g hg hp
