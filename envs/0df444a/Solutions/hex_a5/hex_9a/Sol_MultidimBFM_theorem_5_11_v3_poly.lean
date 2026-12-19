-- Prove2me | solution 1 for MultidimBFM.theorem_5_11_v3_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:48:32.613264+00:00
-- url     : https://prove2.me/submissions/9bc68a15-8ad6-4735-bc06-bb3dde570aee

import Definitions.hex_c1.hex_4a.Def_MBFM511_C7

set_option autoImplicit false

namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47

def e1 : ℕ := prologue.length
def e2 : ℕ := e1 + clen S1
def e3 : ℕ := e2 + 16
def e4 (R Dd : ℕ) : ℕ := e3 + clen (S2a R Dd)
def e5 (R Dd : ℕ) : ℕ := e4 R Dd + 16
def e6 (R Dd : ℕ) (p : ℚ) : ℕ := e5 R Dd + clen (S2b R Dd p)
def e7 (R Dd : ℕ) (p : ℚ) : ℕ := e6 R Dd p + 1
def PLc5 (R Dd : ℕ) (p : ℚ) : ℕ := e7 R Dd p + clen S3

def PP5 (R Dd : ℕ) (p : ℚ) : Program :=
  prologue ++ comp S1 e1 ++ coinLoop e2 ++ comp (S2a R Dd) e3 ++ coinLoop (e4 R Dd) ++
    comp (S2b R Dd p) (e5 R Dd) ++ [Instr.sample 31 33 27] ++ comp S3 (e7 R Dd p)

theorem A5_clen (S : St) (b : ℕ) : (comp S b).length = clen S := by
  induction S generalizing b with
  | seq s t ihs iht => simp [comp, clen, ihs, iht]
  | ite x y s t ihs iht => simp [comp, clen, ihs, iht, jmp]; omega
  | loop x y s ih => simp [comp, clen, ih, jmp]; omega
  | _ => simp [comp, clen]

theorem A5_coinLoop_len (b : ℕ) : (coinLoop b).length = 16 := by
  simp [coinLoop, jmp, comp, coinBody, clen]

theorem A5_PP_len (R Dd : ℕ) (p : ℚ) : (PP5 R Dd p).length = PLc5 R Dd p := by
  simp only [PP5, PLc5, e7, e6, e5, e4, e3, e2, e1, List.length_append, A5_clen, A5_coinLoop_len,
    List.length_singleton]

theorem A5_emb {P pre c post : List Instr} (hP : P = pre ++ c ++ post) {b : ℕ}
    (hb : b = pre.length) : Emb P b c := by
  intro j hj
  subst hP hb
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ hj]

section Emb
variable (R Dd : ℕ) (p : ℚ)

theorem A5_emb_pro : Emb (PP5 R Dd p) 0 prologue :=
  A5_emb (pre := []) (post := comp S1 e1 ++ coinLoop e2 ++ comp (S2a R Dd) e3 ++
    coinLoop (e4 R Dd) ++ comp (S2b R Dd p) (e5 R Dd) ++ [Instr.sample 31 33 27] ++
    comp S3 (e7 R Dd p)) (by simp [PP5]) rfl

theorem A5_emb_S1 : Emb (PP5 R Dd p) e1 (comp S1 e1) :=
  A5_emb (pre := prologue) (post := coinLoop e2 ++ comp (S2a R Dd) e3 ++
    coinLoop (e4 R Dd) ++ comp (S2b R Dd p) (e5 R Dd) ++ [Instr.sample 31 33 27] ++
    comp S3 (e7 R Dd p)) (by simp [PP5]) rfl

theorem A5_emb_coin1 : Emb (PP5 R Dd p) e2 (coinLoop e2) :=
  A5_emb (pre := prologue ++ comp S1 e1) (post := comp (S2a R Dd) e3 ++
    coinLoop (e4 R Dd) ++ comp (S2b R Dd p) (e5 R Dd) ++ [Instr.sample 31 33 27] ++
    comp S3 (e7 R Dd p)) (by simp [PP5]) (by simp [e2, e1, A5_clen])

theorem A5_emb_S2a : Emb (PP5 R Dd p) e3 (comp (S2a R Dd) e3) :=
  A5_emb (pre := prologue ++ comp S1 e1 ++ coinLoop e2) (post :=
    coinLoop (e4 R Dd) ++ comp (S2b R Dd p) (e5 R Dd) ++ [Instr.sample 31 33 27] ++
    comp S3 (e7 R Dd p)) (by simp [PP5]) (by simp [e3, e2, e1, A5_clen, A5_coinLoop_len]; omega)

theorem A5_emb_coin2 : Emb (PP5 R Dd p) (e4 R Dd) (coinLoop (e4 R Dd)) :=
  A5_emb (pre := prologue ++ comp S1 e1 ++ coinLoop e2 ++ comp (S2a R Dd) e3) (post :=
    comp (S2b R Dd p) (e5 R Dd) ++ [Instr.sample 31 33 27] ++
    comp S3 (e7 R Dd p)) (by simp [PP5])
    (by simp [e4, e3, e2, e1, A5_clen, A5_coinLoop_len]; omega)

theorem A5_emb_S2b : Emb (PP5 R Dd p) (e5 R Dd) (comp (S2b R Dd p) (e5 R Dd)) :=
  A5_emb (pre := prologue ++ comp S1 e1 ++ coinLoop e2 ++ comp (S2a R Dd) e3 ++
    coinLoop (e4 R Dd)) (post := [Instr.sample 31 33 27] ++
    comp S3 (e7 R Dd p)) (by simp [PP5])
    (by simp [e5, e4, e3, e2, e1, A5_clen, A5_coinLoop_len]; omega)

theorem A5_emb_S3 : Emb (PP5 R Dd p) (e7 R Dd p) (comp S3 (e7 R Dd p)) :=
  A5_emb (pre := prologue ++ comp S1 e1 ++ coinLoop e2 ++ comp (S2a R Dd) e3 ++
    coinLoop (e4 R Dd) ++ comp (S2b R Dd p) (e5 R Dd) ++ [Instr.sample 31 33 27]) (post := [])
    (by simp [PP5]) (by simp [e7, e6, e5, e4, e3, e2, e1, A5_clen, A5_coinLoop_len]; omega)

theorem A5_get_sample : (PP5 R Dd p).getD (e6 R Dd p) Instr.halt = Instr.sample 31 33 27 := by
  have h := A5_emb (P := PP5 R Dd p) (pre := prologue ++ comp S1 e1 ++ coinLoop e2 ++
    comp (S2a R Dd) e3 ++ coinLoop (e4 R Dd) ++ comp (S2b R Dd p) (e5 R Dd))
    (c := [Instr.sample 31 33 27]) (post := comp S3 (e7 R Dd p)) (by simp [PP5])
    (b := e6 R Dd p) (by simp [e6, e5, e4, e3, e2, e1, A5_clen, A5_coinLoop_len]; omega)
  have := h 0 (by simp)
  simpa using this

theorem A5_get_halt : (PP5 R Dd p).getD (PLc5 R Dd p) Instr.halt = Instr.halt := by
  rw [List.getD_eq_default _ _ (by rw [A5_PP_len])]

end Emb

theorem A5_MemRel_set31 {L : Lay} (hL : L.ok) {h : HS} {m : Memory} (hm : MemRel L h m)
    (x : ℚ) (w : ℕ) :
    MemRel L { h with sc := Function.update h.sc 31 x, w := w } (m.set 31 x) := by
  obtain ⟨hsc, h32, h33, h34, har, hqb, hrb, hol, hout⟩ := hm
  obtain ⟨hH, hQ, hR⟩ := hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases e : j = 31
    · subst e; simp [Memory.set]
    · have : (j : ℤ) ≠ 31 := by omega
      simp [Memory.set, this, Function.update, e, hsc j hj]
  · simp [Memory.set, h32]
  · simp [Memory.set, h33]
  · simp [Memory.set, h34]
  · intro o ho i hi
    have : (L.H : ℤ) + 16 * (i : ℤ) + (o : ℤ) ≠ 31 := by omega
    simp [Memory.set, this, har o ho i hi]
  · intro t ht
    have : (L.QB : ℤ) + (t : ℤ) ≠ 31 := by omega
    simp [Memory.set, this, hqb t ht]
  · intro t ht
    have : (L.RB : ℤ) + (t : ℤ) ≠ 31 := by omega
    simp [Memory.set, this, hrb t ht]
  · simp [Memory.set, hol]
  · intro t ht
    have : (-2 : ℤ) - (t : ℤ) ≠ 31 := by omega
    simp [Memory.set, this, hout t ht]

theorem A5_S2Post_upd {L : Lay} {O : Oracle} {n k : ℕ} {owner : Fin n → Fin k} {B : ℚ}
    {R Dd : ℕ} {p : ℚ} {r1 : Fin n → Bool} {r2 : Fin (n + 1) → Bool} {h : HS}
    (hp : S2Post L O owner B R Dd p r1 r2 h) (x : ℚ) (w : ℕ) :
    S2Post L O owner B R Dd p r1 r2 { h with sc := Function.update h.sc 31 x, w := w } := by
  obtain ⟨hc, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hp
  obtain ⟨c1, c2, c3, c4⟩ := hc
  refine ⟨⟨?_, ?_, ?_, c4⟩, ?_, ?_, h4, h5, h6, h7, h8, h9, h10, ?_, h12, h13, h14, h15⟩ <;>
    simp_all [Function.update, rN, rONE, rZERO, rK, rB]

theorem A5_sampleLaw_mem {l : List ℚ} (hv : (∀ q ∈ l, 0 ≤ q) ∧ l.sum = 1) {t : ℤ}
    (ht : t ∈ (sampleLaw l).support) : 0 ≤ t ∧ t < l.length := by
  have hs : (∑ t : Fin l.length, ENNReal.ofReal ((l.get t : ℚ) : ℝ)) = 1 ∧ ∀ q ∈ l, 0 ≤ q := by
    refine ⟨?_, hv.1⟩
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      have := hv.1 _ (List.get_mem l i); exact_mod_cast this)]
    have : (∑ i : Fin l.length, ((l.get i : ℚ) : ℝ)) = 1 := by
      have h1 : (∑ i : Fin l.length, l.get i) = l.sum := by
        rw [← List.sum_ofFn, List.ofFn_get]
      have : ((∑ i : Fin l.length, l.get i : ℚ) : ℝ) = 1 := by rw [h1, hv.2]; simp
      push_cast at this; exact this
    rw [this, ENNReal.ofReal_one]
  rw [sampleLaw, dif_pos hs, PMF.support_map] at ht
  obtain ⟨y, hy, rfl⟩ := ht
  obtain ⟨a, _, ha⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  have := (PMF.mem_support_pure_iff _ _).1 ha
  subst this
  exact ⟨by simp, by simp⟩

theorem A5_bZ_le (z : ℤ) : bitSizeZ z ≤ z.natAbs := by
  unfold bitSizeZ; exact Nat.size_le.2 (Nat.lt_two_pow_self)

theorem A5_bQ_nat (x : ℕ) : bitSizeQ (x : ℚ) = Nat.size x + 1 := by
  simp [bitSizeQ, Nat.size_one]

theorem A5_mem_bits {q : ℚ} {l : List ℚ} (h : q ∈ l) : bitSizeQ q ≤ listBits l := by
  unfold listBits
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := bitSizeQ) h)
  omega

theorem A5_mechInput_len {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) :
    (mechInput owner σ B).length = n + 4 := by
  simp [mechInput, headerInput]

theorem A5_len_bits (l : List ℚ) : l.length ≤ listBits l := by unfold listBits; omega

def Mof5 (R Dd : ℕ) (p : ℚ) {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) : ℕ :=
  σ + listBits (mechInput owner σ B) + (PLc5 R Dd p + R + Dd + listBits [p, 1 - p])

theorem A5_M_facts (R Dd : ℕ) (p : ℚ) {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) :
    n + 4 ≤ Mof5 R Dd p owner σ B ∧ σ ≤ Mof5 R Dd p owner σ B ∧
    PLc5 R Dd p ≤ Mof5 R Dd p owner σ B ∧
    listBits (mechInput owner σ B) ≤ Mof5 R Dd p owner σ B ∧
    bitSizeQ B ≤ Mof5 R Dd p owner σ B ∧ bitSizeQ (k : ℚ) ≤ Mof5 R Dd p owner σ B ∧
    bitSizeQ (σ : ℚ) ≤ Mof5 R Dd p owner σ B ∧ R ≤ Mof5 R Dd p owner σ B ∧
    Dd ≤ Mof5 R Dd p owner σ B ∧ bitSizeQ p ≤ Mof5 R Dd p owner σ B ∧
    listBits [p, 1 - p] ≤ Mof5 R Dd p owner σ B := by
  have hp : bitSizeQ p ≤ listBits [p, 1 - p] := A5_mem_bits (by simp)
  have hl := A5_len_bits (mechInput owner σ B)
  rw [A5_mechInput_len] at hl
  have hB : bitSizeQ B ≤ listBits (mechInput owner σ B) :=
    A5_mem_bits (by simp [mechInput])
  have hk : bitSizeQ (k : ℚ) ≤ listBits (mechInput owner σ B) :=
    A5_mem_bits (by simp [mechInput, headerInput])
  have hs : bitSizeQ (σ : ℚ) ≤ listBits (mechInput owner σ B) :=
    A5_mem_bits (by simp [mechInput, headerInput])
  unfold Mof5
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

theorem A5_AW (R Dd : ℕ) (p : ℚ) {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) :
    (layOf n k (PLc5 R Dd p)).AW ≤ Mof5 R Dd p owner σ B + 9 := by
  obtain ⟨h1, -, -, -, -, hk, -⟩ := A5_M_facts R Dd p owner σ B
  set M := Mof5 R Dd p owner σ B
  rw [A5_bQ_nat] at hk
  have hk2 : k < 2 ^ M := lt_of_lt_of_le (Nat.lt_size_self k)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hn2 : n < 2 ^ M := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
  have h1M : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  unfold Lay.AW layOf
  apply Nat.size_le.2
  simp only
  rw [pow_add]
  nlinarith

theorem A5_QB (R Dd : ℕ) (p : ℚ) {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) :
    Nat.size (layOf n k (PLc5 R Dd p)).QB ≤ Mof5 R Dd p owner σ B + 9 := by
  have := A5_AW R Dd p owner σ B
  unfold Lay.AW at this
  refine le_trans (Nat.size_le_size ?_) this
  simp [layOf]; omega

theorem A5_CW (R Dd : ℕ) (p : ℚ) {n k : ℕ} (owner : Fin n → Fin k) (σ : ℕ) (B : ℚ) :
    (layOf n k (PLc5 R Dd p)).CW ≤ 100 * Mof5 R Dd p owner σ B + 1000 := by
  have h1 := A5_AW R Dd p owner σ B
  obtain ⟨-, -, h3, -⟩ := A5_M_facts R Dd p owner σ B
  have h4 : Nat.size (layOf n k (PLc5 R Dd p)).PL ≤ PLc5 R Dd p :=
    Nat.size_le.2 Nat.lt_two_pow_self
  unfold Lay.CW; omega

theorem A5_ownb {n k : ℕ} (owner : Fin n → Fin k) (M : ℕ) (hkb : bitSizeQ (k : ℚ) ≤ M)
    (e : Fin n) : bitSizeQ (((owner e : ℕ) : ℚ)) ≤ M := by
  rw [A5_bQ_nat] at hkb ⊢
  have := Nat.size_le_size (le_of_lt (owner e).2)
  omega

def cast0 {n : ℕ} (r : Fin (n - 0) → Bool) : Fin n → Bool := fun e => r ⟨e.1, by omega⟩

noncomputable def muP5 {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ)
    (p : ℚ) : PMF (List ℚ) :=
  (PMF.uniformOfFintype (Fin (n - 0) → Bool)).bind (fun r1 =>
    (PMF.uniformOfFintype (Fin (n + 1 - 0) → Bool)).bind (fun r2 =>
      (sampleLaw [p, 1 - p]).bind (fun t =>
        PMF.pure (outR O owner B R Dd (splitOf owner (cast0 r1))
          (splitOf owner (coinB (cast0 r2))) (coinJ (cast0 r2)) t))))

theorem A5_total (X : ℕ) (hX : 1000 ≤ X) (E : ℕ) (hE : 17 ≤ E) (a b c d f g s h : ℕ)
    (ha : a ≤ X ^ 3) (hb : b ≤ X ^ 5) (hc : c ≤ X ^ 3) (hd : d ≤ X ^ (E - 1))
    (hf : f ≤ X ^ 3) (hg : g ≤ X ^ E) (hs : s ≤ X ^ 6 + X + 200) (hh : h ≤ X ^ 10) :
    a + b + c + d + f + g + s + h + 1 ≤ X ^ (E + 1) := by
  have h1 : ∀ j ≤ E, X ^ j ≤ X ^ E := fun j hj => Nat.pow_le_pow_right (by omega) hj
  have h3 := h1 3 (by omega); have h5 := h1 5 (by omega); have h6 := h1 6 (by omega)
  have h10 := h1 10 (by omega); have h1' := h1 1 (by omega); have hE1 := h1 (E - 1) (by omega)
  have h0 : 1 ≤ X ^ E := Nat.one_le_pow _ _ (by omega)
  have : X ^ (E + 1) = X * X ^ E := by ring
  rw [this]; simp only [pow_one] at h1'
  nlinarith

theorem A5_readList_qb {L : Lay} {h : HS} {m : Memory} (hm : MemRel L h m) {n : ℕ}
    (hn : n ≤ L.N) : readList m (L.QB : ℤ) n = qList h n := by
  simp [readList, qList]
  rw [List.map_flatMap]
  have e : ∀ (l : List ℕ) (g : ℕ → ℚ), List.flatMap (fun a => [g a]) l = l.map g := by
    intro l g; induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [List.map_cons, List.map_nil]
  rw [e]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  exact hm.2.2.2.2.2.1 t (by omega)

theorem A5_outList (m : Memory) (N : ℕ) (g : ℕ → ℚ) (h1 : m (-1) = (N : ℚ))
    (h : ∀ t < N, m (-2 - (t:ℤ)) = g t) : outList m = (List.range N).map g := by
  unfold outList
  rw [h1]
  simp only [Int.floor_natCast, Int.toNat_natCast]
  simp
  rw [List.map_flatMap]
  have e : ∀ (l : List ℕ) (g : ℕ → ℚ), List.flatMap (fun a => [g a]) l = l.map g := by
    intro l g; induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [List.map_cons, List.map_nil]
  rw [e]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  rw [show -(t : ℤ) - 2 = -2 - (t : ℤ) by ring]
  exact h t ht

theorem A5_poly_a (M : ℕ) : 1000 * (M + 5) * (4 * M + 19) ≤ (M + 1000) ^ 3 := by
  nlinarith [sq_nonneg M]

theorem A5_poly_b (M : ℕ) :
    (M + 2) * (4 * (100 * M + 1000) + 200 + 2 * (M + 2)) ≤ (M + 1000) ^ 3 := by
  nlinarith [sq_nonneg M]

theorem A5_range_getD (l : List ℚ) : (List.range l.length).map (fun t => l.getD t 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

theorem A5_outR_len {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (R Dd : ℕ)
    (ω ω' : Split k) (j : Bool) (t : ℤ) : (outR O owner B R Dd ω ω' j t).length = n + k := by
  unfold outR; split_ifs <;> simp [encSet]

theorem A5_pvalid {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ q ∈ [p, 1 - p], 0 ≤ q) ∧ [p, 1 - p].sum = 1 := by
  refine ⟨?_, by simp⟩
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> linarith

set_option maxHeartbeats 4000000 in
theorem A5_chain {n k : ℕ} (hk : 0 < k) (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ)
    (hv : IsValuation v) (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i)) (O : Oracle)
    (hO : IsCDemandOracle owner v c O) (σ : ℕ) (hrat : IsRatInstance σ v c) (B : ℚ) (hB : 0 < B)
    (D : ℕ) (hD : 0 < D) (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Ev (PP5 D D p) O (initState (mechInput owner σ B)) (muP5 O owner B D D p)
      ((Mof5 D D p owner σ B + 1000) ^ (D + 18)) := by
  unfold muP5
  set M := Mof5 D D p owner σ B with hMdef
  set L := layOf n k (PLc5 D D p) with hLdef
  have hL : L.ok := layOf_ok n k _
  obtain ⟨hOK, hcd⟩ := ok511 owner v hv c O hO σ hrat
  obtain ⟨hn4, hσM, hPLM, hlbM, hBb, hkb, hσb, hRM, hDM, hpM, hlpM⟩ := A5_M_facts D D p owner σ B
  have hnM : n ≤ M := by omega
  have hCW : L.CW ≤ 100 * M + 1000 := A5_CW D D p owner σ B
  have hLN : L.N = n + k + 8 := rfl
  have hownb := A5_ownb owner M hkb
  have hPL : L.PL = PLc5 D D p := rfl

  obtain ⟨t0, s0, hrun0, hpc0, hrel0, hw0⟩ := prologue_spec (O := O) (A5_emb_pro D D p)
    (PLc5 D D p) (by rw [← A5_PP_len]; simp [PP5]) (mechInput owner σ B) n k
    (A5_mechInput_len owner σ B) (by simp [mechInput, headerInput])
    (by simp [mechInput, headerInput])
  apply Ev_det hrun0

  obtain ⟨h1, ⟨f1, he1⟩, hctx1, hK1, hB1, hown1, hLD1, h29, h30, hout1, holen1, hw1⟩ :=
    S1_spec L O hk owner σ B s0.work hLN M hnM hCW hBb hkb hσb
  refine Ev_sim L hL he1 (A5_emb_S1 D D p)
    (by rw [hPL]; simp only [PLc5, e7, e6, e5, e4, e3, e2]; omega) hrel0 hpc0 ?_
  intro s1 hrel1 hpc1

  refine coinLoop_ev L hL (A5_emb_coin1 D D p)
    (by rw [A5_coinLoop_len, hPL]; simp only [PLc5, e7, e6, e5, e4, e3]; omega)
    hrel1 (by rw [hpc1]; rfl) 0 n (by simpa using h29) h30 (Nat.zero_le _)
    (by simp [L, layOf]; omega) _ _ ?_
  intro r1 h2 hcp s2 hrel2 hpc2
  obtain ⟨c29, csc, car, cqb, crb, cout, colen, cw⟩ := hcp
  have hctx2 : Ctx L n h2 := ⟨by rw [csc _ (by decide) (by decide) (by decide)]; exact hctx1.hn,
    by rw [csc _ (by decide) (by decide) (by decide)]; exact hctx1.h1,
    by rw [csc _ (by decide) (by decide) (by decide)]; exact hctx1.h0, hctx1.hN⟩
  have hK2 : h2.sc rK = (k : ℚ) := by rw [csc _ (by decide) (by decide) (by decide)]; exact hK1
  have hB2 : h2.sc rB = B := by rw [csc _ (by decide) (by decide) (by decide)]; exact hB1
  have hown2 : OwnArr h2 owner := fun e => by rw [car]; simp [aOWN]; exact hown1 e
  have hLD2 : LeadArr h2 owner := fun e => by rw [car]; simp [aLD]; exact hLD1 e
  have hCN2 : ∀ e : Fin n, h2.ar aCN e = if cast0 r1 e then 1 else 0 := by
    intro e
    rw [car]
    have he : (e : ℕ) < n := e.2
    simp [aCN, bitAt, cast0, he]; rfl
  obtain ⟨h3, ⟨f3, he3⟩, hpost3, hw3⟩ := S2a_spec L O owner h2 hctx2 hK2 hown2 hLD2 (cast0 r1)
    hCN2 (by rw [cout, hout1]) (by rw [colen, holen1]) B hB hB2 D D hD M σ hσM hnM hRM hDM hCW hBb
    hOK hcd hownb
  refine Ev_sim L hL he3 (A5_emb_S2a D D p)
    (by rw [hPL]; simp only [PLc5, e7, e6, e5, e4]; omega) hrel2
    (by rw [hpc2, A5_coinLoop_len]; rfl) ?_
  intro s3 hrel3 hpc3
  obtain ⟨hctx3, hK3, hB3, hown3, hLD3, hX13, hPA3, h293, h303, hout3, holen3⟩ := hpost3

  refine coinLoop_ev L hL (A5_emb_coin2 D D p)
    (by rw [A5_coinLoop_len, hPL]; simp only [PLc5, e7, e6, e5]; omega)
    hrel3 (by rw [hpc3]; rfl) 0 (n + 1) (by simpa using h293) h303 (Nat.zero_le _)
    (by simp [L, layOf]; omega) _ _ ?_
  intro r2 h4 hcp4 s4 hrel4 hpc4
  obtain ⟨d29, dsc, dar, dqb, drb, dout, dolen, dw⟩ := hcp4
  have hctx4 : Ctx L n h4 := ⟨by rw [dsc _ (by decide) (by decide) (by decide)]; exact hctx3.hn,
    by rw [dsc _ (by decide) (by decide) (by decide)]; exact hctx3.h1,
    by rw [dsc _ (by decide) (by decide) (by decide)]; exact hctx3.h0, hctx3.hN⟩
  have hK4 : h4.sc rK = (k : ℚ) := by rw [dsc _ (by decide) (by decide) (by decide)]; exact hK3
  have hB4 : h4.sc rB = B := by rw [dsc _ (by decide) (by decide) (by decide)]; exact hB3
  have hown4 : OwnArr h4 owner := fun e => by rw [dar]; simp [aOWN]; exact hown3 e
  have hLD4 : LeadArr h4 owner := fun e => by rw [dar]; simp [aLD]; exact hLD3 e
  have hX14 : SetArr h4 bX1 (allocA O owner B D D (splitOf owner (cast0 r1))) :=
    fun e => by rw [dar]; simp [bX1]; exact hX13 e
  have hPA4 : ∀ e : Fin n, leader owner e = e →
      h4.ar bPA e = paysA O owner B D D (splitOf owner (cast0 r1)) (owner e) :=
    fun e he => by rw [dar]; simp [bPA]; exact hPA3 e he
  have hCN4 : ∀ j : Fin (n + 1), h4.ar aCN j = if cast0 r2 j then 1 else 0 := by
    intro j
    rw [dar]
    have hj : (j : ℕ) < n + 1 := j.2
    simp [aCN, bitAt, cast0, hj]; rfl
  obtain ⟨h5, ⟨f5, he5⟩, hpost5, hw5⟩ := S2b_spec L O owner h4 hctx4 hK4 hown4 hLD4 B D D
    (cast0 r1) (cast0 r2) hX14 hPA4 hCN4 (by rw [dout, hout3]) (by rw [dolen, holen3])
    (by simp [L, layOf]; omega) hB hB4 hD p M σ hσM hnM hRM hDM hCW hBb hOK hcd hownb hpM
  refine Ev_sim L hL he5 (A5_emb_S2b D D p)
    (by rw [hPL]; simp only [PLc5, e7, e6]; omega) hrel4
    (by rw [hpc4, A5_coinLoop_len]; rfl) ?_
  intro s5 hrel5 hpc5

  have hm5 := hrel5.2.2
  have hmem33 : s5.mem 33 = (L.QB : ℚ) := hm5.2.2.1
  have hmem27 : s5.mem 27 = (2 : ℚ) := by
    rw [show (27 : ℤ) = ((27 : ℕ) : ℤ) by rfl, hm5.1 27 (by norm_num)]
    exact hpost5.2.2.2.2.2.2.2.2.2.2.1
  have key : readList s5.mem ⌊s5.mem 33⌋ (⌊s5.mem 27⌋).toNat = [p, 1 - p] := by
    rw [hmem33, hmem27]
    simp only [Int.floor_natCast]
    rw [show (⌊(2 : ℚ)⌋).toNat = 2 by rfl]
    rw [A5_readList_qb hm5 (by simp [L, layOf])]
    simp [qList, List.range_succ, hpost5.2.2.2.2.2.2.2.2.2.2.2.1,
      hpost5.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hpcS : (PP5 D D p).getD s5.pc Instr.halt = Instr.sample 31 33 27 := by
    rw [hpc5]; exact A5_get_sample D D p
  have hpv := A5_pvalid hp0 hp1
  set ω1 := splitOf owner (cast0 r1) with hω1
  set ω2 := splitOf owner (coinB (cast0 r2)) with hω2
  set jj := coinJ (cast0 r2) with hjj
  suffices hcont : ∀ t ∈ (sampleLaw (readList s5.mem ⌊s5.mem 33⌋ (⌊s5.mem 27⌋).toNat)).support,
      Ev (PP5 D D p) O (sampleNext s5 31 33 27 t) (PMF.pure (outR O owner B D D ω1 ω2 jj t))
        ((M + 1000) ^ (D + 18)) by
    have hEv := Ev_sample (bd := (M + 1000) ^ (D + 18)) hpcS hrel5.1
      (fun t => PMF.pure (outR O owner B D D ω1 ω2 jj t)) hcont
    rw [key] at hEv; exact hEv
  intro t ht
  rw [key] at ht
  obtain ⟨ht0, ht1⟩ := A5_sampleLaw_mem hpv ht
  have ht01 : t = 0 ∨ t = 1 := by simp at ht1; omega
  set s6 := sampleNext s5 31 33 27 t with hs6
  set h6 : HS := { h5 with sc := Function.update h5.sc 31 (t : ℚ), w := s6.work } with hh6
  have hrel6 : RelS L h6 s6 := ⟨hrel5.1, le_refl _, A5_MemRel_set31 hL hm5 _ _⟩
  have hbits : ∀ j : ℕ, bitSizeQ ((outR O owner B D D ω1 ω2 jj t).getD j 0) ≤ (M + 1000) ^ 4 :=
    fun j => bits511 owner v hv c hc O hO σ hrat B hB D M hσM hBb hnM ω1 ω2 jj t j
  obtain ⟨h7, ⟨f7, he7⟩, hout7, holen7, hw7⟩ := S3_spec L O owner B D D p (cast0 r1) (cast0 r2)
    h6 (A5_S2Post_upd hpost5 _ _) t (by simp [h6]) ht01 (by simp [L, layOf]) M hnM hCW hkb hbits
  refine Ev_sim L hL he7 (A5_emb_S3 D D p) (by rw [hPL]; exact le_refl _) hrel6
    (by show s5.pc + 1 = e7 D D p; rw [hpc5]; rfl) ?_
  intro s7 hrel7 hpc7

  have hout : outList s7.mem = outR O owner B D D ω1 ω2 jj t := by
    have hm7 := hrel7.2.2
    conv_rhs => rw [← A5_range_getD (outR O owner B D D ω1 ω2 jj t), A5_outR_len]
    refine A5_outList _ _ _ (by rw [hm7.2.2.2.2.2.2.2.1, holen7]) (fun j hj => ?_)
    rw [hm7.2.2.2.2.2.2.2.2 j (by simp [L, layOf]; omega)]
    exact hout7 j hj
  rw [← hout]
  apply Ev_halt (by rw [hpc7]; exact A5_get_halt D D p) hrel7.1

  have hw6 : s6.work ≤ s5.work + M + 1 + 200 + (M + 1000) ^ 6 := by
    simp only [s6, sampleNext]
    rw [key, hmem33, hmem27]
    have e1 := A5_bZ_le 31; have e2 := A5_bZ_le 33; have e3 := A5_bZ_le 27
    have e4 := A5_bZ_le t
    have e5 : bitSizeQ (L.QB : ℚ) ≤ M + 10 := by
      rw [A5_bQ_nat]; have := A5_QB D D p owner σ B; rw [← hLdef] at this; omega
    have e6 : bitSizeQ (2 : ℚ) ≤ 3 := by
      have := A5_bQ_nat 2; push_cast at this; rw [this]
      have : Nat.size 2 ≤ 2 := Nat.size_le.2 (by norm_num)
      omega
    have : t.natAbs ≤ 1 := by omega
    have hM6 : M ≤ (M + 1000) ^ 6 := by
      calc M ≤ M + 1000 := by omega
        _ = (M + 1000) ^ 1 := (pow_one _).symm
        _ ≤ (M + 1000) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    norm_num at e1 e2 e3
    omega
  have hs5w := hrel5.2.1
  have hs7w := hrel7.2.1
  have hX : 1000 ≤ M + 1000 := by omega
  have hW0 : s0.work ≤ (M + 1000) ^ 3 := by
    refine le_trans hw0 ?_
    have hsz : Nat.size (PLc5 D D p) ≤ M := le_trans (Nat.size_le.2 Nat.lt_two_pow_self) hPLM
    have hAW := A5_AW D D p owner σ B
    have : 1000 * (n + 5) * ((layOf n k (PLc5 D D p)).AW + listBits (mechInput owner σ B) +
        Nat.size (PLc5 D D p) + 10) ≤ 1000 * (M + 5) * (4 * M + 19) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    exact le_trans this (A5_poly_a M)
  have hbn : ∀ x : ℕ, x ≤ M + 1 → bitSizeQ (x : ℚ) ≤ M + 2 := by
    intro x hx
    rw [A5_bQ_nat]; have := Nat.size_le.2 (Nat.lt_two_pow_self (n := x))
    have : x < 2 ^ (M + 1) := lt_of_le_of_lt hx (by
      have := Nat.lt_two_pow_self (n := M + 1); omega)
    have := Nat.size_le.2 this
    omega
  have hcoin1 : (n - 0 + 1) * (4 * L.CW + 200 + 2 * bitSizeQ (n : ℚ)) ≤ (M + 1000) ^ 3 := by
    have := hbn n (by omega)
    have : (n - 0 + 1) * (4 * L.CW + 200 + 2 * bitSizeQ (n : ℚ)) ≤
        (M + 2) * (4 * (100 * M + 1000) + 200 + 2 * (M + 2)) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact le_trans this (A5_poly_b M)
  have hcoin2 : (n + 1 - 0 + 1) * (4 * L.CW + 200 + 2 * bitSizeQ ((n + 1 : ℕ) : ℚ)) ≤
      (M + 1000) ^ 3 := by
    have := hbn (n + 1) (by omega)
    have : (n + 1 - 0 + 1) * (4 * L.CW + 200 + 2 * bitSizeQ ((n + 1 : ℕ) : ℚ)) ≤
        (M + 2) * (4 * (100 * M + 1000) + 200 + 2 * (M + 2)) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact le_trans this (A5_poly_b M)
  have htot := A5_total (M + 1000) hX (D + 17) (by omega) (s0.work) ((M + 1000) ^ 5)
    ((n - 0 + 1) * (4 * L.CW + 200 + 2 * bitSizeQ (n : ℚ))) ((M + 1000) ^ (D + 16))
    ((n + 1 - 0 + 1) * (4 * L.CW + 200 + 2 * bitSizeQ ((n + 1 : ℕ) : ℚ)))
    ((M + 1000) ^ (D + 17)) (M + 201 + (M + 1000) ^ 6) ((M + 1000) ^ 10) hW0 le_rfl hcoin1
    (by simp) hcoin2 le_rfl (by omega) le_rfl
  have hw6' : h6.w = s6.work := rfl
  have hh1 : h1.w ≤ s0.work + (M + 1000) ^ 5 := by simpa [initHS] using hw1
  rw [show D + 17 + 1 = D + 18 by ring] at htot
  omega

theorem A5_sample_bind {l : List ℚ} (hv : (∀ q ∈ l, 0 ≤ q) ∧ l.sum = 1) (g : ℤ → List ℚ)
    (x : List ℚ) :
    ((sampleLaw l).bind (fun t => PMF.pure (g t))) x =
      ∑ t : Fin l.length, ENNReal.ofReal ((l.get t : ℚ) : ℝ) * (if x = g t then 1 else 0) := by
  have hs : (∑ t : Fin l.length, ENNReal.ofReal ((l.get t : ℚ) : ℝ)) = 1 ∧ ∀ q ∈ l, 0 ≤ q := by
    refine ⟨?_, hv.1⟩
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      have := hv.1 _ (List.get_mem l i); exact_mod_cast this)]
    have : (∑ i : Fin l.length, ((l.get i : ℚ) : ℝ)) = 1 := by
      have h1 : (∑ i : Fin l.length, l.get i) = l.sum := by
        rw [← List.sum_ofFn, List.ofFn_get]
      have : ((∑ i : Fin l.length, l.get i : ℚ) : ℝ) = 1 := by rw [h1, hv.2]; simp
      push_cast at this; exact this
    rw [this, ENNReal.ofReal_one]
  rw [sampleLaw, dif_pos hs]
  change ((PMF.map (fun t : ℤ => t) ((PMF.ofFintype _ hs.1).bind
    (fun a => PMF.pure ((a : ℕ) : ℤ)))).bind _) x = _
  have hid : PMF.map (fun t : ℤ => t) ((PMF.ofFintype _ hs.1).bind
      (fun a => PMF.pure ((a : ℕ) : ℤ))) = (PMF.ofFintype _ hs.1).bind
      (fun a => PMF.pure ((a : ℕ) : ℤ)) := PMF.map_id _
  rw [hid, PMF.bind_bind]
  simp only [PMF.pure_bind]
  rw [PMF.bind_apply, tsum_fintype]
  simp [PMF.pure_apply]

theorem A5_two {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : ℤ → List ℚ) (x : List ℚ) :
    (((sampleLaw [p, 1 - p]).bind (fun t => PMF.pure (g t))) x) =
      ENNReal.ofReal ((p : ℝ) * (if g 0 = x then 1 else 0) +
        (1 - (p : ℝ)) * (if g 1 = x then 1 else 0)) := by
  rw [A5_sample_bind (A5_pvalid hp0 hp1)]
  have hp' : (0 : ℝ) ≤ p := by exact_mod_cast hp0
  have hp1' : (0 : ℝ) ≤ 1 - p := by
    have : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
    linarith
  change (∑ t : Fin 2, ENNReal.ofReal (([p, 1 - p].get t : ℚ) : ℝ) *
    (if x = g ((t : ℕ) : ℤ) then 1 else 0)) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rw [ENNReal.ofReal_add (by split_ifs <;> simp [hp']) (by split_ifs <;> simp [hp1'])]
  have h0 : ([p, 1 - p].get (0 : Fin 2) : ℚ) = p := rfl
  have h1 : ([p, 1 - p].get ((0 : Fin 1).succ) : ℚ) = 1 - p := rfl
  have c0 : (((0 : Fin 2) : ℕ) : ℤ) = 0 := rfl
  have c1 : ((((0 : Fin 1).succ : Fin 2) : ℕ) : ℤ) = 1 := rfl
  erw [h0, h1, c0, c1]
  congr 1
  · by_cases h : g 0 = x
    · rw [if_pos h.symm, if_pos h]; simp
    · rw [if_neg (Ne.symm h), if_neg h]; simp
  · by_cases h : g 1 = x
    · rw [if_pos h.symm, if_pos h]; push_cast; simp
    · rw [if_neg (Ne.symm h), if_neg h]; simp

theorem A5_law {n k : ℕ} (O : Oracle) (owner : Fin n → Fin k) (B : ℚ) (D : ℕ) (p : ℚ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : List ℚ) :
    (muP5 O owner B D D p l).toReal = lawL O owner B D p l := by
  have hp' : (0 : ℝ) ≤ p := by exact_mod_cast hp0
  have hp1' : (0 : ℝ) ≤ 1 - p := by
    have : (p : ℝ) ≤ 1 := by exact_mod_cast hp1
    linarith
  have hin : ∀ r1 : Fin (n - 0) → Bool, ∀ r2 : Fin (n + 1 - 0) → Bool,
      0 ≤ (p : ℝ) * (if outR O owner B D D (splitOf owner (cast0 r1))
          (splitOf owner (coinB (cast0 r2))) (coinJ (cast0 r2)) 0 = l then 1 else 0) +
        (1 - (p : ℝ)) * (if outR O owner B D D (splitOf owner (cast0 r1))
          (splitOf owner (coinB (cast0 r2))) (coinJ (cast0 r2)) 1 = l then 1 else 0) := by
    intro r1 r2
    have a : (0 : ℝ) ≤ (p : ℝ) * (if outR O owner B D D (splitOf owner (cast0 r1))
          (splitOf owner (coinB (cast0 r2))) (coinJ (cast0 r2)) 0 = l then 1 else 0) := by
      split_ifs <;> simp [hp']
    have b : (0 : ℝ) ≤ (1 - (p : ℝ)) * (if outR O owner B D D (splitOf owner (cast0 r1))
          (splitOf owner (coinB (cast0 r2))) (coinJ (cast0 r2)) 1 = l then 1 else 0) := by
      split_ifs <;> simp [hp1']
    linarith
  unfold muP5
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply,
    A5_two hp0 hp1 (fun t => outR O owner B D D _ _ _ t) l]
  rw [ENNReal.toReal_sum (fun r _ => ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2
    (fun t _ => ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)))]
  let e1 : (Fin (n - 0) → Bool) ≃ (Fin n → Bool) :=
    Equiv.arrowCongr (finCongr (Nat.sub_zero n)) (Equiv.refl Bool)
  let e2 : (Fin (n + 1 - 0) → Bool) ≃ (Fin (n + 1) → Bool) :=
    Equiv.arrowCongr (finCongr (Nat.sub_zero (n + 1))) (Equiv.refl Bool)
  have hc1 : ∀ r, cast0 r = e1 r := by
    intro r; funext x; simp [cast0, e1, Equiv.arrowCongr, finCongr]
  have hc2 : ∀ r, cast0 r = e2 r := by
    intro r; funext x; simp [cast0, e2, Equiv.arrowCongr, finCongr]
  unfold lawL
  refine Fintype.sum_equiv e1 _ _ (fun r1 => ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun t _ =>
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
  congr 1
  · simp [Fintype.card_bool]
  · refine Fintype.sum_equiv e2 _ _ (fun r2 => ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hin r1 r2), hc1 r1, hc2 r2]
    congr 1
    simp [Fintype.card_bool]

end P511


set_option autoImplicit false

namespace P511
open SantaClausNSW.MaxMin MultidimBFM Finset P47 T511Aux

theorem F5_weaken {x y γ0 γ : ℝ} (h1 : 1 < γ0) (hγ : γ0 ≤ γ) (ha : x / γ0 ≤ y) (hb : y ≤ x) :
    x / γ ≤ y ∧ y ≤ x := by
  refine ⟨?_, hb⟩
  have hγ0 : 0 < γ0 := by linarith
  have hx : 0 ≤ x := by
    by_contra hneg
    push Not at hneg
    have : x / γ0 > x := by
      rw [gt_iff_lt, lt_div_iff₀ hγ0]; nlinarith
    linarith
  calc x / γ ≤ x / γ0 := div_le_div_of_nonneg_left hx hγ0 hγ
    _ ≤ y := ha

theorem final511 :
    ∀ γ : ℝ, 2 < γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∃ P : Program, ∃ p' : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < n → 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v → IsMonotone v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsCDemandOracleFamily owner C v orc →
      ∃ knap : Split k → Profile n k → ℝ, IsKnapApprox owner C v (B : ℝ) γ knap ∧
      ∃ sel : Split k → Profile n k → Finset (Fin n),
        IsXOSGenApxSel owner C v (B : ℝ) (1 / 2) knap sel ∧
      ∃ apx : Fin k → CostFn n → ℝ, IsOptApprox owner C v (B : ℝ) γ apx ∧
      ∃ m1sel : Fin k → ℝ → CostFn n → Finset (Fin n), IsM1Sel owner C v (B : ℝ) m1sel ∧
      ∃ m2sel : Fin k → ℝ → CostFn n → Fin n, IsM2Sel owner C v m2sel ∧
      ∃ pay : Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (xosGenCDemdProb p)
            (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay).IsUniversallyBF
            owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          α * optBench owner v (B : ℝ) c ≤
            (FinMixMech.ofRules (xosGenCDemdProb p)
              (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesMix P (orc c) (mechInput owner σ B) (p'.eval (instSize σ (mechInput owner σ B)))
            (FinMixMech.ofRules (xosGenCDemdProb p)
              (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay) c := by
  intro γ hγ
  obtain ⟨γ0, h2γ0, hγ0γ⟩ := exists_rat_btwn hγ
  have h2q : (2 : ℚ) < γ0 := by exact_mod_cast h2γ0
  set D : ℕ := ⌈(4 * γ0 / (γ0 - 2) : ℚ)⌉₊ + 6 with hDdef
  have hD6 : 6 ≤ D := by omega
  have hDγ : 2 * (D : ℝ) ≤ ((D : ℝ) - 4) * (γ0 : ℝ) := by
    have hc : (4 * γ0 / (γ0 - 2) : ℚ) ≤ (D : ℚ) := by
      have := Nat.le_ceil (4 * γ0 / (γ0 - 2) : ℚ)
      have h6 : ((⌈(4 * γ0 / (γ0 - 2) : ℚ)⌉₊ : ℕ) : ℚ) ≤ (D : ℚ) := by
        rw [hDdef]; push_cast; linarith
      linarith
    have hpos : (0 : ℚ) < γ0 - 2 := by linarith
    have hq : 4 * γ0 ≤ (D : ℚ) * (γ0 - 2) := by
      rw [div_le_iff₀ hpos] at hc; linarith
    have hr : (4 * γ0 : ℝ) ≤ (D : ℝ) * ((γ0 : ℝ) - 2) := by exact_mod_cast hq
    nlinarith
  clear_value D
  set pq : ℚ := 2 / (3 + 16 * γ0) with hpq
  have hpq0 : 0 ≤ pq := by rw [hpq]; apply div_nonneg <;> linarith
  have hpq1 : pq ≤ 1 := by rw [hpq, div_le_one (by linarith)]; linarith
  have hpqR : ((pq : ℚ) : ℝ) = 2 / (3 + 16 * (γ0 : ℝ)) := by rw [hpq]; push_cast; ring
  clear_value pq
  refine ⟨(pq : ℝ), by exact_mod_cast hpq0, by exact_mod_cast hpq1,
    1 / (64 * (γ0 : ℝ) * (3 + 16 * (γ0 : ℝ))), by
      have : (0 : ℝ) < γ0 := by linarith
      positivity,
    PP5 D D pq,
    (Polynomial.X + Polynomial.C (PLc5 D D pq + D + D + listBits [pq, 1 - pq] + 1000)) ^ (D + 18),
    ?_⟩
  intro n k hn hk owner C hC hsupC v hv hxos hmono B hB orc horc
  have h1γ0 : (1 : ℝ) < γ0 := by linarith
  obtain ⟨hK, hS, hA, hM1, hM2⟩ := mech511_props hn owner C hC hsupC v hv hxos hmono B hB orc horc
    (γ0 : ℝ) h2γ0 D hD6 hDγ
  have hK' : IsKnapApprox owner C v (B : ℝ) γ (knapF owner C v B D orc) :=
    ⟨fun ω c hc => F5_weaken h1γ0 hγ0γ.le (hK.1 ω c hc).1 (hK.1 ω c hc).2, hK.2⟩
  have hA' : IsOptApprox owner C v (B : ℝ) γ (apxF owner C v B D orc) :=
    fun i ci hci => F5_weaken h1γ0 hγ0γ.le (hA i ci hci).1 (hA i ci hci).2
  have hconj := conjK (γ0 : ℝ) h1γ0.le hk owner C hC hsupC v hv hxos hmono (B : ℝ)
    (by exact_mod_cast hB) (knapF owner C v B D orc) hK (selF owner C v B D orc) hS
    (apxF owner C v B D orc) hA (m1F owner C v B orc) hM1 (m2F hn owner v) hM2
  rw [← hpqR] at hconj
  refine ⟨knapF owner C v B D orc, hK', selF owner C v B D orc, hS, apxF owner C v B D orc, hA',
    m1F owner C v B orc, hM1, m2F hn owner v, hM2,
    payK owner v (B : ℝ) (knapF owner C v B D orc) (selF owner C v B D orc)
      (apxF owner C v B D orc) (m1F owner C v B orc) (m2F hn owner v), hconj.1, hconj.2, ?_⟩
  intro c hcC σ hrat
  have hO : IsCDemandOracle owner v c (orc c) := horc.2 c hcC ⟨σ, hrat⟩
  have hc : ∀ i, IsCostFn owner i (c i) := fun i => hC i (c i) (hcC i)
  have hev := A5_chain hk owner v hv c hc (orc c) hO σ hrat B hB D (by omega) pq hpq0 hpq1
  have heval : ((Polynomial.X + Polynomial.C (PLc5 D D pq + D + D + listBits [pq, 1 - pq] + 1000)) ^
      (D + 18) : Polynomial ℕ).eval (instSize σ (mechInput owner σ B)) =
      (Mof5 D D pq owner σ B + 1000) ^ (D + 18) := by
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    unfold instSize Mof5
    generalize PLc5 D D pq = a
    generalize listBits [pq, 1 - pq] = b
    generalize listBits (mechInput owner σ B) = d
    rw [show σ + d + (a + D + D + b + 1000) = σ + d + (a + D + D + b) + 1000 by omega]
  rw [← heval] at hev
  obtain ⟨hh, hl⟩ := Ev_final hev
  refine ⟨hh, fun l => ?_⟩
  rw [hl l, A5_law _ _ _ _ _ hpq0 hpq1]
  exact law511 hn hk owner C hC hsupC v hv hxos hmono B hB orc horc D hD6 c hcC σ hrat pq hpq0
    hpq1 l

end P511

open MultidimBFM SantaClausNSW.MaxMin

theorem solution :
    ∀ γ : ℝ, 2 < γ → ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ ∃ α : ℝ, 0 < α ∧
      ∃ P : Program, ∃ p' : Polynomial ℕ,
      ∀ {n k : ℕ}, 0 < n → 0 < k → ∀ (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n)),
      IsCostClass owner C → (∀ i, ∀ ci ∈ C i, IsSuperadditive ci) →
      ∀ (v : Finset (Fin n) → ℝ), IsValuation v → CompDesignBFM.IsXOS v → IsMonotone v →
      ∀ (B : ℚ), 0 < B →
      ∀ (orc : Profile n k → Oracle), IsCDemandOracleFamily owner C v orc →
      ∃ knap : Split k → Profile n k → ℝ, IsKnapApprox owner C v (B : ℝ) γ knap ∧
      ∃ sel : Split k → Profile n k → Finset (Fin n),
        IsXOSGenApxSel owner C v (B : ℝ) (1 / 2) knap sel ∧
      ∃ apx : Fin k → CostFn n → ℝ, IsOptApprox owner C v (B : ℝ) γ apx ∧
      ∃ m1sel : Fin k → ℝ → CostFn n → Finset (Fin n), IsM1Sel owner C v (B : ℝ) m1sel ∧
      ∃ m2sel : Fin k → ℝ → CostFn n → Fin n, IsM2Sel owner C v m2sel ∧
      ∃ pay : Split k × Bool × (Split k × Bool) → Profile n k → Fin k → ℝ,
        (FinMixMech.ofRules (xosGenCDemdProb p)
            (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay).IsUniversallyBF
            owner C (B : ℝ) ∧
        (∀ c, InClass C c →
          α * optBench owner v (B : ℝ) c ≤
            (FinMixMech.ofRules (xosGenCDemdProb p)
              (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay).expValue v c) ∧
        ∀ c, InClass C c → ∀ σ : ℕ, IsRatInstance σ v c →
          RealizesMix P (orc c) (mechInput owner σ B) (p'.eval (instSize σ (mechInput owner σ B)))
            (FinMixMech.ofRules (xosGenCDemdProb p)
              (xosGenApxAlloc owner v (B : ℝ) knap sel apx m1sel m2sel) pay) c :=
  P511.final511
