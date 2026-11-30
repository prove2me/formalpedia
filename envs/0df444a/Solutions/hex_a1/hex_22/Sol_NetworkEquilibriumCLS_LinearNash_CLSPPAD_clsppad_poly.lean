-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.CLSPPAD.clsppad_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:51:02.733276+00:00
-- url     : https://prove2.me/submissions/9a5c3443-3b96-49d9-847b-8c2ae1cc713e

import Definitions.hex_a7.hex_d5.Def_NetworkEquilibriumCLS_LinearNash_CLSPPAD
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists

set_option autoImplicit false
open Turing.MultiTapeTM

namespace CLSPPADPoly
open NetworkEquilibriumCLS.LinearNash.CLSPPAD



theorem rNat_poly : ComputableInPolyTime rNat encBits (encPair encNat encBits) := by
  unfold rNat
  fun_prop

@[fun_prop] theorem rNat_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => rNat (f a)) input (encPair encNat encBits) := rNat_poly.comp hf


theorem rInt_poly : ComputableInPolyTime rInt encBits (encPair encIntBin encBits) := by
  unfold rInt
  fun_prop

@[fun_prop] theorem rInt_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => rInt (f a)) input (encPair encIntBin encBits) := rInt_poly.comp hf


theorem rRat_poly : ComputableInPolyTime rRat encBits (encPair Encoding.encRat encBits) := by
  unfold rRat
  fun_prop



@[fun_prop] theorem getD_bin {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l : γ → List α} {i : γ → ℕ} (d : α)
    (hl : ComputableInPolyTime l encIn (encList encA)) (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => (l x).getD (i x) d) encIn encA :=
  ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.listGetD_binary (encA := encA) d hl.tidy hi.tidy)

abbrev encG : Gt ↪ List Bool := encPair encNat (encPair encNat (encPair encNat Encoding.encRat))




theorem capv_poly : ComputableInPolyTime (fun p : ℕ × ℚ => capv p.1 p.2)
    (encPair encUnary Encoding.encRat) Encoding.encRat := by
  unfold capv
  fun_prop

theorem raw_poly : ComputableInPolyTime (fun p : (List ℚ × List ℚ) × Gt => raw p.1.1 p.1.2 p.2)
    (encPair (encPair (encList Encoding.encRat) (encList Encoding.encRat)) encG) Encoding.encRat := by
  unfold raw
  fun_prop




theorem poly_aux (c d m L : ℕ) (hL : L ≤ m) :
    2 * (L * (2 * (c * (m + 1) ^ d) + 1)) + 1 + m ≤ (4 * c + 4) * (m + 1) ^ (d + 1) := by
  have h1 : 1 ≤ (m + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : L * (2 * (c * (m + 1) ^ d) + 1) ≤ (m + 1) * (2 * (c * (m + 1) ^ d) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : (m + 1) * (2 * (c * (m + 1) ^ d) + 1) = 2 * (c * (m + 1) ^ (d + 1)) + (m + 1) := by
    rw [pow_succ]; ring
  have h4 : m + 1 ≤ (m + 1) ^ (d + 1) := by
    calc m + 1 = (m + 1) * 1 := by ring
      _ ≤ (m + 1) * (m + 1) ^ d := Nat.mul_le_mul_left _ h1
      _ = (m + 1) ^ (d + 1) := by rw [pow_succ]; ring
  have h5 : (4 * c + 4) * (m + 1) ^ (d + 1) = 4 * (c * (m + 1) ^ (d + 1)) + 4 * (m + 1) ^ (d + 1) := by
    ring
  omega

theorem rItems_poly {α : Type} {encA : α ↪ List Bool} (rd : List Bool → α × List Bool)
    (hrd : ComputableInPolyTime rd encBits (encPair encA encBits))
    (hsuf : ∀ w, (rd w).2.length ≤ w.length) :
    ComputableInPolyTime (fun p : ℕ × List Bool => rItems rd p.1 p.2)
      (encPair encNat encBits) (encPair (encList encA) encBits) := by
  obtain ⟨c, d, hcd⟩ := hrd.polyBounded_length.exists_le
  have hlist : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take (min p.2.length p.1))
      (encPair encNat encBits) encBits := by
    have hm : ComputableInPolyTime (fun p : ℕ × List Bool => min p.2.length p.1)
        (encPair encNat encBits) encUnary :=
      ComputableInPolyTime.binary_min_unary' (by fun_prop) (by fun_prop)
    exact ComputableInPolyTime.of_tidy
      (ComputableTidilyInPolyTime.bitsTakeWithInput (by fun_prop : ComputableInPolyTime
        (fun p : ℕ × List Bool => p.2) (encPair encNat encBits) encBits).tidy hm.tidy)
  have hstep : ComputableInPolyTime
      (fun p : (List α × List Bool) × Bool => (p.1.1 ++ [(rd p.1.2).1], (rd p.1.2).2))
      (encPair (encPair (encList encA) encBits) encBool) (encPair (encList encA) encBits) := by
    have h1 : ComputableInPolyTime (fun p : (List α × List Bool) × Bool => rd p.1.2)
        (encPair (encPair (encList encA) encBits) encBool) (encPair encA encBits) :=
      hrd.comp (by fun_prop)
    fun_prop
  have := (ComputableTidilyInPolyTime.foldl_spec (encA := encBool) (encL := encBits)
    (encB := encPair (encList encA) encBits)
    (list := fun p : ℕ × List Bool => p.2.take (min p.2.length p.1))
    (init := fun p : ℕ × List Bool => (([] : List α), p.2))
    (step := fun st (_ : Bool) => (st.1 ++ [(rd st.2).1], (rd st.2).2))
    hlist.tidy (by fun_prop : ComputableInPolyTime (fun p : ℕ × List Bool => (([] : List α), p.2))
      (encPair encNat encBits) (encPair (encList encA) encBits)).tidy hstep.tidy
    (fun x consumed st => st.2.length ≤ x.2.length ∧
      (encList encA st.1).length ≤ consumed.length * (2 * (c * (x.2.length + 1) ^ d) + 1))
    (by intro x; simp)
    ?_ (size := fun x => (4 * c + 4) * ((encPair encNat encBits x).length + 1) ^ (d + 1))
    (PolyBounded.of_forall_le (4 * c + 4) (d + 1) (fun _ => le_rfl)) ?_).1
  · exact ComputableInPolyTime.of_tidy this
  · intro x consumed st v _ ⟨h1, h2⟩
    refine ⟨(hsuf _).trans h1, ?_⟩
    have hb := hcd st.2
    have hle : (encA (rd st.2).1).length ≤ (encPair encA encBits (rd st.2)).length :=
      length_le_encPair_left _ _ _
    have hmono : c * (st.2.length + 1) ^ d ≤ c * (x.2.length + 1) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    simp only [encBits_apply] at hb
    simp only [length_encList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_append, List.length_cons, List.length_nil] at h2 ⊢
    nlinarith
  · intro x consumed st hpre ⟨h1, h2⟩
    have hc : consumed.length ≤ x.2.length := by
      have := hpre.length_le
      simp only [List.length_take] at this
      omega
    have hx : x.2.length ≤ (encPair encNat encBits x).length := by
      simp
    rw [length_encPair]
    simp only [encBits_apply]
    have := poly_aux c d (encPair encNat encBits x).length consumed.length (hc.trans hx)
    have hm : 2 * (consumed.length * (2 * (c * (x.2.length + 1) ^ d) + 1)) ≤
        2 * (consumed.length * (2 * (c * ((encPair encNat encBits x).length + 1) ^ d) + 1)) := by
      gcongr
    omega


/-! ### Gate reader -/


theorem rRat_poly' : ComputableInPolyTime rRat encBits (encPair Encoding.encRat encBits) := rRat_poly

@[fun_prop] theorem rRat_poly'' {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => rRat (f a)) input (encPair Encoding.encRat encBits) :=
  rRat_poly.comp hf

theorem rGate_poly : ComputableInPolyTime rGate encBits (encPair encG encBits) := by
  unfold rGate
  fun_prop

theorem rNat_suf (w : List Bool) : (rNat w).2.length ≤ w.length := by
  simp [rNat]

theorem rInt_suf (w : List Bool) : (rInt w).2.length ≤ w.length := by
  have := rNat_suf w.tail
  simp only [rInt, List.length_tail] at this ⊢
  omega

theorem rRat_suf (w : List Bool) : (rRat w).2.length ≤ w.length :=
  (rNat_suf _).trans (rInt_suf w)

theorem rGate_suf (w : List Bool) : (rGate w).2.length ≤ w.length := by
  unfold rGate
  have h1 := rNat_suf w
  have h2 := rNat_suf (rNat w).2
  have h3 := rNat_suf (rNat (rNat w).2).2
  have h4 := rRat_suf (rNat w).2
  dsimp only
  split_ifs <;> simp only <;> omega


theorem rList_poly {α : Type} {encA : α ↪ List Bool} (rd : List Bool → α × List Bool)
    (hrd : ComputableInPolyTime rd encBits (encPair encA encBits))
    (hsuf : ∀ w, (rd w).2.length ≤ w.length) :
    ComputableInPolyTime (rList rd) encBits (encPair (encList encA) encBits) :=
  (rItems_poly rd hrd hsuf).comp rNat_poly


theorem size_le_of_le (n K : ℕ) (h : n ≤ 2 ^ K) : n.size ≤ K + 1 := by
  rw [Nat.size_le]
  calc n ≤ 2 ^ K := h
    _ < 2 ^ (K + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem encRat_len (q : ℚ) :
    (Encoding.encRat q).length = 2 * (q.num.natAbs.size + 1) + 1 + q.den.size := by
  have h1 : ∀ n : ℕ, (Encoding.encNat n).length = n.size := fun n => Nat.size_eq_bits_len n
  have h2 : ∀ z : ℤ, (Encoding.encInt z).length = z.natAbs.size + 1 := fun z => by
    show (decide (z < 0) :: Encoding.encNat z.natAbs).length = _
    simp [h1]
  simp [Encoding.encRat, Encoding.encPair, Encoding.frame, h1, h2]
  ring

theorem capv_len (K : ℕ) (v : ℚ) : (Encoding.encRat (capv K v)).length ≤ 5 * K + 6 := by
  unfold capv
  split_ifs with h
  · rw [encRat_len]
    obtain ⟨h1, h2⟩ := h
    have hd : v.den ≤ 2 ^ K := by exact_mod_cast h2
    have hn : (v.num.natAbs : ℚ) ≤ 2 ^ K * 2 ^ K := by
      have e : (v.num.natAbs : ℚ) = |v| * v.den := by
        rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul]
        simp
      rw [e]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hn' : v.num.natAbs ≤ 2 ^ (K + K) := by
      rw [pow_add]; exact_mod_cast hn
    have := size_le_of_le _ _ hn'
    have := size_le_of_le _ _ hd
    omega
  · rw [encRat_len]
    simp

@[fun_prop] theorem capv_poly' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input Encoding.encRat) :
    ComputableInPolyTime (fun a => capv (f a) (g a)) input Encoding.encRat := by
  have := capv_poly.comp (hf.prod hg)
  exact this

@[fun_prop] theorem raw_poly' {α : Type} {input : α ↪ List Bool} {f g : α → List ℚ} {h : α → Gt}
    (hf : ComputableInPolyTime f input (encList Encoding.encRat))
    (hg : ComputableInPolyTime g input (encList Encoding.encRat))
    (hh : ComputableInPolyTime h input encG) :
    ComputableInPolyTime (fun a => raw (f a) (g a) (h a)) input Encoding.encRat := by
  have := raw_poly.comp ((hf.prod hg).prod hh)
  exact this

theorem evalAll_poly : ComputableInPolyTime (fun p : (ℕ × List ℚ) × List Gt => evalAll p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary (encList Encoding.encRat)) (encList encG))
    (encList Encoding.encRat) := by
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List ℚ) × List ℚ) × Gt => estep q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList Encoding.encRat)) (encList Encoding.encRat)) encG)
      (encList Encoding.encRat) := by
    unfold estep
    fun_prop
  refine ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.foldlWith_of_bounded_growth
    (par := fun p : (ℕ × List ℚ) × List Gt => p.1) (list := fun p => p.2)
    (init := fun _ => ([] : List ℚ)) (step := estep) (encA := encG) (encL := encList encG)
    (encP := encPair encUnary (encList Encoding.encRat))
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℚ) × List Gt => p.1)
      (encPair (encPair encUnary (encList Encoding.encRat)) (encList encG))
      (encPair encUnary (encList Encoding.encRat))).tidy
    (by fun_prop : ComputableInPolyTime (fun p : (ℕ × List ℚ) × List Gt => p.2)
      (encPair (encPair encUnary (encList Encoding.encRat)) (encList encG)) (encList encG)).tidy
    (ComputableInPolyTime.const _).tidy hstep.tidy
    (growth := fun p => 10 * p.1.1 + 13) ?_ ?_)
  · refine PolyBounded.of_forall_le 13 1 (fun p => ?_)
    have : p.1.1 ≤ (encPair (encPair encUnary (encList Encoding.encRat)) (encList encG) p).length := by
      rw [length_encPair, length_encPair]
      show p.1.1 ≤ 2 * (2 * (List.replicate p.1.1 true).length + 1 + _) + 1 + _
      simp only [List.length_replicate]
      omega
    simp only [pow_one]
    omega
  · intro p st g _
    unfold estep
    have := capv_len p.1.1 (raw p.1.2 st g)
    simp only [length_encList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega


theorem pNat_poly : ComputableInPolyTime (fun n : ℕ => NetworkEquilibriumCLS.LinearNash.encNat n)
    encNat encBits := by
  unfold NetworkEquilibriumCLS.LinearNash.encNat
  fun_prop

@[fun_prop] theorem pNat_poly' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) :
    ComputableInPolyTime (fun a => NetworkEquilibriumCLS.LinearNash.encNat (f a)) input encBits :=
  pNat_poly.comp hf

theorem pInt_poly : ComputableInPolyTime (fun z : ℤ => NetworkEquilibriumCLS.LinearNash.encInt z)
    encIntBin encBits := by
  unfold NetworkEquilibriumCLS.LinearNash.encInt
  fun_prop

@[fun_prop] theorem pInt_poly' {α : Type} {input : α ↪ List Bool} {f : α → ℤ}
    (hf : ComputableInPolyTime f input encIntBin) :
    ComputableInPolyTime (fun a => NetworkEquilibriumCLS.LinearNash.encInt (f a)) input encBits :=
  pInt_poly.comp hf

theorem pRat_poly : ComputableInPolyTime (fun q : ℚ => NetworkEquilibriumCLS.LinearNash.encRat q)
    Encoding.encRat encBits := by
  unfold NetworkEquilibriumCLS.LinearNash.encRat
  fun_prop

theorem printL_poly : ComputableInPolyTime printL (encList Encoding.encRat) encBits := by
  have : ComputableInPolyTime (fun l : List ℚ => (l.flatMap NetworkEquilibriumCLS.LinearNash.encRat))
      (encList Encoding.encRat) encBits := by
    have h1 : ComputableInPolyTime (fun p : List ℚ × ℚ => NetworkEquilibriumCLS.LinearNash.encRat p.2)
        (encPair (encList Encoding.encRat) Encoding.encRat) (encList encBool) :=
      (bits_encList_polyTime encBool).1.comp (pRat_poly.comp (by fun_prop))
    have h2 := ComputableTidilyInPolyTime.flatMapWithInput
      (f := fun (_ : List ℚ) (q : ℚ) => NetworkEquilibriumCLS.LinearNash.encRat q)
      (list := fun l : List ℚ => l) (encIn := encList Encoding.encRat) (encA := Encoding.encRat)
      (by fun_prop : ComputableInPolyTime (fun l : List ℚ => l) (encList Encoding.encRat)
        (encList Encoding.encRat)).tidy h1.tidy
    exact (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.of_tidy h2)
  unfold printL NetworkEquilibriumCLS.LinearNash.encList
  fun_prop


@[fun_prop] theorem evalAll_poly' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → List ℚ}
    {h : α → List Gt}
    (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList Encoding.encRat))
    (hh : ComputableInPolyTime h input (encList encG)) :
    ComputableInPolyTime (fun a => evalAll (f a) (g a) (h a)) input (encList Encoding.encRat) := by
  have := evalAll_poly.comp ((hf.prod hg).prod hh)
  exact this

@[fun_prop] theorem printL_poly' {α : Type} {input : α ↪ List Bool} {f : α → List ℚ}
    (hf : ComputableInPolyTime f input (encList Encoding.encRat)) :
    ComputableInPolyTime (fun a => printL (f a)) input encBits :=
  printL_poly.comp hf

theorem rGates_poly : ComputableInPolyTime (rList rGate) encBits (encPair (encList encG) encBits) :=
  rList_poly rGate rGate_poly rGate_suf

theorem rNats_poly : ComputableInPolyTime (rList rNat) encBits (encPair (encList encNat) encBits) :=
  rList_poly rNat rNat_poly rNat_suf

theorem rRats_poly : ComputableInPolyTime (rList rRat) encBits
    (encPair (encList Encoding.encRat) encBits) :=
  rList_poly rRat rRat_poly rRat_suf

@[fun_prop] theorem rGates_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => rList rGate (f a)) input (encPair (encList encG) encBits) :=
  rGates_poly.comp hf

@[fun_prop] theorem rNats_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => rList rNat (f a)) input (encPair (encList encNat) encBits) :=
  rNats_poly.comp hf

@[fun_prop] theorem rRats_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => rList rRat (f a)) input (encPair (encList Encoding.encRat) encBits) :=
  rRats_poly.comp hf

theorem E_poly : ComputableInPolyTime E encBits encBits := by
  unfold E
  fun_prop


theorem hpg : ComputableInPolyTime (fun s : List Bool => (rList rGate s).2) encBits encBits :=
  ComputableInPolyTime.snd' rGates_poly
theorem hpo : ComputableInPolyTime (fun s : List Bool => (rList rNat (rList rGate s).2).2) encBits encBits :=
  ComputableInPolyTime.snd' (rNats_poly.comp hpg)

theorem pre_poly : ComputableInPolyTime pre encBits encBits := by
  unfold pre
  exact ComputableInPolyTime.bitsTakeWithInput (list := fun s => s)
    (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.id')
    (ComputableInPolyTime.unary_sub' ComputableInPolyTime.length_bits
      (ComputableInPolyTime.length_bits_comp hpo))

theorem epsOf_poly : ComputableInPolyTime epsOf encBits Encoding.encRat := by
  unfold epsOf
  exact ComputableInPolyTime.fst' (rRat_poly.comp hpo)

theorem lipOf_poly : ComputableInPolyTime lipOf encBits Encoding.encRat := by
  unfold lipOf
  exact ComputableInPolyTime.fst' (rRat_poly.comp (ComputableInPolyTime.snd' (rRat_poly.comp hpo)))

theorem printL_eq (l : List ℚ) :
    NetworkEquilibriumCLS.LinearNash.encList NetworkEquilibriumCLS.LinearNash.encRat l = printL l := rfl

attribute [local irreducible] pre epsOf lipOf E printL rList

@[fun_prop] theorem pre_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => pre (f a)) input encBits := pre_poly.comp (f := pre) (g := f) hf

@[fun_prop] theorem epsOf_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => epsOf (f a)) input Encoding.encRat := epsOf_poly.comp (f := epsOf) (g := f) hf

@[fun_prop] theorem lipOf_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => lipOf (f a)) input Encoding.encRat := lipOf_poly.comp (f := lipOf) (g := f) hf

theorem evq_poly : ComputableInPolyTime (fun p : List Bool × List ℚ => evq p.1 p.2)
    (encPair encBits (encList Encoding.encRat)) (encList Encoding.encRat) := by
  unfold evq
  simp only [printL_eq]
  have h1 : ComputableInPolyTime (fun p : List Bool × List ℚ => pre p.1 ++ printL p.2)
      (encPair encBits (encList Encoding.encRat)) encBits := by fun_prop
  have h2 := E_poly.comp (f := E) (g := fun p : List Bool × List ℚ => pre p.1 ++ printL p.2) h1
  have h3 := rRats_poly.comp (f := rList rRat)
    (g := fun p : List Bool × List ℚ => E (pre p.1 ++ printL p.2)) h2
  exact ComputableInPolyTime.fst' h3

@[fun_prop] theorem evq_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool} {g : α → List ℚ}
    (hf : ComputableInPolyTime f input encBits) (hg : ComputableInPolyTime g input (encList Encoding.encRat)) :
    ComputableInPolyTime (fun a => evq (f a) (g a)) input (encList Encoding.encRat) :=
  evq_poly.comp (f := fun p : List Bool × List ℚ => evq p.1 p.2) (g := fun a => (f a, g a)) (hf.prod hg)

@[fun_prop] theorem clipQ_poly' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input Encoding.encRat) :
    ComputableInPolyTime (fun a => clipQ (f a)) input Encoding.encRat := by
  unfold clipQ
  fun_prop

theorem gq_poly : ComputableInPolyTime (fun p : List Bool × List ℚ => gq p.1 p.2)
    (encPair encBits (encList Encoding.encRat)) (encList Encoding.encRat) := by
  unfold gq
  fun_prop

theorem pq_poly : ComputableInPolyTime (fun p : List Bool × List ℚ => pq p.1 p.2)
    (encPair encBits (encList Encoding.encRat)) Encoding.encRat := by
  unfold pq
  fun_prop

attribute [local irreducible] evq gq pq

@[fun_prop] theorem gq_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool} {g : α → List ℚ}
    (hf : ComputableInPolyTime f input encBits) (hg : ComputableInPolyTime g input (encList Encoding.encRat)) :
    ComputableInPolyTime (fun a => gq (f a) (g a)) input (encList Encoding.encRat) :=
  gq_poly.comp (f := fun p : List Bool × List ℚ => gq p.1 p.2) (hf.prod hg)

@[fun_prop] theorem pq_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool} {g : α → List ℚ}
    (hf : ComputableInPolyTime f input encBits) (hg : ComputableInPolyTime g input (encList Encoding.encRat)) :
    ComputableInPolyTime (fun a => pq (f a) (g a)) input Encoding.encRat :=
  pq_poly.comp (f := fun p : List Bool × List ℚ => pq p.1 p.2) (hf.prod hg)

theorem Mof_poly : ComputableInPolyTime ContiguousCake597.Approximate.MEM.Mof encBits encNat := by
  unfold ContiguousCake597.Approximate.MEM.Mof
  exact ComputableInPolyTime.binary_two_pow.comp (f := fun k : ℕ => 2 ^ k)
    (g := fun s : List Bool => 2 * s.length + 3) (by fun_prop)

@[fun_prop] theorem Mof_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f input encBits) :
    ComputableInPolyTime (fun a => ContiguousCake597.Approximate.MEM.Mof (f a)) input encNat :=
  Mof_poly.comp hf

theorem pc_poly : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => pc p.1.1 p.1.2 p.2)
    (encPair (encPair encNat (encList encNat)) encUnary) encNat := by
  unfold pc cutN
  fun_prop

attribute [local irreducible] pc

@[fun_prop] theorem pc_poly' {α : Type} {e : α ↪ List Bool} {M : α → ℕ} {y : α → List ℕ}
    {j : α → ℕ} (hM : ComputableInPolyTime M e encNat) (hy : ComputableInPolyTime y e (encList encNat))
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => pc (M x) (y x) (j x)) e encNat :=
  pc_poly.comp (f := fun p : (ℕ × List ℕ) × ℕ => pc p.1.1 p.1.2 p.2)
    (g := fun x => ((M x, y x), j x)) ((hM.prod hy).prod hj)

theorem pt_poly : ComputableInPolyTime (fun p : List Bool × List ℕ => pt p.1 p.2)
    (encPair encBits (encList encNat)) (encList Encoding.encRat) := by
  unfold pt
  fun_prop

attribute [local irreducible] pt

@[fun_prop] theorem pt_poly' {α : Type} {input : α ↪ List Bool} {f : α → List Bool} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encBits) (hg : ComputableInPolyTime g input (encList encNat)) :
    ComputableInPolyTime (fun a => pt (f a) (g a)) input (encList Encoding.encRat) :=
  pt_poly.comp (f := fun p : List Bool × List ℕ => pt p.1 p.2) (hf.prod hg)

theorem emb_poly : ComputableInPolyTime (fun p : (ℕ × List ℚ) × ℕ => emb p.1.1 p.1.2 p.2)
    (encPair (encPair encNat (encList Encoding.encRat)) encUnary) Encoding.encRat := by
  unfold emb
  fun_prop

attribute [local irreducible] emb

@[fun_prop] theorem emb_poly' {α : Type} {e : α ↪ List Bool} {M : α → ℕ} {z : α → List ℚ}
    {j : α → ℕ} (hM : ComputableInPolyTime M e encNat)
    (hz : ComputableInPolyTime z e (encList Encoding.encRat))
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => emb (M x) (z x) (j x)) e Encoding.encRat :=
  emb_poly.comp (f := fun p : (ℕ × List ℚ) × ℕ => emb p.1.1 p.1.2 p.2)
    (g := fun x => ((M x, z x), j x)) ((hM.prod hz).prod hj)

theorem dist3_poly : ComputableInPolyTime (fun p : List ℚ × List ℚ => dist3 p.1 p.2)
    (encPair (encList Encoding.encRat) (encList Encoding.encRat)) Encoding.encRat := by
  unfold dist3
  fun_prop

attribute [local irreducible] dist3

@[fun_prop] theorem dist3_poly' {α : Type} {e : α ↪ List Bool} {x z : α → List ℚ}
    (hx : ComputableInPolyTime x e (encList Encoding.encRat))
    (hz : ComputableInPolyTime z e (encList Encoding.encRat)) :
    ComputableInPolyTime (fun a => dist3 (x a) (z a)) e Encoding.encRat :=
  dist3_poly.comp (f := fun p : List ℚ × List ℚ => dist3 p.1 p.2) (hx.prod hz)

attribute [local irreducible] ContiguousCake597.Approximate.MEM.Mof

theorem labTest_poly : ComputableInPolyTime (fun q : (List Bool × List ℕ) × ℕ =>
    decide (0 < pc (ContiguousCake597.Approximate.MEM.Mof q.1.1) q.1.2 q.2) &&
      decide (emb (ContiguousCake597.Approximate.MEM.Mof q.1.1) (gq q.1.1 (pt q.1.1 q.1.2)) q.2 ≤
        (pc (ContiguousCake597.Approximate.MEM.Mof q.1.1) q.1.2 q.2 : ℚ)))
    (encPair (encPair encBits (encList encNat)) encUnary) encBool := by
  fun_prop

theorem labCLS_poly : ComputableInPolyTime (fun p : List Bool × List ℕ => labCLS p.1 p.2)
    (encPair encBits (encList encNat)) encUnary := by
  have hl : ComputableInPolyTime (fun _ : List Bool × List ℕ => List.range 4)
      (encPair encBits (encList encNat)) (encList encUnary) :=
    ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.const _)
  have hf := ComputableInPolyTime.filterWithInput (test := fun (p : List Bool × List ℕ) (j : ℕ) =>
    decide (0 < pc (ContiguousCake597.Approximate.MEM.Mof p.1) p.2 j) &&
      decide (emb (ContiguousCake597.Approximate.MEM.Mof p.1) (gq p.1 (pt p.1 p.2)) j ≤
        (pc (ContiguousCake597.Approximate.MEM.Mof p.1) p.2 j : ℚ))) hl labTest_poly
  exact (ComputableInPolyTime.headD (encA := encUnary) 0).comp hf


def x0f (p : List Bool × List (List ℕ)) : List ℚ := pt p.1 (p.2.getD 0 [])
def vbf (p : List Bool × List (List ℕ)) (b : ℕ) : List ℚ := pt p.1 (p.2.getD (b + 1) [])
def badf (p : List Bool × List (List ℕ)) : List ℕ :=
  (List.range 3).filter fun b =>
    decide (lipOf p.1 * dist3 (x0f p) (vbf p b) < dist3 (gq p.1 (x0f p)) (gq p.1 (vbf p b)))

theorem ans_eq (p : List Bool × List (List ℕ)) : ansCLS p.1 p.2 =
    if (badf p).isEmpty then
      (if decide (pq p.1 (x0f p) - epsOf p.1 ≤ pq p.1 (gq p.1 (x0f p))) then
        [false] ++ printL (x0f p)
       else [true, false] ++ (printL (x0f p) ++ printL (gq p.1 (x0f p))))
    else [true, true] ++ (printL (x0f p) ++ printL (vbf p ((badf p).headD 0))) := by
  unfold ansCLS badf x0f vbf
  simp only [printL_eq, List.isEmpty_iff, decide_eq_true_eq, List.cons_append, List.nil_append]

theorem x0f_poly : ComputableInPolyTime x0f (encPair encBits (encList (encList encNat)))
    (encList Encoding.encRat) := by
  unfold x0f
  fun_prop

theorem vbf_poly : ComputableInPolyTime (fun q : (List Bool × List (List ℕ)) × ℕ => vbf q.1 q.2)
    (encPair (encPair encBits (encList (encList encNat))) encUnary) (encList Encoding.encRat) := by
  unfold vbf
  fun_prop

attribute [local irreducible] x0f vbf

@[fun_prop] theorem x0f_poly' {α : Type} {e : α ↪ List Bool} {f : α → List Bool × List (List ℕ)}
    (hf : ComputableInPolyTime f e (encPair encBits (encList (encList encNat)))) :
    ComputableInPolyTime (fun a => x0f (f a)) e (encList Encoding.encRat) :=
  x0f_poly.comp (f := x0f) (g := f) hf

@[fun_prop] theorem vbf_poly' {α : Type} {e : α ↪ List Bool} {f : α → List Bool × List (List ℕ)}
    {b : α → ℕ} (hf : ComputableInPolyTime f e (encPair encBits (encList (encList encNat))))
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun a => vbf (f a) (b a)) e (encList Encoding.encRat) :=
  vbf_poly.comp (f := fun q : (List Bool × List (List ℕ)) × ℕ => vbf q.1 q.2) (g := fun a => (f a, b a))
    (hf.prod hb)

theorem badTest_poly : ComputableInPolyTime (fun q : (List Bool × List (List ℕ)) × ℕ =>
    decide (lipOf q.1.1 * dist3 (x0f q.1) (vbf q.1 q.2) < dist3 (gq q.1.1 (x0f q.1)) (gq q.1.1 (vbf q.1 q.2))))
    (encPair (encPair encBits (encList (encList encNat))) encUnary) encBool := by
  fun_prop

theorem badf_poly : ComputableInPolyTime badf (encPair encBits (encList (encList encNat)))
    (encList encUnary) := by
  have hl : ComputableInPolyTime (fun _ : List Bool × List (List ℕ) => List.range 3)
      (encPair encBits (encList (encList encNat))) (encList encUnary) :=
    ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.const _)
  exact ComputableInPolyTime.filterWithInput (test := fun (p : List Bool × List (List ℕ)) (b : ℕ) =>
    decide (lipOf p.1 * dist3 (x0f p) (vbf p b) < dist3 (gq p.1 (x0f p)) (gq p.1 (vbf p b)))) hl badTest_poly

attribute [local irreducible] badf

theorem ansCLS_poly : ComputableInPolyTime (fun p : List Bool × List (List ℕ) => ansCLS p.1 p.2)
    (encPair encBits (encList (encList encNat))) encBits := by
  simp only [ans_eq]
  have hb := badf_poly
  have hx := x0f_poly
  have hc : ComputableInPolyTime (fun p : List Bool × List (List ℕ) => (badf p).isEmpty)
      (encPair encBits (encList (encList encNat))) encBool :=
    (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.listIsEmpty' encUnary)).comp hb
  have hi : ComputableInPolyTime (fun p : List Bool × List (List ℕ) => (badf p).headD 0)
      (encPair encBits (encList (encList encNat))) encUnary :=
    (ComputableInPolyTime.headD (encA := encUnary) 0).comp hb
  fun_prop

end CLSPPADPoly

open Turing.MultiTapeTM in
theorem solution :
    ComputableInPolyTime (fun p : List Bool × List ℕ => NetworkEquilibriumCLS.LinearNash.CLSPPAD.labCLS p.1 p.2)
      (encPair encBits (encList encNat)) encUnary ∧
    ComputableInPolyTime (fun p : List Bool × List (List ℕ) => NetworkEquilibriumCLS.LinearNash.CLSPPAD.ansCLS p.1 p.2)
      (encPair encBits (encList (encList encNat))) encBits :=
  ⟨CLSPPADPoly.labCLS_poly, CLSPPADPoly.ansCLS_poly⟩
