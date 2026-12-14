-- Prove2me | solution 1 for IntegerBoxSieve.boxCount_le_card_mul_div_add_one_pow
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:50:09.196866+00:00
-- url     : https://prove2.me/submissions/26b942b1-f7a7-40fb-bbf6-51dfff3ba0fa

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve

set_option autoImplicit false


section



namespace IntegerBoxSieve



private theorem mem_box {σ : Type*} [Fintype σ] {s : σ → ℤ} {N : ℕ} :
    s ∈ box σ N ↔ ∀ i, -(N : ℤ) ≤ s i ∧ s i ≤ (N : ℤ) := by
  classical
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]













/-- Upper bound obtained by recording the quotient of each shifted
coordinate as well as its residue. -/
theorem _root_.solution {σ : Type*} [Fintype σ] (m : ℕ)
    (A : Finset (σ → ZMod m)) (N : ℕ) :
    boxCount (fun s => reduce m s ∈ A) N ≤ A.card * ((2*N)/m+1)^Fintype.card σ := by
  classical
  let q := (2*N)/m+1
  let k (s : σ → ℤ) (i : σ) := (s i + (N : ℤ)).toNat
  let F (s : σ → ℤ) : (σ → ZMod m) × (σ → ℕ) := (reduce m s, fun i => k s i / m)
  let Q : Finset (σ → ℕ) := Fintype.piFinset fun _ => Finset.range q
  let B := @Finset.filter _ (fun s => reduce m s ∈ A) (Classical.decPred _) (box σ N)
  have hB (s : σ → ℤ) : s ∈ B ↔ s ∈ box σ N ∧ reduce m s ∈ A :=
    @Finset.mem_filter _ (fun s => reduce m s ∈ A) (Classical.decPred _) _ _
  have hk (s : σ → ℤ) (h : s ∈ box σ N) (i : σ) : (k s i : ℤ) = s i + N :=
    Int.toNat_of_nonneg (by have := (mem_box.mp h i).1; omega)
  have hmap : ∀ s ∈ B, F s ∈ A ×ˢ Q := by
    intro s hs
    obtain ⟨hbox,hred⟩ := (hB s).mp hs
    refine Finset.mem_product.mpr ⟨hred,Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_⟩
    have hki : k s i ≤ 2*N := by
      have := (mem_box.mp hbox i).2
      have := hk s hbox i
      omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hki)
  have hinj : Set.InjOn F ↑B := by
    intro s hs t ht he
    funext i
    have hqs : k s i / m = k t i / m := congrFun (congrArg Prod.snd he) i
    have hred : (s i : ZMod m) = (t i : ZMod m) := congrFun (congrArg Prod.fst he) i
    have hs' := hk s ((hB s).mp hs).1 i
    have ht' := hk t ((hB t).mp ht).1 i
    have hshift : (k s i : ZMod m) = (k t i : ZMod m) := by
      have he : ((k s i : ℤ) : ZMod m) = ((k t i : ℤ) : ZMod m) := by
        rw [hs',ht',Int.cast_add,Int.cast_add,hred]
      simpa only [Int.cast_natCast] using he
    have hrs := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hshift
    have ha := Nat.mod_add_div (k s i) m
    have hb := Nat.mod_add_div (k t i) m
    rw [hqs,hrs] at ha
    omega
  have hc := Finset.card_le_card_of_injOn F hmap hinj
  simpa only [B,boxCount,Finset.card_product,Q,Fintype.card_piFinset,
    Finset.card_range,Finset.prod_const,Finset.card_univ,q] using hc













end IntegerBoxSieve

end
