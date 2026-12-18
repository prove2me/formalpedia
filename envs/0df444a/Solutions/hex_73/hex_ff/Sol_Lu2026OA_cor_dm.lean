-- Prove2me | solution 1 for Lu2026OA.cor_dm
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:49:26.703479+00:00
-- url     : https://prove2.me/submissions/b98b8e4c-48c6-4a7a-85eb-00ce00eb784e

import Theorems.hex_64.hex_35.Thm_Lu2026OA_cor_cyclic
import Theorems.hex_3b.hex_00.Thm_Lu2026OA_lem_field
import Theorems.hex_29.hex_98.Thm_Lu2026OA_lem_product
import Theorems.hex_a0.hex_5c.Thm_Lu2026OA_lem_necessary_inv
import Theorems.hex_a1.hex_2d.Thm_Lu2026OA_lem_necessary_card

open Lu2026OA

private lemma odd_group (v : ℕ) (ho : Odd v) (hv : 5 ≤ v) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G), Fintype.card G = v ∧ HasDMAdder G := by
  by_cases h9 : 9 ∣ v
  case neg =>
    have : NeZero v := ⟨by omega⟩
    exact ⟨ZMod v, inferInstance, inferInstance, ZMod.card v, (cor_cyclic v (by omega) h9).mpr ⟨ho,hv⟩⟩
  obtain ⟨a,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show v ≠ 0 by omega) 3 (by decide)
  have ha : 2 ≤ a := by
    by_contra! hh
    interval_cases a
    · simp at h9; omega
    · rw [pow_one] at h9; omega
  have h3 : 4 ≤ 3^a := le_trans (by decide : 4 ≤ 3^2) (Nat.pow_le_pow_right (by decide) ha)
  let K := GaloisField 3 a
  let : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 3^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 a (by omega)
  have hd := lem_field K (by omega)
  by_cases he : u = 1
  · rw [he, mul_one]; exact ⟨K, inferInstance, inferInstance, hc, hd⟩
  have hou := (Nat.odd_mul.mp ho).2
  have hu5 : 5 ≤ u := by have := Nat.odd_iff.mp hou; omega
  have : NeZero u := ⟨by omega⟩
  have hdu := (cor_cyclic u (by omega) (by omega)).mpr ⟨hou,hu5⟩
  exact ⟨K × ZMod u, inferInstance, inferInstance, by rw [Fintype.card_prod,hc,ZMod.card],
    lem_product _ _ hd hdu⟩

private def Realized (v : ℕ) :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G), Fintype.card G = v ∧ HasDMAdder G

private def tableRow {G : Type} [AddCommGroup G] {n : ℕ} (t : Fin n → G × G × G × G)
    (i : Fin 4) (j : Fin n) : G := ![0,(t j).1,(t j).2.1,(t j).2.2.1] i

private lemma from_table {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (hc : Fintype.card G = n)
    (t : Fin n → G × G × G × G)
    (cert : (∀ x y, (t x).2.2.2 = (t y).2.2.2 → x = y) ∧
      ∀ (s : Bool) (i j : Fin 4), i ≠ j → ∀ x y : Fin n,
        let row := if s then withAdder (tableRow t) (fun k => (t k).2.2.2) else tableRow t
        row i x - row j x = row i y - row j y → x = y) : HasDMAdder G := by
  let e := Fintype.equivFinOfCardEq hc
  let w := fun k => (t k).2.2.2
  have perm (f : Fin n → G) (h : Function.Injective f) : Function.Bijective (fun k => f (e k)) :=
    (Finite.injective_iff_bijective).mp (h.comp e.injective)
  refine ⟨fun i k => tableRow t i (e k), fun k => w (e k), ?_, perm w cert.1, ?_⟩
  · intro i j h
    exact perm (fun k => tableRow t i k - tableRow t j k) (fun x y => cert.2 false i j h x y)
  · intro i j h
    exact perm (fun k => withAdder (tableRow t) w i k - withAdder (tableRow t) w j k)
      (fun x y => cert.2 true i j h x y)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
private abbrev G12 := ZMod 3 × ZMod 2 × ZMod 2

private def col12 : Fin 12 → G12 × G12 × G12 × G12 :=
  ![((0,0,0),(0,0,0),(0,0,0),(0,0,0)),
    ((0,1,0),(0,1,1),(0,0,1),(1,1,0)),
    ((0,0,1),(1,1,1),(1,1,0),(1,0,1)),
    ((0,1,1),(2,0,0),(2,1,1),(0,1,1)),
    ((1,0,0),(0,0,1),(2,1,0),(1,1,1)),
    ((1,1,0),(2,0,1),(1,0,0),(0,0,1)),
    ((1,0,1),(1,1,0),(2,0,0),(0,1,0)),
    ((1,1,1),(2,1,0),(0,1,0),(1,0,0)),
    ((2,0,0),(1,0,0),(2,0,1),(2,0,1)),
    ((2,1,0),(0,1,0),(1,0,1),(2,1,1)),
    ((2,0,1),(2,1,1),(1,1,1),(2,0,0)),
    ((2,1,1),(1,0,1),(0,1,1),(2,1,0))]

private lemma order12 : Realized 12 := by
  have hc : Fintype.card G12 = 12 := by simp [G12,ZMod.card]
  refine ⟨G12, inferInstance, inferInstance, hc, from_table hc col12 ?_⟩
  decide +kernel

private abbrev G24 := ZMod 3 × ZMod 2 × ZMod 2 × ZMod 2

private def col24 : Fin 24 → G24 × G24 × G24 × G24 :=
  ![((0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0)),
    ((0,1,0,0),(0,0,1,0),(0,1,1,0),(0,1,0,0)),
    ((0,0,1,0),(1,0,0,0),(1,0,1,0),(0,0,1,0)),
    ((0,1,1,0),(2,1,1,0),(2,0,0,0),(0,1,1,0)),
    ((0,0,0,1),(0,1,0,0),(0,1,0,1),(0,0,0,1)),
    ((0,1,0,1),(0,1,1,0),(0,0,1,1),(0,1,0,1)),
    ((0,0,1,1),(1,1,0,0),(1,1,1,1),(0,0,1,1)),
    ((0,1,1,1),(2,0,1,0),(2,1,0,1),(0,1,1,1)),
    ((1,0,0,0),(0,1,1,1),(2,0,0,1),(2,1,1,0)),
    ((1,1,0,0),(1,1,0,1),(2,0,1,0),(1,1,1,1)),
    ((1,0,1,0),(2,0,1,1),(0,0,0,1),(2,0,0,0)),
    ((1,1,1,0),(2,1,0,1),(1,1,0,1),(1,0,1,0)),
    ((1,0,0,1),(0,0,1,1),(2,1,0,0),(2,1,1,1)),
    ((1,1,0,1),(1,0,0,1),(2,1,1,1),(1,1,1,0)),
    ((1,0,1,1),(2,1,1,1),(0,1,0,0),(2,0,0,1)),
    ((1,1,1,1),(2,0,0,1),(1,0,0,0),(1,0,1,1)),
    ((2,0,0,0),(0,1,0,1),(1,0,0,1),(1,1,0,1)),
    ((2,1,0,0),(1,0,1,0),(0,1,1,1),(1,0,0,1)),
    ((2,0,1,0),(1,0,1,1),(2,0,1,1),(2,0,1,0)),
    ((2,1,1,0),(2,1,0,0),(1,1,1,0),(2,1,0,1)),
    ((2,0,0,1),(0,0,0,1),(1,1,0,0),(1,1,0,0)),
    ((2,1,0,1),(1,1,1,0),(0,0,1,0),(1,0,0,0)),
    ((2,0,1,1),(1,1,1,1),(2,1,1,0),(2,0,1,1)),
    ((2,1,1,1),(2,0,0,0),(1,0,1,1),(2,1,0,0))]

private lemma order24 : Realized 24 := by
  have hc : Fintype.card G24 = 24 := by simp [G24,ZMod.card]
  refine ⟨G24, inferInstance, inferInstance, hc, from_table hc col24 ?_⟩
  decide +kernel

private lemma unique_two {G : Type} [AddCommGroup G] [Fintype G]
    (hm : Fintype.card G % 4 = 2) : ∃! a : G, addOrderOf a = 2 := by
  classical
  obtain ⟨a,ha⟩ := exists_prime_addOrderOf_dvd_card (G := G) 2 (by omega)
  refine ⟨a,ha,?_⟩
  intro b hb
  by_contra hba
  have ha0 : a ≠ 0 := by intro e; rw [e,addOrderOf_zero] at ha; contradiction
  have hb0 : b ≠ 0 := by intro e; rw [e,addOrderOf_zero] at hb; contradiction
  have aa : a + a = 0 := by simpa [ha, two_smul] using addOrderOf_nsmul_eq_zero a
  have bb : b + b = 0 := by simpa [hb, two_smul] using addOrderOf_nsmul_eq_zero b
  have na : -a = a := neg_eq_of_add_eq_zero_right aa
  have nb : -b = b := neg_eq_of_add_eq_zero_right bb
  let H : AddSubgroup G := {
    carrier := {0,a,b,a+b}
    zero_mem' := by simp
    neg_mem' := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro _ (rfl|rfl|rfl|rfl) <;> simp [na,nb,add_comm]
    add_mem' := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro _ _ (rfl|rfl|rfl|rfl) (rfl|rfl|rfl|rfl) <;>
        simp [aa,bb,add_comm,add_left_comm] }
  have hn : a+b ≠ 0 := fun h => hba ((neg_eq_of_add_eq_zero_right h).symm.trans na)
  have hc : Nat.card H = 4 := by
    change Nat.card (↥({0,a,b,a+b} : Set G)) = 4
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp [ha0.symm,hb0.symm,hn.symm]),
      Set.ncard_insert_of_notMem (by simp [Ne.symm hba,hb0]), Set.ncard_insert_of_notMem (by simp [ha0]),
      Set.ncard_singleton]
  have h := H.card_addSubgroup_dvd_card
  rw [hc,Nat.card_eq_fintype_card] at h
  omega

private lemma product_realized {a b : ℕ} (h1 : Realized a) (h2 : Realized b) : Realized (a*b) := by
  obtain ⟨A,ga,fa,rfl,ha⟩ := h1
  obtain ⟨B,gb,fb,rfl,hb⟩ := h2
  exact ⟨A × B, inferInstance, inferInstance, Fintype.card_prod A B, lem_product A B ha hb⟩

private lemma twopow (a : ℕ) (ha : 2 ≤ a) : Realized (2^a) := by
  let K := GaloisField 2 a
  let : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 2^a := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 a (by omega)
  exact ⟨K,inferInstance,inferInstance,hc,lem_field K (by
    rw [hc];exact Nat.pow_le_pow_right (by decide : 0 < 2) ha)⟩

private lemma triple (a : ℕ) (ha : 2 ≤ a) : Realized (2^a*3) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a < 4
    · interval_cases a
      · exact order12
      · exact order24
    rw [show 2^a*3 = 2^2*(2^(a-2)*3) by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ a)]]
    exact product_realized (twopow _ le_rfl) (ih _ (by omega) (by omega))

theorem solution (v : ℕ) (hv : 2 ≤ v) :
    (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G), Fintype.card G = v ∧ HasDMAdder G) ↔
      4 ≤ v ∧ v % 4 ≠ 2 := by
  constructor
  · rintro ⟨G,g,ft,rfl,D,w,hD,_⟩
    exact ⟨lem_necessary_card hv D hD, fun h => lem_necessary_inv (unique_two h) ⟨D,hD⟩⟩
  rintro ⟨h4,hn⟩
  by_cases ho : Odd v
  · exact odd_group v ho (by rw [Nat.odd_iff] at ho;omega)
  obtain ⟨a,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show v ≠ 0 by omega) 2 (by decide)
  have ha : 2 ≤ a := by
    by_contra! hh
    rw [Nat.odd_iff] at ho
    interval_cases a <;> norm_num at he <;> omega
  rw [he]
  rcases eq_or_ne u 1 with h1|h1
  · rw [h1,mul_one];exact twopow a ha
  by_cases h3 : u = 3
  · rw [h3];exact triple a ha
  exact product_realized (twopow a ha) (odd_group u (by rw [Nat.odd_iff];omega) (by omega))
