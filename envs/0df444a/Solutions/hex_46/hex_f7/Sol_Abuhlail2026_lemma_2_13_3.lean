-- Prove2me | solution 1 for Abuhlail2026.lemma_2_13_3
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:55:15.599881+00:00
-- url     : https://prove2.me/submissions/5123d98f-d528-4097-a20e-c3c7a34a5e64

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false

namespace Abuhlail2026

open Demiring

variable {S : Type*} (R : Demiring S)

theorem add_rearr {p q r s : S} :
    R.add p (R.add (R.add q r) s) = R.add (R.add (R.add p q) s) r := by
  calc R.add p (R.add (R.add q r) s)
      = R.add (R.add p (R.add q r)) s := (R.add_assoc p _ s).symm
    _ = R.add (R.add (R.add p q) r) s := by rw [← R.add_assoc p q r]
    _ = R.add (R.add (R.add p q) s) r := by
        calc R.add (R.add (R.add p q) r) s
            = R.add (R.add p q) (R.add r s) := R.add_assoc _ _ _
          _ = R.add (R.add p q) (R.add s r) := by rw [R.add_comm r s]
          _ = R.add (R.add (R.add p q) s) r := (R.add_assoc _ _ _).symm

theorem add_add_comm_mid {p q r s : S} :
    R.add (R.add p q) (R.add r s) = R.add (R.add p r) (R.add q s) := by
  calc R.add (R.add p q) (R.add r s)
      = R.add (R.add (R.add p q) r) s := (R.add_assoc _ _ _).symm
    _ = R.add (R.add (R.add p r) q) s := by
        congr 1
        calc R.add (R.add p q) r = R.add p (R.add q r) := R.add_assoc p q r
          _ = R.add p (R.add r q) := by rw [R.add_comm q r]
          _ = R.add (R.add p r) q := (R.add_assoc p r q).symm
    _ = R.add (R.add p r) (R.add q s) := R.add_assoc _ _ _

theorem inSubClosure_prod {A B : Set S} {x y : S} (hx : x ∈ R.subClosure A)
    (hy : y ∈ R.subClosure B) : R.mul x y ∈ R.subClosure (R.prod A B) := by
  obtain ⟨a, ha, a', ha', hxa⟩ := hx
  obtain ⟨b, hb, b', hb', hyb⟩ := hy
  have e1 : R.mul a' b = R.add (R.mul x b) (R.mul a b) := by
    rw [← hxa]; exact R.right_distrib x a b
  have exb : R.mul x b' = R.add (R.mul x y) (R.mul x b) := by
    rw [← hyb]; exact R.left_distrib x y b
  have e2 : R.mul a' b' = R.add (R.add (R.mul x y) (R.mul x b)) (R.mul a b') := by
    calc R.mul a' b' = R.add (R.mul x b') (R.mul a b') := by
          rw [← hxa]; exact R.right_distrib x a b'
      _ = R.add (R.add (R.mul x y) (R.mul x b)) (R.mul a b') := by rw [exb]
  refine ⟨R.add (R.mul a' b) (R.mul a b'), InProd.add (InProd.mul ha' hb) (InProd.mul ha hb'),
    R.add (R.mul a' b') (R.mul a b), InProd.add (InProd.mul ha' hb') (InProd.mul ha hb), ?_⟩
  rw [e1, e2]
  exact add_rearr R

theorem subClosure_prod_subset {A B : Set S} :
    R.prod (R.subClosure A) (R.subClosure B) ⊆ R.subClosure (R.prod A B) := by
  intro z hz
  induction hz with
  | mul hx hy => exact inSubClosure_prod R hx hy
  | add _ _ ih1 ih2 =>
    obtain ⟨a, ha, a', ha', h1⟩ := ih1
    obtain ⟨b, hb, b', hb', h2⟩ := ih2
    refine ⟨R.add a b, InProd.add ha hb, R.add a' b', InProd.add ha' hb', ?_⟩
    rw [add_add_comm_mid R, h1, h2]

theorem subClosure_mono {A P : Set S} (h : A ⊆ P) : R.subClosure A ⊆ R.subClosure P := by
  intro s hs
  obtain ⟨a, ha, a', ha', hsa⟩ := hs
  exact ⟨a, h ha, a', h ha', hsa⟩

theorem prod_mono {A A' B B' : Set S} (hA : A ⊆ A') (hB : B ⊆ B') :
    R.prod A B ⊆ R.prod A' B' := by
  intro z hz
  induction hz with
  | mul hx hy => exact InProd.mul (hA hx) (hB hy)
  | add _ _ ih1 ih2 => exact InProd.add ih1 ih2

theorem sub_mem_of_mem {A : Set S} (hA : R.IsIdeal A) {x : S} (hx : x ∈ A) :
    x ∈ R.subClosure A := by
  obtain ⟨a0, ha0⟩ := hA.1
  exact ⟨a0, ha0, R.add x a0, hA.2.1 x hx a0 ha0, rfl⟩

theorem subClosure_idem {X : Set S} (hXadd : ∀ a ∈ X, ∀ b ∈ X, R.add a b ∈ X) :
    R.subClosure (R.subClosure X) ⊆ R.subClosure X := by
  intro s hs
  obtain ⟨a, ha, a', ha', hsa⟩ := hs
  obtain ⟨u, hu, u', hu', hau⟩ := ha
  obtain ⟨v, hv, v', hv', ha'v⟩ := ha'
  have ht : R.add (R.add a u) v ∈ X := by
    rw [hau]; exact hXadd _ hu' _ hv
  have ht' : R.add (R.add a' v) u ∈ X := by
    rw [ha'v]; exact hXadd _ hv' _ hu
  refine ⟨R.add (R.add a u) v, ht, R.add (R.add a' v) u, ht', ?_⟩
  calc R.add s (R.add (R.add a u) v)
      = R.add (R.add (R.add s a) u) v := by
        rw [← R.add_assoc s (R.add a u) v, ← R.add_assoc s a u]
    _ = R.add (R.add a' u) v := by rw [hsa]
    _ = R.add (R.add a' v) u := by
        rw [R.add_assoc a' u v, R.add_comm u v]
        exact (R.add_assoc a' v u).symm

theorem lemma_2_13_3 (A B : Set S) (hA : R.IsIdeal A) (hB : R.IsIdeal B) :
    R.subClosure (R.prod (R.subClosure A) (R.subClosure B)) = R.subClosure (R.prod A B) := by
  have hPadd : ∀ a ∈ R.prod A B, ∀ b ∈ R.prod A B, R.add a b ∈ R.prod A B :=
    fun _ ha _ hb => InProd.add ha hb
  apply Set.Subset.antisymm
  · exact fun _ hs => subClosure_idem R hPadd (subClosure_mono R (subClosure_prod_subset R) hs)
  · apply subClosure_mono R
    apply prod_mono R _ _
    · intro x hx
      exact sub_mem_of_mem R hA hx
    · intro y hy
      exact sub_mem_of_mem R hB hy

end Abuhlail2026

theorem solution {S : Type*} (R : Abuhlail2026.Demiring S) (A B : Set S) (hA : R.IsIdeal A)
    (hB : R.IsIdeal B) :
    R.subClosure (R.prod (R.subClosure A) (R.subClosure B)) = R.subClosure (R.prod A B) :=
  Abuhlail2026.lemma_2_13_3 R A B hA hB


