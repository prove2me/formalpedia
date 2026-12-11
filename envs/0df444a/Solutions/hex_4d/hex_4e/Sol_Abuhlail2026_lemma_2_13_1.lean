-- Prove2me | solution 1 for Abuhlail2026.lemma_2_13_1
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:55:14.979156+00:00
-- url     : https://prove2.me/submissions/f866c332-939e-4b7c-aa40-6ed72807f3b4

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

theorem lemma_2_13_1 (A B P : Set S)
    (hPadd : ∀ a ∈ P, ∀ b ∈ P, R.add a b ∈ P) (hPsub : R.subClosure P ⊆ P)
    (h : R.prod A B ⊆ P) : R.prod (R.subClosure A) (R.subClosure B) ⊆ P :=
  fun _ hz => hPsub (subClosure_mono R h (subClosure_prod_subset R hz))

end Abuhlail2026

theorem solution {S : Type*} (R : Abuhlail2026.Demiring S) (A B P : Set S)
    (hPadd : ∀ a ∈ P, ∀ b ∈ P, R.add a b ∈ P) (hPsub : R.subClosure P ⊆ P)
    (h : R.prod A B ⊆ P) : R.prod (R.subClosure A) (R.subClosure B) ⊆ P :=
  Abuhlail2026.lemma_2_13_1 R A B P hPadd hPsub h


