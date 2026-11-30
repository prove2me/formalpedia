-- Prove2me | solution 1 for Freiman.workReverse20260919_s0005_plan0005_specs_all
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-20T08:00:17.171188+00:00
-- url     : https://prove2.me/submissions/518040ae-c7d0-4fc2-8ffe-30d8044136f1

import Theorems.hex_1b.hex_e2.Thm_Freiman_workReverse20260919_s0005_plan0005_specs_0000_0016
import Theorems.hex_6c.hex_94.Thm_Freiman_workReverse20260919_s0005_plan0005_specs_0016_0032
import Theorems.hex_95.hex_27.Thm_Freiman_workReverse20260919_s0005_plan0005_specs_0032_0048
import Theorems.hex_47.hex_7d.Thm_Freiman_workReverse20260919_s0005_plan0005_specs_0048_0064
import Theorems.hex_de.hex_1c.Thm_Freiman_workReverse20260919_s0005_plan0005_specs_0064_0080
import Theorems.hex_94.hex_b8.Thm_Freiman_workReverse20260919_s0005_plan0005_specs_0080_0091
import Definitions.hex_4b.hex_55.Def_Freiman_section14Model
import Mathlib.Data.Fintype.Pi

open Freiman
set_option synthInstance.maxSize 100000
set_option maxRecDepth 100000
namespace WorkReverseSource_Freiman_workReverse20260919_s0005_plan0005_specs_all.M7Section14Sep18
instance (r : CertRectangle) : Decidable (certRectangleValid r) := by
  unfold certRectangleValid
  infer_instance
instance (t : CertThreshold) : Decidable (certThresholdDataValid t) := by
  unfold certThresholdDataValid
  infer_instance
instance (z : CertField) (q : ℚ) : Decidable (certCoefficientBoundValid z q) := by
  unfold certCoefficientBoundValid
  infer_instance
instance (w : CertWitness) : Decidable (certWitnessValid w) := by
  unfold certWitnessValid
  infer_instance
instance (C : Section14Catalog) (S : Section14State) (caseId : ℕ)
    (gs : ℕ × Section14Spec) : Decidable (section14SpecValid C S caseId gs) := by
  unfold section14SpecValid
  infer_instance
instance (C : Section14Catalog) (S : Section14State) (p : Section14Plan) :
    Decidable (section14PlanValid C S p) := by
  unfold section14PlanValid
  infer_instance
instance (outer inner : CertRectangle) : Decidable (section14RectangleContains outer inner) := by
  unfold section14RectangleContains
  infer_instance
instance (C : Section14Catalog) (si : ℕ) (r : Section14Record) :
    Decidable (section14RecordValid C si r) := by
  unfold section14RecordValid
  infer_instance
instance (C : Section14Catalog) (si parent goal : ℕ) (branch : ℤ) :
    Decidable (section14Recorded C si parent goal branch) := by
  unfold section14Recorded
  infer_instance
instance (C : Section14Catalog) (si : ℕ) : Decidable (section14Coverage C si) := by
  unfold section14Coverage
  infer_instance
instance (C : Section14Catalog) (si : ℕ) : Decidable (section14StateValid C si) := by
  unfold section14StateValid
  infer_instance
end WorkReverseSource_Freiman_workReverse20260919_s0005_plan0005_specs_all.M7Section14Sep18

open Freiman
namespace WorkReverseSource_Freiman_workReverse20260919_s0005_plan0005_specs_all.M7Section14Sep18
universe u

theorem all_of_take_drop {α : Type u} (P : α → Prop) (xs : List α) (n : ℕ)
    (ht : ∀ x ∈ xs.take n, P x) (hd : ∀ x ∈ xs.drop n, P x) :
    ∀ x ∈ xs, P x := by
  intro x hx
  have hm : x ∈ xs.take n ++ xs.drop n := by
    simpa only [List.take_append_drop] using hx
  rcases List.mem_append.mp hm with h | h
  · exact ht x h
  · exact hd x h

theorem all_of_chunks {α : Type u} (P : α → Prop) (xs : List α) (lo size : ℕ)
    (ht : ∀ x ∈ (xs.drop lo).take size, P x)
    (hd : ∀ x ∈ xs.drop (lo+size), P x) : ∀ x ∈ xs.drop lo, P x := by
  apply all_of_take_drop P (xs.drop lo) size ht
  simpa only [List.drop_drop] using hd

theorem all_empty {α : Type u} (P : α → Prop) (xs : List α) (h : xs = []) :
    ∀ x ∈ xs, P x := by
  rw [h]
  exact fun x hx => False.elim (List.not_mem_nil hx)
end WorkReverseSource_Freiman_workReverse20260919_s0005_plan0005_specs_all.M7Section14Sep18

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman WorkReverseSource_Freiman_workReverse20260919_s0005_plan0005_specs_all.M7Section14Sep18
theorem _root_.solution : ∀ gs ∈ ((section14State section14Catalog 5).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs, section14SpecValid section14Catalog (section14State section14Catalog 5) ((section14State section14Catalog 5).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs := by
  let xs := ((section14State section14Catalog 5).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).specs
  let P := fun gs : ℕ × Section14Spec => section14SpecValid section14Catalog (section14State section14Catalog 5) ((section14State section14Catalog 5).plans[5]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan)).caseId gs
  have h91 : ∀ x ∈ xs.drop 91, P x := by
    apply all_empty P _
    rfl
  have h80 : ∀ x ∈ xs.drop 80, P x := by
    apply all_of_chunks P xs 80 11 (Freiman.workReverse20260919_s0005_plan0005_specs_0080_0091)
    exact h91
  have h64 : ∀ x ∈ xs.drop 64, P x := by
    apply all_of_chunks P xs 64 16 (Freiman.workReverse20260919_s0005_plan0005_specs_0064_0080)
    exact h80
  have h48 : ∀ x ∈ xs.drop 48, P x := by
    apply all_of_chunks P xs 48 16 (Freiman.workReverse20260919_s0005_plan0005_specs_0048_0064)
    exact h64
  have h32 : ∀ x ∈ xs.drop 32, P x := by
    apply all_of_chunks P xs 32 16 (Freiman.workReverse20260919_s0005_plan0005_specs_0032_0048)
    exact h48
  have h16 : ∀ x ∈ xs.drop 16, P x := by
    apply all_of_chunks P xs 16 16 (Freiman.workReverse20260919_s0005_plan0005_specs_0016_0032)
    exact h32
  have h0 : ∀ x ∈ xs.drop 0, P x := by
    apply all_of_chunks P xs 0 16 (Freiman.workReverse20260919_s0005_plan0005_specs_0000_0016)
    exact h16
  simpa only [List.drop_zero] using h0

#print axioms solution
