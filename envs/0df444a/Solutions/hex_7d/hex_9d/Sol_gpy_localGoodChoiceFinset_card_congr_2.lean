-- Prove2me | solution 2 for gpy_localGoodChoiceFinset_card_congr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:23:08.320779+00:00
-- url     : https://prove2.me/submissions/390c0d48-3d55-41f9-b4d8-e526f913980a

import Mathlib
open Classical
theorem solution {k : ℕ} {h : Fin k → ℕ} {i : Fin k}
    {p : ℕ} {hd he hd' he' : Prop} [Decidable hd] [Decidable he]
    [Decidable hd'] [Decidable he'] (h1 : hd ↔ hd') (h2 : he ↔ he') :
    ((Finset.univ : Finset (Option (Fin k) × Option (Fin k))).filter (fun ab =>
      (ab.1.isSome ↔ hd) ∧ (ab.2.isSome ↔ he) ∧
      (∀ j j', (ab.1 = some j ∨ ab.2 = some j) →
        (ab.1 = some j' ∨ ab.2 = some j') → h j ≡ h j' [MOD p]) ∧
      (∀ j, (ab.1 = some j ∨ ab.2 = some j) → ¬ h i ≡ h j [MOD p]))).card
      = ((Finset.univ : Finset (Option (Fin k) × Option (Fin k))).filter (fun ab =>
      (ab.1.isSome ↔ hd') ∧ (ab.2.isSome ↔ he') ∧
      (∀ j j', (ab.1 = some j ∨ ab.2 = some j) →
        (ab.1 = some j' ∨ ab.2 = some j') → h j ≡ h j' [MOD p]) ∧
      (∀ j, (ab.1 = some j ∨ ab.2 = some j) → ¬ h i ≡ h j [MOD p]))).card := by
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> try omega <;> try linarith <;> try grind)
  | grind
  | aesop
