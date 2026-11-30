-- Prove2me | solution 1 for GlobalTheory.ColFilt.bijective_of_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:32:17.055145+00:00
-- url     : https://prove2.me/submissions/a90c8451-bc8f-4ce4-8f15-4a90ef1d56c5

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Theorems.hex_43.hex_16.Thm_GlobalTheory_ColFilt_exists_graded
import Theorems.hex_d9.hex_c3.Thm_GlobalTheory_ColFilt_coneAcyclic_of_graded
import Theorems.hex_a5.hex_c7.Thm_GlobalTheory_ColFilt_bijective_of_coneAcyclic
import Theorems.hex_61.hex_5e.Thm_GlobalTheory_ColFilt_coneAcyclic_of_bijective
import Theorems.hex_39.hex_8e.Thm_GlobalTheory_ColFilt_IsColumns_isFilt
import Theorems.hex_81.hex_50.Thm_GlobalTheory_ColFilt_IsColumns_isFilt_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
variable {ι}
variable (ι) {J : Type*} (Ij : J → CochainComplex C ℤ) (e : J → ℤ)
variable {ι}
namespace GlobalTheory.ColFilt
theorem _root_.solution {L T : CochainComplex C ℤ} {CL CT : ℤ → CochainComplex C ℤ}
    {ιL : ∀ p k t, p + k = t → ((CL p).X k ⟶ L.X t)} {ιT : ∀ p k t, p + k = t → ((CT p).X k ⟶ T.X t)}
    (hL : IsColumns L CL ιL) (hT : IsColumns T CT ιT) {J : Type*} [Finite J] (Ij : J → CochainComplex C ℤ)
    [∀ j, (Ij j).IsStrictlyGE 0] (I : CochainComplex C ℤ) [I.IsStrictlyGE 0] (e : J → ℤ)
    (Φ : ∀ n, (∀ j, Cochain L (Ij j) (n - e j)) →+ Cochain T I n)
    (hd : ∀ n m, n + 1 = m → ∀ α, Φ m (fun j => δ _ _ (α j)) = δ n m (Φ n α))
    (hF : ∀ p n α, (∀ j, α j ∈ van ιL (Ij j) p (n - e j)) → Φ n α ∈ van ιT I p n)
    (hG : ∀ p ≤ 0, ∃ ψ : ∀ m, (∀ j, CohomologyClass (CL p) (Ij j) (m - e j)) → CohomologyClass (CT p) I m,
      (∀ m, Function.Bijective (ψ m)) ∧
      ∀ n m (h : n + p = m) (α : ∀ j, Cochain L (Ij j) (n - e j)), (∀ j, α j ∈ van ιL (Ij j) p (n - e j)) →
        ∀ (a : ∀ j, Cocycle (CL p) (Ij j) (m - e j)) (b : Cocycle (CT p) I m),
          (∀ j, (a j).1 = restr ιL (Ij j) p (n - e j) (m - e j) (by omega) (α j)) →
          b.1 = restr ιT I p n m h (Φ n α) → ψ m (fun j => CohomologyClass.mk (a j)) = CohomologyClass.mk b)
    (n : ℤ) (φ : (∀ j, CohomologyClass L (Ij j) (n - e j)) → CohomologyClass T I n)
    (hφ : ∀ (a : ∀ j, Cocycle L (Ij j) (n - e j)) (b : Cocycle T I n), b.1 = Φ n (fun j => (a j).1) →
      φ (fun j => CohomologyClass.mk (a j)) = CohomologyClass.mk b) : Function.Bijective φ := by
  have hA := hL.isFilt_pi Ij e
  have hB := hT.isFilt I
  have hF' : ∀ p n, ∀ α ∈ vanPi ιL Ij e p n, Φ n α ∈ van ιT I p n := fun p n α hα => hF p n α fun j => hα j trivial
  choose Ψ hΨ hΨd using exists_graded hA hB Φ hd hF'
  refine bijective_of_coneAcyclic Φ hd (coneAcyclic_of_graded hA hB Φ hd hF' Ψ hΨ fun p hp => ?_) n φ hφ
  obtain ⟨ψ, hb, hψ⟩ := hG p hp
  refine coneAcyclic_of_bijective (Ψ p) (hΨd p) ψ (fun m a b hab => ?_) hb
  obtain ⟨α, hα, hαa⟩ := hA.surj p (m - p) m (by omega) (fun j => (a j).1)
  refine hψ (m - p) m (by omega) α (fun j => hα j trivial) a b (fun j => (congrFun hαa j).symm) ?_
  rw [hab, ← hαa, hΨ p _ _ _ α hα]
end GlobalTheory.ColFilt
