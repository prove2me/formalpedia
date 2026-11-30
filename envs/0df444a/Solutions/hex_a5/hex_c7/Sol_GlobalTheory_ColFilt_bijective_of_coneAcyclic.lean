-- Prove2me | solution 1 for GlobalTheory.ColFilt.bijective_of_coneAcyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:13:38.116017+00:00
-- url     : https://prove2.me/submissions/9c28c099-a9c4-4191-960b-4201c8a3e122

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Theorems.hex_3a.hex_f0.Thm_GlobalTheory_ColFilt_mk_eq_mk_iff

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
variable {J : Type*} {K K' I' : CochainComplex C ℤ} {I : J → CochainComplex C ℤ} {e : J → ℤ}
  (Φ : ∀ n, (∀ j, Cochain K (I j) (n - e j)) →+ Cochain K' I' n)
namespace GlobalTheory.ColFilt
theorem _root_.solution
    (hd : ∀ n m, n + 1 = m → ∀ α, Φ m (fun j => δ _ _ (α j)) = δ n m (Φ n α))
    (hc : ConeAcyclic (dPi K I e) (dC K' I') Φ) (n : ℤ)
    (φ : (∀ j, CohomologyClass K (I j) (n - e j)) → CohomologyClass K' I' n)
    (hφ : ∀ (a : ∀ j, Cocycle K (I j) (n - e j)) (b : Cocycle K' I' n), b.1 = Φ n (fun j => (a j).1) →
      φ (fun j => CohomologyClass.mk (a j)) = CohomologyClass.mk b) : Function.Bijective φ := by
  have hz : ∀ a : ∀ j, Cocycle K (I j) (n - e j), δ n (n + 1) (Φ n (fun j => (a j).1)) = 0 := by
    intro a
    rw [← hd _ _ rfl, ← map_zero (Φ (n + 1))]
    congr 1
    funext j
    exact Cocycle.δ_eq_zero (a j) _
  constructor
  · intro x x' h
    choose a ha using fun j => CohomologyClass.mk_surjective (x j)
    choose a' ha' using fun j => CohomologyClass.mk_surjective (x' j)
    obtain rfl : (fun j => CohomologyClass.mk (a j)) = x := funext ha
    obtain rfl : (fun j => CohomologyClass.mk (a' j)) = x' := funext ha'
    rw [hφ a (Cocycle.mk _ _ rfl (hz a)) rfl, hφ a' (Cocycle.mk _ _ rfl (hz a')) rfl,
      mk_eq_mk_iff _ _ (n - 1) (by omega)] at h
    obtain ⟨w, hw⟩ := h
    obtain ⟨v, -, hv, -⟩ := hc (n - 2) (n - 1) n (n + 1) (by omega) (by omega) rfl
      ((fun j => (a j).1) - fun j => (a' j).1) w
      (funext fun j => Cocycle.δ_eq_zero (a j - a' j) _) (by rw [map_sub]; exact hw.symm)
    funext j
    rw [mk_eq_mk_iff _ _ (n - 1 - e j) (by omega)]
    exact ⟨v j, (congrFun hv j).symm⟩
  · intro y
    obtain ⟨b, rfl⟩ := CohomologyClass.mk_surjective y
    obtain ⟨v, w, hv, hw⟩ := hc (n - 1) n (n + 1) (n + 2) (by omega) rfl (by omega) 0 b.1 (map_zero _)
      (by rw [map_zero]; exact (Cocycle.δ_eq_zero b _).symm)
    let a : ∀ j, Cocycle K (I j) (n - e j) := fun j => Cocycle.mk (v j) (n + 1 - e j) (by omega) (congrFun hv j).symm
    refine ⟨fun j => CohomologyClass.mk (a j), ?_⟩
    rw [hφ a (Cocycle.mk _ _ rfl (hz a)) rfl, eq_comm, mk_eq_mk_iff _ _ (n - 1) (by omega)]
    refine ⟨w, ?_⟩
    rw [eq_sub_iff_add_eq', hw]
    rfl
end GlobalTheory.ColFilt
