-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.mcomps_smul_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:35:22.598181+00:00
-- url     : https://prove2.me/submissions/301ed59a-8d63-462f-9b62-6856f2c3c969

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
variable {ℓ : ℕ} {A : Type} [CommRing A] (φA : A →+* A) (ε : A)
  {D' D : Type} [AddCommGroup D'] [Module A D'] [AddCommGroup D] [Module A D] (Φ : D' →+ D)
  (N'' : Submodule A D')
variable (hΦ : ∀ (a : A) (x : D'), Φ (a • x) = φA a • Φ x)
include hΦ
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution (hℓ : 0 < ℓ) (hε : φA ε = ε ^ ℓ) {x : D} (hx : MComps ε Φ N'' ℓ x) :
    MComps ε Φ N'' ℓ (ε • x) := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨m, hm, rfl⟩ := hx
  refine ⟨(Fin.cons (ε • m (Fin.last k)) (fun i => m i.castSucc) : Fin (k + 1) → D'), ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using N''.smul_mem ε (hm (Fin.last k))
    · simpa using hm j.castSucc
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Fin.val_castSucc,
      Fin.val_last, hΦ, hε, pow_zero, one_mul, smul_add, smul_sum, smul_smul]
    rw [add_comm]
    congr 1
    · rw [← pow_succ']
    · refine sum_congr rfl fun i _ => ?_
      rw [← pow_succ']
end Formalism.RepresentationBoundsCohomology.N1
