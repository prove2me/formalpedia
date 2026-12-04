-- Prove2me | solution 1 for GlobalTheory.MemN.TypesInhab.goodTupleIdempotent_central_and_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:50.048259+00:00
-- url     : https://prove2.me/submissions/5476635f-ed0f-4c42-9770-87a861a9dd41

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharpoly
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Theorems.hex_73.hex_d0.Thm_GlobalTheory_MemN_TypesInhab_ten_ne_zero
import Theorems.hex_57.hex_16.Thm_GlobalTheory_MemN_TypesInhab_good_sum
import Theorems.hex_a5.hex_31.Thm_Formalism_CyclotomicNorms_Sqf_coeff_monicOf_lt
import Theorems.hex_90.hex_27.Thm_Formalism_CyclotomicNorms_Sqf_monicOf_coeffs
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.TypesInhab
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.MemN.TypesInhab
theorem _root_.solution (T : NTypes A) (hs : ∀ k f, f.Monic ∧ f.natDegree = R.r ∧ f.coeff 0 ≠ 0 → T.eSer k f ≠ 0) :
    T.e0 ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g N)) ∧
      ∀ f : ∀ k, N.PlG k → (ZMod (H.g k))[X], (∀ k v, (f k v).Monic ∧ (f k v).natDegree = R.r ∧ (f k v).coeff 0 ≠ 0) →
        ∃ t : MonoidAlgebra ℂ (G0g N), t ≠ 0 ∧ (T.goodTuple f → T.e0 * t = t) ∧ (¬ T.goodTuple f → T.e0 * t = 0) := by
  haveI : ∀ k, NeZero (H.g k) := fun k => ⟨(H.g_prime k).ne_zero⟩
  haveI : ∀ k, Fact (H.g k).Prime := fun k => ⟨H.g_prime k⟩
  obtain ⟨hc, hm⟩ := good_sum (I := Σ k : Fin 2, N.PlG k) (P := fun kv => Fin R.r → ZMod (H.g kv.1))
    (fun kv p => T.eSer kv.1 (Formalism.CyclotomicNorms.monicOf p))
    (fun a => T.goodTuple (fun k v => Formalism.CyclotomicNorms.monicOf (a ⟨k, v⟩))) T.e0 (fun g => rfl)
    (fun _ _ => T.eSer_idem _ _) (fun _ _ => T.eSer_central _ _)
    (fun _ p q hpq => T.eSer_orth _ _ _ fun h => hpq (funext fun i => by
      rw [← Formalism.CyclotomicNorms.Sqf.coeff_monicOf_lt p i, h, Formalism.CyclotomicNorms.Sqf.coeff_monicOf_lt]))
  refine ⟨hc, fun f hf => ?_⟩
  let a : ∀ kv : (Σ k : Fin 2, N.PlG k), Fin R.r → ZMod (H.g kv.1) := fun kv i => (f kv.1 kv.2).coeff i
  have ha : ∀ kv, Formalism.CyclotomicNorms.monicOf (a kv) = f kv.1 kv.2 := fun kv =>
    Formalism.CyclotomicNorms.Sqf.monicOf_coeffs _ (hf _ _).1 (hf _ _).2.1
  have ha' : (fun k v => Formalism.CyclotomicNorms.monicOf (a ⟨k, v⟩)) = f := by
    funext k v
    exact ha ⟨k, v⟩
  have := hm a
  rw [ha'] at this
  refine ⟨_, ten_ne_zero fun kv => ?_, fun h => this.trans (if_pos h), fun h => this.trans (if_neg h)⟩
  rw [ha]
  exact hs _ _ (hf _ _)
end GlobalTheory.MemN.TypesInhab
