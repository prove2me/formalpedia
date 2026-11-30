-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.tgt1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:42:03.447593+00:00
-- url     : https://prove2.me/submissions/63e5e780-ddc8-4d25-887f-2810cdaffeee

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
import Theorems.hex_28.hex_b1.Thm_Formalism_L2_PairingIndexBounds_Ent_rowAct_rowAct
import Theorems.hex_4d.hex_6f.Thm_Formalism_L2_PairingIndexBounds_Ent_rowAct_one
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_68.hex_c0.Thm_Formalism_L2_PairingIndexBounds_Ent_prod_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G
variable {O K Kc : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  [CharZero K] [Field Kc] [Algebra K Kc]
  {B τ : Type} [Fintype B] [DecidableEq B] {n : ℕ} (em : B → Fin n × Fin n → τ)
  (hem : Function.Injective fun x : B × (Fin n × Fin n) => em x.1 x.2)
  (ν : B → Fin n → ℕ) (hν : ∀ b, Antitone (ν b))
  (h hi : B → Matrix (Fin n) (Fin n) K) (hh : ∀ b, hi b * h b = 1)
  (M : AddSubgroup Kc)
  (ι : B → Type) [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
  (e e' : ∀ b, ι b → MvPolynomial (Fin n × Fin n) K)
include hh
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (hsp : ∀ b, dualWeyl K n n (ν b) ≤ Submodule.span K (Set.range (e b)))
    (F : B → MvPolynomial (Fin n × Fin n) K) (hF : ∀ b, F b ∈ dualWeyl K n n (ν b)) :
    ∏ b, rename (em b) (F b) ∈ Submodule.span K (Set.range (Ei em hi ι e)) := by
  have hh' : ∀ b, h b * hi b = 1 := fun b => mul_eq_one_comm.1 (hh b)
  refine prod_span (R := K) (fun b => Set.range fun i : ι b => rename (em b) (rowAct K (hi b) (e b i))) _ ?_ _ ?_
  · intro f hf
    choose i hi' using hf
    refine Submodule.subset_span ⟨i, ?_⟩
    exact Finset.prod_congr rfl fun b _ => hi' b
  · intro b
    have h2 : rowAct K (h b) (F b) ∈ Submodule.span K (Set.range (e b)) :=
      hsp b (dualWeylRowStable K n n (ν b) (h b) (F b) (hF b))
    have h3 : F b = rowAct K (hi b) (rowAct K (h b) (F b)) := by rw [rowAct_rowAct, hh' b, rowAct_one]
    rw [h3]
    have h4 := Submodule.mem_map_of_mem (f := ((rename (em b) : MvPolynomial (Fin n × Fin n) K →ₐ[K] MvPolynomial τ K).comp
      (rowAct K (hi b))).toLinearMap) h2
    rw [Submodule.map_span, ← Set.range_comp] at h4
    exact h4
end Formalism.L2.PairingIndexBounds.Ent
