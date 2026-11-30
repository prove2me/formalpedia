-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.tgt_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:18:02.955537+00:00
-- url     : https://prove2.me/submissions/693b7427-3623-4b68-b275-d793cd688268

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
import Theorems.hex_41.hex_b1.Thm_Formalism_L2_PairingIndexBounds_Ent_cN_ne
import Theorems.hex_28.hex_b1.Thm_Formalism_L2_PairingIndexBounds_Ent_rowAct_rowAct
import Theorems.hex_4d.hex_6f.Thm_Formalism_L2_PairingIndexBounds_Ent_rowAct_one
import Theorems.hex_5f.hex_bc.Thm_P2M_Formalism_L2_PairingIndexBounds_Ent_mem_deltaL__3087d4aecfd0
import Theorems.hex_91.hex_3c.Thm_Formalism_L2_PairingIndexBounds_Ent_tgt1
import Theorems.hex_f9.hex_27.Thm_Formalism_L2_PairingIndexBounds_Ent_tgt2
import Theorems.hex_0b.hex_17.Thm_Formalism_L2_PairingIndexBounds_Ent_tgt5
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
include hem hh
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (hFP : FockProd)
    (he : ∀ b i, e b i ∈ (weyl O n n le_rfl (ν b)).map (toK O K)) (he' : ∀ b i, e' b i ∈ (dualWeyl O n n (ν b)).map (toK O K))
    (hee : ∀ b i k, fockR (e b i) (e' b k) = if i = k then fockR (hw K le_rfl (ν b)) (hw K le_rfl (ν b)) else 0)
    (hsp : ∀ b, dualWeyl K n n (ν b) ≤ Submodule.span K (Set.range (e b))) (y : MvPolynomial τ Kc)
    (hy : y ∈ Submodule.span Kc {z | ∃ F : B → MvPolynomial (Fin n × Fin n) K, (∀ b, F b ∈ dualWeyl K n n (ν b)) ∧
      z = map (algebraMap K Kc) (∏ b, rename (em b) (F b))})
    (hp : ∀ Q : B → MvPolynomial (Fin n × Fin n) K, (∀ b, Q b ∈ (dualWeyl O n n (ν b)).map (toK O K)) →
      ∃ a ∈ M, fockR y (map (algebraMap K Kc) (∏ b, rename (em b) (rowAct K (h b).transpose (Q b)))) =
        a * ∏ b, cN Kc (ν b)) :
    y ∈ AddSubgroup.closure {z | ∃ a ∈ M, ∃ F : B → MvPolynomial (Fin n × Fin n) K,
      (∀ b, F b ∈ deltaL O K n (ν b) (h b)) ∧ z = a • map (algebraMap K Kc) (∏ b, rename (em b) (F b))} := by
  have : CharZero Kc := charZero_of_injective_algebraMap (algebraMap K Kc).injective
  have h2 : y ∈ Submodule.span Kc (Set.range fun i => map (algebraMap K Kc) (Ei em hi ι e i)) := by
    refine (Submodule.span_le.2 ?_) hy
    rintro _ ⟨F, hF, rfl⟩
    exact tgt2 _ _ (tgt1 em ν h hi hh ι e hsp F hF)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Kc).1 h2
  have hc : (∏ b, cN Kc (ν b)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => cN_ne Kc (ν b)
  have h6 : ∀ k, a k ∈ M := by
    intro k
    obtain ⟨a', ha', h7⟩ := hp (fun b => e' b (k b)) fun b => he' b (k b)
    have h5 := tgt5 (Kc := Kc) em hem ν h hi hh ι e e' hFP hee a k
    rw [ha] at h5
    have : a k = a' := mul_right_cancel₀ hc (h5.symm.trans h7)
    rw [this]; exact ha'
  rw [← ha]
  refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.subset_closure ?_
  refine ⟨a i, h6 i, fun b => rowAct K (hi b) (e b (i b)), fun b => ?_, ?_⟩
  · rw [mem_deltaL', rowAct_rowAct, hh b, rowAct_one]
    exact he b (i b)
  · unfold Ei
    rfl
end Formalism.L2.PairingIndexBounds.Ent
