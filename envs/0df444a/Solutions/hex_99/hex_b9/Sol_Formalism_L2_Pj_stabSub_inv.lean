-- Prove2me | solution 1 for Formalism.L2.Pj.stabSub_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:32:57.596293+00:00
-- url     : https://prove2.me/submissions/a422d104-6912-48ec-99c0-eace08087c5c

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
import Theorems.hex_13.hex_dc.Thm_Formalism_L2_Pj_stabSub_le
import Theorems.hex_c4.hex_9b.Thm_Formalism_L2_Pj_stabSub_hd
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {Λ : Type*} [CommRing Λ] {σ : Type*} [DecidableEq σ] (hd : (σ →₀ ℕ) → Λ →+ Λ)
variable {hd}
namespace Formalism.L2.Pj
theorem _root_.solution (hd0 : ∀ x, hd 0 x = x)
    (hdm : ∀ β x z, hd β (x * z) = ∑ q ∈ antidiagonal β, hd q.1 x * hd q.2 z) (M : Subring Λ) {u : Λ}
    (hu : IsUnit u) (hs : u ∈ stabSub hd0 hdm M) (hM : (↑hu.unit⁻¹ : Λ) ∈ M) :
    (↑hu.unit⁻¹ : Λ) ∈ stabSub hd0 hdm M := by
  set v : Λ := ↑hu.unit⁻¹ with hv
  let Bs : Subring Λ := Subring.closure ((stabSub hd0 hdm M : Set Λ) ∪ {v})
  have hsB : ∀ z ∈ stabSub hd0 hdm M, z ∈ Bs := fun z hz => Subring.subset_closure (Or.inl hz)
  have hvB : v ∈ Bs := Subring.subset_closure (Or.inr rfl)
  have hdv : ∀ β, hd β v ∈ Bs := by
    intro β
    induction hn : Finsupp.degree β using Nat.strong_induction_on generalizing β with
    | _ n ih =>
    by_cases hβ : β = 0
    · rw [hβ, hd0]; exact hvB
    have h := hdm β u v
    rw [hv, hu.mul_val_inv, hd_one' hd0 hdm β hβ, ← hv] at h
    have h0 : ((0 : σ →₀ ℕ), β) ∈ antidiagonal β := mem_antidiagonal.2 (zero_add β)
    rw [← add_sum_erase _ _ h0, hd0] at h
    have hS : ∑ q ∈ (antidiagonal β).erase (0, β), hd q.1 u * hd q.2 v ∈ Bs := by
      refine Bs.sum_mem fun q hq => Bs.mul_mem (hsB _ (stabSub_hd hd0 hdm M q.1 hs)) (ih _ ?_ q.2 rfl)
      have hq1 := mem_erase.1 hq
      have h12 : q.1 + q.2 = β := mem_antidiagonal.1 hq1.2
      have hne : q.1 ≠ 0 := fun h => hq1.1 (Prod.ext h (by rw [← h12, h, zero_add]))
      have : Finsupp.degree q.1 ≠ 0 := fun h => hne ((Finsupp.degree_eq_zero_iff _).1 h)
      rw [← hn, ← h12, map_add]; omega
    have e1 : v * u = 1 := hu.val_inv_mul
    have : hd β v = -(v * ∑ q ∈ (antidiagonal β).erase (0, β), hd q.1 u * hd q.2 v) := by
      linear_combination (-v) * h + (-(hd β v)) * e1
    rw [this]
    exact Bs.neg_mem (Bs.mul_mem hvB hS)
  have hBs : ∀ z ∈ Bs, ∀ β, hd β z ∈ Bs := by
    intro z hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact fun β => hsB _ (stabSub_hd hd0 hdm M β hx)
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact hdv
    | zero => exact fun β => by rw [map_zero]; exact Bs.zero_mem
    | one =>
      intro β
      by_cases hβ : β = 0
      · rw [hβ, hd0]; exact Bs.one_mem
      · rw [hd_one' hd0 hdm β hβ]; exact Bs.zero_mem
    | add x y _ _ hx hy => exact fun β => by rw [map_add]; exact Bs.add_mem (hx β) (hy β)
    | neg x _ hx => exact fun β => by rw [map_neg]; exact Bs.neg_mem (hx β)
    | mul x y _ _ hx hy =>
      intro β
      rw [hdm]
      exact Bs.sum_mem fun q _ => Bs.mul_mem (hx q.1) (hy q.2)
  have hBM : Bs ≤ M := (Subring.closure_le).2
    (Set.union_subset (fun z hz => stabSub_le hd0 hdm M hz) (Set.singleton_subset_iff.2 hM))
  intro l
  have : iterHd hd l v ∈ Bs := by
    induction l with
    | nil => exact hvB
    | cons β l ih => rw [iterHd_cons]; exact hBs _ ih β
  exact hBM this
end Formalism.L2.Pj
