-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.ind_claim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:18:05.608781+00:00
-- url     : https://prove2.me/submissions/7f64fb20-9283-42fa-9917-1fc4587eb666

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_1c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsCoeffOfMemSpan
import Theorems.hex_d1.hex_94.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ind_hom_mem
import Theorems.hex_f1.hex_8d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ind_der_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open MvPolynomial
variable {k K L : Type*} [CommRing k] [Field K] [CommRing L] [Algebra k L] [Algebra K L]
  {n δ : ℕ} (y : Fin n → L) (θ : Fin δ → L) (J : ℕ → Submodule K L) (Δ : Fin n → Derivation k L L)
variable [CharZero K]
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hy : ∀ l l', Δ l (y l') = if l = l' then 1 else 0) (hθ : ∀ l i, Δ l (θ i) = 0)
    (hK : ∀ l (c : K), ∃ c' : K, Δ l (algebraMap K L c) = algebraMap K L c')
    (hJ : ∀ l a x, x ∈ J (a + 1) → Δ l x ∈ J a) (hanti : ∀ a, J (a + 1) ≤ J a)
    (hY : ∀ (m : Fin n →₀ ℕ) i, aeval y (monomial m (1 : K)) * θ i ∈ J m.degree)
    (hbase : ∀ c : Fin δ → K, ∑ i, c i • θ i ∈ J 1 → c = 0) (a : ℕ) :
    ∀ c : Fin δ → MvPolynomial (Fin n) K, (∀ i, ∀ m ∈ (c i).support, m.degree < a) →
      ∑ i, aeval y (c i) * θ i ∈ J a → c = 0 := by
  induction a with
  | zero =>
    intro c hc _
    funext i
    rw [Pi.zero_apply, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro m hm
    exact absurd (hc i m hm) (Nat.not_lt_zero _)
  | succ a ih =>
    intro c hc hmem
    rcases Nat.eq_zero_or_pos a with rfl | ha
    ·
      have hC : ∀ i, c i = C (coeff 0 (c i)) := by
        intro i
        ext m
        rw [coeff_C]
        split_ifs with h
        · rw [← h]
        · by_contra h'
          have := hc i m (MvPolynomial.mem_support_iff.mpr h')
          exact h ((Finsupp.degree_eq_zero_iff m).mp (by omega)).symm
      have h0 := hbase (fun i => coeff 0 (c i)) (by
        have e : ∑ i, aeval y (c i) * θ i = ∑ i, coeff 0 (c i) • θ i :=
          Finset.sum_congr rfl fun i _ => by
            conv_lhs => rw [hC i]
            rw [aeval_C, Algebra.smul_def]
        rw [← e]; exact hmem)
      funext i
      have h0i : coeff 0 (c i) = 0 := congrFun h0 i
      rw [hC i, h0i, map_zero]
      rfl
    ·
      have hlow : (fun i => c i - homogeneousComponent a (c i)) = 0 := by
        apply ih
        · intro i m hm
          rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_homogeneousComponent] at hm
          by_cases hd : m.degree = a
          · rw [if_pos hd, sub_self] at hm; exact absurd rfl hm
          · rw [if_neg hd, sub_zero] at hm
            have := hc i m (MvPolynomial.mem_support_iff.mpr hm)
            omega
        · have e : ∑ i, aeval y (c i - homogeneousComponent a (c i)) * θ i =
              ∑ i, aeval y (c i) * θ i - ∑ i, aeval y (homogeneousComponent a (c i)) * θ i := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by rw [map_sub, sub_mul]
          rw [e]
          exact Submodule.sub_mem _ (hanti a hmem)
            (Submodule.sum_mem _ fun i _ => ind_hom_mem y θ J hY (homogeneousComponent_isHomogeneous a (c i)) i)
      have hhom : ∀ i, (c i).IsHomogeneous a := by
        intro i
        have := congrFun hlow i
        rw [Pi.zero_apply, sub_eq_zero] at this
        rw [this]; exact homogeneousComponent_isHomogeneous a (c i)

      have hpd : ∀ l, (fun i => pderiv l (c i)) = 0 := by
        intro l
        apply ih
        · intro i m hm
          have hd : m.degree = a - 1 := by
            by_contra h
            exact (MvPolynomial.mem_support_iff.mp hm) ((hhom i).pderiv.coeff_eq_zero h)
          omega
        · have h1 := hJ l a _ hmem
          rw [map_sum] at h1
          have h2 : ∑ i, (Δ l (aeval y (c i) * θ i) - aeval y (pderiv l (c i)) * θ i) ∈ J a :=
            Submodule.sum_mem _ fun i _ => ind_der_mem y θ J Δ hy hθ hK hY (hhom i) l i
          rw [Finset.sum_sub_distrib] at h2
          have := Submodule.sub_mem _ h1 h2
          rwa [sub_sub_cancel] at this
      funext i
      have hE := (hhom i).sum_X_mul_pderiv
      have h0 : ∑ l, X l * pderiv l (c i) = 0 :=
        Finset.sum_eq_zero fun l _ => by rw [congrFun (hpd l) i, Pi.zero_apply, mul_zero]
      rw [h0] at hE
      rw [Pi.zero_apply]
      exact (smul_eq_zero.mp hE.symm).resolve_left (by omega)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
