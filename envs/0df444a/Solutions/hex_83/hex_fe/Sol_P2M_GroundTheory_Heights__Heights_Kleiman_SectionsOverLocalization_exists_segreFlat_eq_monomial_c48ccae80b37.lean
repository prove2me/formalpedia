-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_segreFlat_eq_monomial_c48ccae80b37
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:58:31.188133+00:00
-- url     : https://prove2.me/submissions/9951462d-47c8-45e5-aa58-a1a71933785a

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
import Theorems.hex_fa.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreFlat_segreIncl_89f60a812371
import Theorems.hex_61.hex_09.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreIncl_36d12b33ef26
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
variable (R : Type*) [CommRing R]
variable {ι R}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (m₀ : ℕ) : ∀ (m : K → ℕ) (e : (Σ k, ι k) →₀ ℕ),
    Finsupp.weight (blockWeight ι) e = m + (fun _ => m₀) →
    ∃ g : MRing (segreIdx ι) R,
      IsWeightedHomogeneous (blockWeight (segreIdx ι)) g (Sum.elim (fun _ => m₀) m) ∧
      segreFlat ι R g = monomial e 1 := by
  induction m₀ with
  | zero =>
    intro m e he
    refine ⟨segreIncl ι R (monomial e 1), isWeightedHomogeneous_segreIncl ?_,
      segreFlat_segreIncl _⟩
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [he]; funext k; simp)
  | succ m₀ ih =>
    intro m e he
    classical
    have hk : ∀ k, ∃ i, e ⟨k, i⟩ ≠ 0 := by
      intro k
      have h1 : Finsupp.weight (blockWeight ι) e k ≠ 0 := by rw [he]; simp
      rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply] at h1
      obtain ⟨⟨k', i⟩, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      simp only [Pi.smul_apply, blockWeight, Pi.single_apply, smul_eq_mul] at hne
      split_ifs at hne with hkk
      · subst hkk
        exact ⟨i, by simpa using hne⟩
      · simp at hne
    choose c hc using hk
    set s : (Σ k, ι k) →₀ ℕ := ∑ k, Finsupp.single ⟨k, c k⟩ 1 with hs
    have hse : s ≤ e := by
      intro v
      obtain ⟨k', i⟩ := v
      rw [hs, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single k']
      · rw [Finsupp.single_apply]
        split_ifs with h
        · rw [← h]
          exact Nat.one_le_iff_ne_zero.mpr (hc k')
        · exact Nat.zero_le _
      · intro k _ hk
        rw [Finsupp.single_apply, if_neg]
        intro h
        exact hk (congrArg Sigma.fst h)
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hws : Finsupp.weight (blockWeight ι) s = fun _ => 1 := by
      funext k'
      rw [hs, map_sum, Finset.sum_apply]
      simp [Finsupp.weight_single, blockWeight, Pi.single_apply]
    have he' : Finsupp.weight (blockWeight ι) (e - s) = m + fun _ => m₀ := by
      have h2 := congrArg (Finsupp.weight (blockWeight ι)) (tsub_add_cancel_of_le hse)
      rw [map_add, he, hws] at h2
      funext k
      have := congrFun h2 k
      simp only [Pi.add_apply] at this ⊢
      omega
    obtain ⟨g, hg, hge⟩ := ih m (e - s) he'
    refine ⟨segreY c * g, ?_, ?_⟩
    · have hd : Sum.elim (fun _ => m₀ + 1) m =
          blockWeight (segreIdx ι) ⟨Sum.inl (), c⟩ + Sum.elim (fun _ => m₀) m := by
        funext j
        rcases j with _ | k <;> simp [blockWeight, add_comm]
      rw [hd]
      exact (isWeightedHomogeneous_X R (blockWeight (segreIdx ι)) _).mul hg
    · have hX : segreFlat ι R (segreY c) = monomial s 1 := by
        rw [segreY, segreFlat, aeval_X, hs, monomial_sum_one]
        rfl
      rw [map_mul, hge, hX, monomial_mul, one_mul, add_tsub_cancel_of_le hse]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
