-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.exists_component
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:11:20.333821+00:00
-- url     : https://prove2.me/submissions/f199c887-aee8-4a1c-8658-2e2c1237f0c5

import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_f3.hex_2f.Def_Nikodym_LowerBound_Arithmetic_WeightedSelection
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
import Theorems.hex_4b.hex_cc.Thm_Nikodym_LowerBound_PrivateFamily_sup_span_ne_top
import Theorems.hex_3a.hex_e8.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_isPrime
import Theorems.hex_43.hex_ae.Thm_Nikodym_LowerBound_exists_weighted_index
import Theorems.hex_8a.hex_5b.Thm_Nikodym_LowerBound_lineIdeal_isPrime


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
open Nikodym.LowerBound.PrivateFamily
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] {E : Type*} [Fintype E] [Algebra F K] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (H : AlgebraInterface K d)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime) (hk : 2 ≤ quotDim I)
    (hIP : ∀ e, I ≤ P.lineIdeal (K := K) e) [Nonempty E]
    {g : MvPolynomial (Fin d) K} {T : ℕ} (hgI : g ∉ I) (hgT : g.totalDegree ≤ T)
    (hg : ∀ e, g ∈ P.lineIdeal (K := K) e) :
    ∃ (J : Ideal (MvPolynomial (Fin d) K)) (s : Finset E),
      J.IsPrime ∧ quotDim J + 1 = quotDim I ∧ 0 < degree J ∧
      s.Nonempty ∧ (∀ e ∈ s, J ≤ P.lineIdeal (K := K) e) ∧
      Fintype.card E * degree J ≤ #s * (T * degree I) := by
  classical
  obtain ⟨S, hSprime, -, hSdim, hSdeg, hSsum, hSmin⟩ :=
    H.proper_cut I hI hk g T hgI hgT (P.sup_span_ne_top hIP hg)
  -- assign each index a component contained in its line ideal
  have hchoice : ∀ e : E, ∃ J ∈ S, J ≤ P.lineIdeal (K := K) e := fun e ↦
    hSmin _ (P.lineIdeal_isPrime e)
      (sup_le (hIP e) ((Ideal.span_singleton_le_iff_mem _).mpr (hg e)))
  choose c hcS hcle using hchoice
  -- the assigned counts sum to the number of lines
  have hsum : ∑ J ∈ S, #{e | c e = J} = Fintype.card E := by
    rw [← card_univ, card_eq_sum_card_fiberwise (t := S) fun e _ ↦ hcS e]
  obtain ⟨J, hJS, hJpos, hJle⟩ := exists_weighted_index S (fun J ↦ #{e | c e = J})
    (fun J ↦ degree J) (T * degree I) (by rw [hsum]; exact Fintype.card_pos) hSdeg hSsum
  refine ⟨J, univ.filter fun e ↦ c e = J, hSprime J hJS, hSdim J hJS, hSdeg J hJS,
    card_pos.mp hJpos, fun e he ↦ ?_, ?_⟩
  · rw [← (mem_filter.mp he).2]
    exact hcle e
  · rw [hsum] at hJle
    exact hJle
end Nikodym.LowerBound.PrivateFamily
