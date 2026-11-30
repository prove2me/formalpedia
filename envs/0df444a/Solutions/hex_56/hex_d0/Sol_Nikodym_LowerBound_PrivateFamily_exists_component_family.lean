-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.exists_component_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:03:48.653342+00:00
-- url     : https://prove2.me/submissions/661a6745-49fb-4994-954e-d76bf71c5594

import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_f3.hex_2f.Def_Nikodym_LowerBound_Arithmetic_WeightedSelection
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
import Theorems.hex_48.hex_38.Thm_Nikodym_LowerBound_PrivateFamily_exists_component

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
      J.IsPrime ∧ quotDim J + 1 = quotDim I ∧ 0 < degree J ∧ 0 < #s ∧
      (∀ e : s, J ≤ (P.restrict s).lineIdeal (K := K) e) ∧
      Fintype.card E * degree J ≤ #s * (T * degree I) := by
  obtain ⟨J, s, hJ, hdim, hdeg, hs, hle, hcard⟩ := P.exists_component H hI hk hIP hgI hgT hg
  exact ⟨J, s, hJ, hdim, hdeg, card_pos.mpr hs, fun e ↦ hle e e.2, hcard⟩
end Nikodym.LowerBound.PrivateFamily
