-- Prove2me | solution 1 for Nikodym.LowerBound.degree_eq_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:13:19.496789+00:00
-- url     : https://prove2.me/submissions/13c72872-a9cc-4210-867b-f058c1bd173c

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution {F : MvPolynomial σ K} {t : ℕ} (hF : F.IsHomogeneous t)
    {d : σ →₀ ℕ} (hd : d ∈ F.support) : d.degree = t := by
  rw [Finsupp.degree_eq_weight_one]
  exact hF (mem_support_iff.mp hd)
end Nikodym.LowerBound
