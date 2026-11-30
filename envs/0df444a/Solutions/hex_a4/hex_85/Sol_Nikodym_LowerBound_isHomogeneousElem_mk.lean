-- Prove2me | solution 1 for Nikodym.LowerBound.isHomogeneousElem_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:24:31.83486+00:00
-- url     : https://prove2.me/submissions/da061091-2e84-40cf-971f-0c42d8199614

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (J : Ideal (MvPolynomial (Fin n) K)) {G : MvPolynomial (Fin n) K}
    {e : ℕ} (hG : G.IsHomogeneous e) : IsHomogeneousElem J (Ideal.Quotient.mk J G) e :=
  ⟨G, hG, rfl⟩
end Nikodym.LowerBound
