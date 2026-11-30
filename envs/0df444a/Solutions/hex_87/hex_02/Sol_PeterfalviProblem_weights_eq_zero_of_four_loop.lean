-- Prove2me | solution 1 for PeterfalviProblem.weights_eq_zero_of_four_loop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:51:02.876265+00:00
-- url     : https://prove2.me/submissions/04f1547b-c67f-4aa3-8f08-a06031cb5a5a

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_e5.hex_71.Thm_PeterfalviProblem_false_of_four_loop

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {A B₁ B₂ B₃ X₁ Y₁ X₂ Y₂ X₃ Y₃ X₄ Y₄ : GaloisField p q}
    (h₁ : FrobFam data e A B₁ X₁ Y₁) (h₂ : FrobFam data e B₁ B₂ X₂ Y₂)
    (h₃ : FrobFam data e B₃ B₂ X₃ Y₃) (h₄ : FrobFam data e A B₃ X₄ Y₄)
    (hA0 : A ≠ 0) :
    X₁ + X₂ - X₃ - X₄ = 0 ∧ Y₁ + Y₂ - Y₃ - Y₄ = 0 := by
  by_contra hW
  exact false_of_four_loop data hp hqprime hq3 hqodd he hcube hexp h₁ h₂ h₃ h₄ hA0 hW
end PeterfalviProblem
