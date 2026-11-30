-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.level1_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:31:35.878559+00:00
-- url     : https://prove2.me/submissions/aa6b3216-45a9-4e19-8539-ec4387c66c36

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_f9.hex_a9.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_succ
import Theorems.hex_b8.hex_c7.Thm_P2M_Formalism_WachCohomologyFacts_LaurentOrder___level1_a3a939df1234

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]
variable {ℓ : ℕ} (P : PsiData k ℓ) {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)
variable (hg : ∀ i j, Ord 1 (g i j - if i = j then 1 else 0))
include hg
omit hg
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (hℓ : 1 ≤ ℓ) {b : ℤ} (hd : (ℓ : ℤ) ∣ b - 1) {x : Fin n → LaurentSeries k}
    (hx : XS P b x) : XS P (b + 1) x :=
  fun j => ⟨ord_succ (hx j).1 (ψ_level1 P hℓ hd (hx j).1 (hx j).2), (hx j).2⟩
end Formalism.WachCohomologyFacts.LaurentOrder
