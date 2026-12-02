-- Prove2me | solution 2 for Formalism.L2.DIV.du_tl_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:18:52.931705+00:00
-- url     : https://prove2.me/submissions/e1508f50-d582-49eb-b034-9983a6525d93

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_8f.hex_a6.Thm_Formalism_L2_DIV_du_tl_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (ψ : F →+* K) (φ : E →+* F) (L : Submodule (𝓞 E) (Fin n → E)) :
    du_tl ψ (du_tl φ L) = du_tl (ψ.comp φ) L := by
  unfold du_tl
  rw [← du_tl, du_tl_span, Set.image_image]
  rfl
end Formalism.L2.DIV
