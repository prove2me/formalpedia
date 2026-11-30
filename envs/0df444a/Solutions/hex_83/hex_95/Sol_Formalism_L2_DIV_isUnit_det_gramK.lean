-- Prove2me | solution 1 for Formalism.L2.DIV.isUnit_det_gramK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:58:34.333419+00:00
-- url     : https://prove2.me/submissions/1a828d9f-3a81-4780-a4b1-8672b0ae2e54

import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (lam : ι → DomWeight n)
omit [NumberField E] [NumberField K] [Fintype ι]
namespace Formalism.L2.DIV
theorem _root_.solution (J : Matrix (Fin n) (Fin n) E) (hJ : IsUnit J.det) (τ : ι) : IsUnit (gramK emb J τ).det := by
  have : (gramK emb J τ).det = emb τ J.det := ((emb τ).map_det J).symm
  rw [this]
  exact hJ.map _
end Formalism.L2.DIV
