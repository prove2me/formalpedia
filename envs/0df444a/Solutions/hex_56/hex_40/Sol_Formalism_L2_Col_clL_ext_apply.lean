-- Prove2me | solution 1 for Formalism.L2.Col.clL_ext_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:41.13723+00:00
-- url     : https://prove2.me/submissions/e201339e-f456-4dfb-a09d-d92aef9277bb

import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainLawExt
import Theorems.hex_43.hex_1f.Thm_Formalism_L2_Col_ciEquiv_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} (c : ℕ) (κ : Sp E n ≃ₗ[E] Sp E n) (v : Sp E (n + c)) :
    clL_ext c κ v = (ciExtM c (LinearMap.toMatrix' κ.toLinearMap)).mulVec v :=
  ciEquiv_apply _ _ _ _ v
end Formalism.L2.Col
