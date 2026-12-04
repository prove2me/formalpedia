-- Prove2me | solution 1 for Formalism.L2.Col.reduction_det_eq_det_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:50:25.424333+00:00
-- url     : https://prove2.me/submissions/4b71b2e1-5122-40c4-af9f-b1967a9ef5ba

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_04.hex_0c.Thm_Formalism_L2_Col_redP_det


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
theorem _root_.solution {t : ℕ} (F : Fin t → Fin t → E) (h : ∀ s s', IntAt P (F s s')) :
    redP P (Matrix.of F).det = (Matrix.of fun s s' => redP P (F s s')).det := by
  rw [redP_det (Matrix.of F) fun s s' => h s s']
  rfl
end Formalism.L2.Col
