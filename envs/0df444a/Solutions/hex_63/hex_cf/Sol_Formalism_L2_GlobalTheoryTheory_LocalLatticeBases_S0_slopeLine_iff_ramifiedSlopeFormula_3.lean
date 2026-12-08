-- Prove2me | solution 3 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.slopeLine_iff_ramifiedSlopeFormula
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:19:43.372597+00:00
-- url     : https://prove2.me/submissions/0e64d7cf-ad65-4efb-8733-28c6954d1f01

import Definitions.hex_da.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeFormulaOfCharacterFinite
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_c6.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdmissibleStabilisersOfCompatibleForms
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_aa.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeLineRamifiedFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms Classical
variable {D : D7} {u : D.what₂.Word}
theorem solution : Formalism.MainNotions.product_first_zeroth_parts.SlopeLine D u ↔ RamifiedSlopeFormula D u := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Formalism.MainNotions.product_first_zeroth_parts.SlopeLine; try unfold RamifiedSlopeFormula; first | tauto | simp_all | grind | aesop)
