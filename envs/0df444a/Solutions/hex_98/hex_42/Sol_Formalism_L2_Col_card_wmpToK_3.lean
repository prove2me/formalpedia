-- Prove2me | solution 3 for Formalism.L2.Col.card_wmpToK
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:37:11.459655+00:00
-- url     : https://prove2.me/submissions/3639d12c-4ae3-4613-85f4-1e08406f03aa

import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_85.hex_2d.Def_Lemmata_GeneralBFactRightMore_Imports
import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {P : HeightOneSpectrum (𝓞 E)} {V : Type} [AddCommGroup V] [Module (𝓞 E) V] [Module (𝓞 E ⧸ P.asIdeal) V]
    [IsScalarTower (𝓞 E) (𝓞 E ⧸ P.asIdeal) V]
theorem solution (p : Submodule (𝓞 E) V) : Nat.card (wmpToK P p) = Nat.card p := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Nat.card; try unfold wmpToK; first | rfl | omega | ring | norm_num | simp_all | grind)
