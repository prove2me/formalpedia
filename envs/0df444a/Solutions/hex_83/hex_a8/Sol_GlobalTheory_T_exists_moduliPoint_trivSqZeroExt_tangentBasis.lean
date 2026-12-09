-- Prove2me | solution 1 for GlobalTheory.T.exists_moduliPoint_trivSqZeroExt_tangentBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:37:48.817109+00:00
-- url     : https://prove2.me/submissions/6bfb6637-2973-4e4a-9d7f-f9927bee07ed

import Mathlib
import Definitions.hex_47.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModuliPointTrivSqZeroExtTangentBasis
import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModuliPointTrivSqZeroExtTangentBasisStatement
import Theorems.hex_df.hex_de.Thm_GlobalTheory_TanBasis_exists_point_tanBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K : Type) [Field K] [Algebra c.F K] (y : FrPt Xo c K) (ι : Type) [Fintype ι], Fintype.card ι = Dw.dim → ∃ X : Sp (TrivSqZeroExt K (ι → K)) ⟶ Xo.X, X ≫ Xo.s = sOf c _ ∧ spMap (TrivSqZeroExt.fstHom c.F K (ι → K)).toRingHom ≫ X = y.x ∧ Function.Injective (fun M : ι → K => spMap (GlobalTheory.FlagTan.dir c M).toRingHom ≫ X) := by
  first | exact @GlobalTheory.TanBasis.exists_point_tanBasis | exact GlobalTheory.TanBasis.exists_point_tanBasis | (intros; apply GlobalTheory.TanBasis.exists_point_tanBasis <;> assumption)
end _root_.GlobalTheory.T
