-- Prove2me | solution 1 for GlobalTheory.DualWeyl.mem_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:51:13.894975+00:00
-- url     : https://prove2.me/submissions/9a7d937c-c8f2-4db3-88e9-68f2922eee7a

import Mathlib
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPNabStdOfIsBasisAt
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Theorems.hex_1d.hex_5b.Thm_GlobalTheory_DualWeyl_baseChange_mem_stdLat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain MeasureTheory
open Formalism.GradedWeylDivisibility (dualWeyl rowAct initMinor lpMinor hw shapeDeg colW initW nuNext ssIdx)
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DualWeyl
variable {N : ℕ}
open Formalism.L2.DIV (colLat IsBasisAt toK gLat)
open Formalism.HermitianLatticesTheory (localization₂)
variable {K : Type} [Field K] [NumberField K] {la : Fin N → ℕ}
namespace GlobalTheory.DualWeyl
theorem _root_.solution {f : nabla la K} :
    f ∈ stdLat la K ↔ ∃ g : nabla la (𝓞 K), baseChange la (algebraMap (𝓞 K) K) g = f :=
  ⟨fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, Subtype.ext h⟩, fun ⟨g, h⟩ => h ▸ baseChange_mem_stdLat g⟩
end GlobalTheory.DualWeyl
