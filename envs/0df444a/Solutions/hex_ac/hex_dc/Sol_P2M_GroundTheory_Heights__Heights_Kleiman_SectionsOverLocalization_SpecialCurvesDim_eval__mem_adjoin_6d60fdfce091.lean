-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_eval__mem_adjoin_6d60fdfce091
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:47:05.336303+00:00
-- url     : https://prove2.me/submissions/db98048a-3785-4a98-b4d4-caae355be904

import Mathlib
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_08.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesDim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
omit [Algebra O Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
theorem _root_.solution [IsLocalRing O] {ι₀ L : Type} [Field L] [Algebra (IsLocalRing.ResidueField O) L] (s : ι₀ → L)
    (g : MvPolynomial ι₀ O) :
    eval₂ ((algebraMap (IsLocalRing.ResidueField O) L).comp (IsLocalRing.residue O)) s g ∈
      Algebra.adjoin (IsLocalRing.ResidueField O) (Set.range s) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact Subalgebra.algebraMap_mem _ _
  | add f g hf hg => rw [eval₂_add]; exact add_mem hf hg
  | mul_X f l hf => rw [eval₂_mul, eval₂_X]; exact mul_mem hf (Algebra.subset_adjoin ⟨l, rfl⟩)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
