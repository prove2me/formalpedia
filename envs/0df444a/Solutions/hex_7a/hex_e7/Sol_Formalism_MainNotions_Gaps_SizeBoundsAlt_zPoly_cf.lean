-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.zPoly_cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:51:22.969162+00:00
-- url     : https://prove2.me/submissions/1959dab9-6eb6-491f-9704-2a6f4493850a

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_fb.hex_d6.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Cf_lin
import Theorems.hex_b8.hex_5a.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_Cf_word
import Theorems.hex_bb.hex_bb.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_gp_mlat_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (X : PJ D B P j) {wL w0 : WeightFamilies.Wt D j} {N : ℕ} (w : Fin N → B.Cusp j wL)
    (hw : ∀ k, w k ∈ B.Mlat j wL) (al : Fin (WeightFamilies.dimY D j) → ℕ) (θ : B.Cusp j w0) (hθ : θ ∈ B.Mlat j w0) :
    ∃ z : ((Fin (WeightFamilies.dimY D j + 1) × Fin N) →₀ ℕ) →₀ B.Cusp j (wtIter wadd wL w0 (∑ i, al i)),
      (∀ β, X.inc _ (z β) = (zPoly X w al θ).coeff β) ∧ ∀ β, z β ∈ B.Mlat j _ := by
  have p0 : ∀ w : WeightFamilies.Wt D j, (0 : B.Cusp j w) ∈ B.Mlat j w := fun w => (B.Mlat j w).zero_mem
  have padd : ∀ (w : WeightFamilies.Wt D j) (x y : B.Cusp j w), x ∈ B.Mlat j w → y ∈ B.Mlat j w → x + y ∈ B.Mlat j w :=
    fun w x y hx hy => (B.Mlat j w).add_mem hx hy
  have pmul : ∀ (w w' : WeightFamilies.Wt D j) (F : B.Cusp j w) (F' : B.Cusp j w'), F ∈ B.Mlat j w → F' ∈ B.Mlat j w' →
      ∃ H : B.Cusp j (wadd w w'),
        (X.inc _).toAddMonoidHom H = (X.inc w).toAddMonoidHom F * (X.inc w').toAddMonoidHom F' ∧
          H ∈ B.Mlat j _ := fun w w' F F' hF hF' => gp_mlat_mul X w w' F F' hF hF'
  have hs : ∀ i : Fin (WeightFamilies.dimY D j), Cf (fun w => (X.inc w).toAddMonoidHom) (fun w F => F ∈ B.Mlat j w) wL
      (∑ k, MvPolynomial.X (i.succ, k) * MvPolynomial.C (X.inc wL (w k))) :=
    fun i => Cf_lin p0 padd (fun k => (i.succ, k)) w hw
  exact Cf_word p0 padd pmul _ hs θ hθ al
end Formalism.MainNotions.Gaps.SizeBoundsAlt
