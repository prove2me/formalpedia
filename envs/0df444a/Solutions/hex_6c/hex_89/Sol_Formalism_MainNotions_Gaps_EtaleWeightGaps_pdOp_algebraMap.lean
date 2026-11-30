-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.pdOp_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:22:55.983632+00:00
-- url     : https://prove2.me/submissions/d3336ace-21ba-4580-b34d-8b0e26b68e3a

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_1b.hex_40.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Tay_der_apply
import Theorems.hex_8a.hex_ca.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Tay_pol_der
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (p : Idx D j N) (f : Pol X la N) :
    pdOp X la N p (algebraMap (Pol X la N) (Op X la N) f) =
      algebraMap (Pol X la N) (Op X la N) (MvPolynomial.pderiv p f) := by
  rw [pdOp, Tay.der_apply, tayOp, Tay.loc_dv]
  exact congrArg _ (DFunLike.congr_fun (Tay.pol_der (Idx D j N) (X.Ol la) p) f)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
