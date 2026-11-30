-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.coe_zSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:36:05.300801+00:00
-- url     : https://prove2.me/submissions/a47c0b12-f61e-4afd-8bf9-f3a79db4a515

import Definitions.hex_d5.hex_2a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SectionMonomialGenerators
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Theorems.hex_7a.hex_51.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_uV
import Theorems.hex_56.hex_17.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_psi_monomial
import Theorems.hex_4d.hex_54.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_psi_zPoly
import Theorems.hex_b3.hex_91.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_polynomial_eq_sum_monomials
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL w0 : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (ka : WeightFamilies.Wt D j) (al : Fin (WeightFamilies.dimY D j) → ℕ) (θ : B.Cusp j w0)
    (zc : (Idx D j N →₀ ℕ) →₀ B.Cusp j ka) (h : ∀ β, X.inc ka (zc β) = (SizeBoundsAlt.zPoly X w al θ).coeff β) :
    ((∑ β ∈ zc.support, jF X la N (MvPolynomial.monomial β 1) • uV X la N ka (zc β) : ↥(Vw X la N ka)) : Rp X la N) =
      secPow X la w al * emb X la N (X.inc w0 θ) := by
  rw [← psi_zPoly, SizeBoundsAlt.polynomial_eq_sum_monomials (inc := fun w => (X.inc w).toAddMonoidHom) zc h, map_sum,
    AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [psi_monomial, Submodule.coe_smul, coe_uV]
  rfl
end Formalism.MainNotions.Gaps.EtaleWeightGaps
