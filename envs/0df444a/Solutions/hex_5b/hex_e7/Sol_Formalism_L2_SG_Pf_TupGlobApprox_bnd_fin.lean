-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupGlobApprox.bnd_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:55:04.796487+00:00
-- url     : https://prove2.me/submissions/9373bde5-378c-4468-b059-38717872c17a

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount
variable {Fp : Type*} [Field Fp] {K : Type*} [CommRing K] [Algebra Fp K] {I : Subring K}
namespace Formalism.L2.SG.Pf.TupGlobApprox
theorem _root_.solution (O : Subring Fp) (hI : ∀ s ∈ O, algebraMap Fp K s ∈ I) {ι : Type*} [Fintype ι] (f : ι → K)
    (h : ∀ i, ∃ s : Fp, s ≠ 0 ∧ s ∈ O ∧ algebraMap Fp K s * f i ∈ I) :
    ∃ s : Fp, s ≠ 0 ∧ s ∈ O ∧ ∀ i, algebraMap Fp K s * f i ∈ I := by
  classical
  choose s hs0 hsO hs using h
  refine ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ => hs0 i, O.prod_mem fun i _ => hsO i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), map_mul,
    mul_comm (algebraMap Fp K (s i)), mul_assoc]
  exact I.mul_mem (hI _ (O.prod_mem fun j _ => hsO j)) (hs i)
end Formalism.L2.SG.Pf.TupGlobApprox
