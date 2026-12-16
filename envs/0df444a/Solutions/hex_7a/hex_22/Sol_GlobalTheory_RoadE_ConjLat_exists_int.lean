-- Prove2me | solution 1 for GlobalTheory.RoadE.ConjLat.exists_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:01:04.716799+00:00
-- url     : https://prove2.me/submissions/aba49453-9425-47c5-b13c-67d6c7ba8d06

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeDecompositionOfIdeleApprox
import Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
import Theorems.hex_e7.hex_85.Thm_GlobalTheory_RoadE_ConjLat_mem_intA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HilbFam GlobalTheory.WpFam GlobalTheory.QFam ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane nonZeroDivisors Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.RoadE GlobalTheory.RoadE.ConjLat
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.RoadE.ConjLat
theorem _root_.solution {z : K} (hz : algebraMap K (Af K) z ∈ intA K) : ∃ r : 𝓞 K, algebraMap (𝓞 K) K r = z := by
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one K z fun v => ?_
  have := mem_intA.1 hz v
  rwa [FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at this
end GlobalTheory.RoadE.ConjLat
