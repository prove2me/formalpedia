-- Prove2me | solution 1 for Formalism.L2.SG.SplitPrimeNormLemmas.IntG.coprime_gi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:41:05.023846+00:00
-- url     : https://prove2.me/submissions/42923f8b-9dbb-4bc4-91b0-1a501182204c

import Mathlib
import Definitions.hex_36.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresSplit
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Theorems.hex_58.hex_a7.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_IntG_not_dvd_absNorm_different
import Theorems.hex_86.hex_01.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_SplitG_ef_one_of_split
import Theorems.hex_e6.hex_09.Thm_ReciprocityTheory_ChartRestriction_N2_ncard_places_eq_finrank_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.SplitPrimeNormLemmas.IntG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.SplitPrimeNormLemmas.IntG
theorem _root_.solution (i : Fin 2) : Nat.Coprime (Ideal.absNorm (differentIdeal ℤ (𝓞 D.host.F))) (D.host.g i) := by
  have hall := (ReciprocityTheory.ChartRestriction.N2.ncard_places_eq_finrank_iff D.host.E _ (D.host.g_prime i)).mp (D.nd.g_split i)
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (D.host.g_prime i)).2 ?_)
  refine not_dvd_absNorm_different D.host.F _ (D.host.g_prime i) fun P hPp hPb hpP => ?_
  exact (SplitG.ef_one_of_split D.host.F D.host.E _ hall P hPp hPb hpP).1
end Formalism.L2.SG.SplitPrimeNormLemmas.IntG
