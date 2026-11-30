-- Prove2me | solution 1 for Formalism.L2.SG.SplitPrimeNormLemmas.IntG.mem_aaD_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:00:14.265025+00:00
-- url     : https://prove2.me/submissions/dc57e960-afee-43a6-b954-2b602738943d

import Mathlib
import Definitions.hex_36.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresSplit
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Theorems.hex_f9.hex_0f.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_IntG_natNorm_mem
import Theorems.hex_26.hex_cd.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_IntG_aaD_eq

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
theorem _root_.solution (a : Fin D.R.rS) :
    (((Ideal.absNorm (differentIdeal ℤ (𝓞 D.host.F)) ^ (D.R.rS - (a : ℕ)) : ℕ) : D.host.E)) ∈ (aaD D a)⁻¹ := by
  rw [aaD_eq, inv_inv]
  exact natNorm_mem _
end Formalism.L2.SG.SplitPrimeNormLemmas.IntG
