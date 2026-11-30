-- Prove2me | solution 1 for Formalism.L2.SG.SplitPrimeNormLemmas.IntG.one_mem_aaD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:23:41.727814+00:00
-- url     : https://prove2.me/submissions/615f4ada-9d27-4db5-853a-34dfefa6981b

import Mathlib
import Definitions.hex_36.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresSplit
import Definitions.hex_2e.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SplitPrimeCounts_LsSetresInt
import Theorems.hex_3f.hex_26.Thm_Formalism_L2_SG_SplitPrimeNormLemmas_IntG_ddS_ne_zero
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
theorem _root_.solution (a : Fin D.R.rS) : (1 : D.host.E) ∈ aaD D a := by
  rw [aaD_eq, FractionalIdeal.mem_inv_iff (pow_ne_zero _ ddS_ne_zero)]
  intro y hy
  rw [one_mul]
  unfold ddS at hy
  rw [← FractionalIdeal.coeIdeal_pow, FractionalIdeal.mem_coeIdeal] at hy
  obtain ⟨y', -, rfl⟩ := hy
  rw [FractionalIdeal.mem_one_iff]
  exact ⟨y', rfl⟩
end Formalism.L2.SG.SplitPrimeNormLemmas.IntG
