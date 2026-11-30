-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.gShift_rowGen_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:08:17.954309+00:00
-- url     : https://prove2.me/submissions/d06f31d9-e0eb-4ca6-bdaf-03a465fd7399

import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
import Theorems.hex_30.hex_f4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_gShift_mul
import Theorems.hex_9d.hex_10.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_gShift_pow
import Theorems.hex_5a.hex_d1.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_gShift_prod
import Theorems.hex_81.hex_4e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_gShift_algebraMap
import Theorems.hex_56.hex_98.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_gShift_gen
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {r : ℕ} (ht : Fin r → ℤ)
variable {ht}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (R : Type*) [CommRing R] {n : ℕ} (a b : Fin r)
    (d : Fin r × Fin n →₀ ℕ) (c : R) :
    GShift ht (rowGen R a b (monomial d c)) (Finsupp.weight (htW ht n) d) (ht a - ht b) := by
  unfold rowGen
  rw [aeval_monomial, Finsupp.weight_apply, ← zero_add (Finsupp.sum d _)]
  refine gShift_mul (gShift_algebraMap c _) ?_
  unfold Finsupp.prod Finsupp.sum
  exact gShift_prod _ _ _ _ fun v _ => gShift_pow (gShift_gen a b v) _
end Formalism.MainNotions.FormalGroupSystem.Pf
