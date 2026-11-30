-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.gShift_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:56:55.964132+00:00
-- url     : https://prove2.me/submissions/5d75711e-1b5b-4e05-a18f-2b030bb4d4d9

import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
import Theorems.hex_30.hex_f4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_gShift_mul
import Theorems.hex_cf.hex_3f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_gShift_one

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
theorem _root_.solution {R : Type*} [CommRing R] {n : ℕ}
    {P : Polynomial (MvPolynomial (Fin r × Fin n) R)} {μ δ : ℤ}
    (hP : GShift ht P μ δ) (e : ℕ) : GShift ht (P ^ e) (e • μ) δ := by
  induction e with
  | zero =>
    rw [pow_zero, zero_smul]
    exact gShift_one δ
  | succ e ih =>
    rw [pow_succ, succ_nsmul]
    exact gShift_mul ih hP
end Formalism.MainNotions.FormalGroupSystem.Pf
