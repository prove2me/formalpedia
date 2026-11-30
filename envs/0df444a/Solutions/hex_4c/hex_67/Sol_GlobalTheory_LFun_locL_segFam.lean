-- Prove2me | solution 1 for GlobalTheory.LFun.locL_segFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:01:29.466141+00:00
-- url     : https://prove2.me/submissions/97fb876a-ad17-4c9b-b3d1-eebcbc723d10

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Theorems.hex_21.hex_a7.Thm_GlobalTheory_LFun_eulerFac_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_LFun_npow_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
variable {K : Type} [Field K] [NumberField K]
variable {T : Set (HeightOneSpectrum (𝓞 K))} {c c' : Fam K} {s : ℂ}
namespace GlobalTheory.LFun
theorem _root_.solution (z : HeightOneSpectrum (𝓞 K) → ℂˣ) (t : ℕ) (w : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    locL (segFam z t) w s = ∏ i ∈ Finset.range t, locL (fun u => {z u}) w (s - ((t : ℂ) - 1) / 2 + i) := by
  rw [locL, segFam, seg, eulerFac_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [locL, eulerFac_singleton, Units.val_mul, coe_npowU, mul_assoc, ← npow_add]
  congr 4
  ring
end GlobalTheory.LFun
