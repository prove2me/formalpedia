-- Prove2me | solution 1 for GlobalTheory.TwLat.Unimod.invT_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:28:57.761466+00:00
-- url     : https://prove2.me/submissions/619e731b-44d4-4819-aba0-ad456992cf9b

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_4d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormIntegralIffLatticeUnimodular
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat
open Formalism.UG
open GlobalTheory.TwLat.Unimod
namespace GlobalTheory.TwLat.Unimod
theorem _root_.solution {a : ℕ} {R : Type} [CommRing R] (x : GL (Fin a) R) : invT a R (invT a R x) = x := by
  apply Units.ext
  change ((invT a R x)⁻¹).valᵀ = x.val
  rw [← map_inv]
  change (((x⁻¹)⁻¹).valᵀ)ᵀ = x.val
  rw [inv_inv, Matrix.transpose_transpose]
end GlobalTheory.TwLat.Unimod
