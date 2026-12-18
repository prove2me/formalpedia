-- Prove2me | solution 1 for GlobalTheory.T.norm_lambdaCharacter_normOne_idele_eq_p_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:37:18.306483+00:00
-- url     : https://prove2.me/submissions/b85a2d68-5cdb-476b-9d4b-e57ef88ed1fb

import Mathlib
import Definitions.hex_aa.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLambdaCharacterNormOneIdeleEqPPow
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLambdaCharacterNormOneIdeleEqPPowStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_6b.hex_99.Thm_GlobalTheory_TwV_Xc_lambdaCharacter_norm_eq_p_pow_of_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Sites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => S.Pos → ∀ j (hj : j < D.R.m), FillAt (hT := hT) (H := H) (X := X) std j hj → ∀ x ∈ U1 (sigD D), ‖TaylorLogMetric.lamC S.lam (S.muT (j + 1) x)‖ = ‖((D.what₂.places.resChar w : ℕ) : ℂ_[D.what₂.places.resChar w])‖ ^ (∑ v : (sysS H X std).Pl, (sysS H X std).vm v (j + 1) * ordA (A0 J) v x)) := by
  first | exact @GlobalTheory.TwV.Xc.lambdaCharacter_norm_eq_p_pow_of_pos | exact GlobalTheory.TwV.Xc.lambdaCharacter_norm_eq_p_pow_of_pos | (intros; apply GlobalTheory.TwV.Xc.lambdaCharacter_norm_eq_p_pow_of_pos <;> assumption)
end _root_.GlobalTheory.T
