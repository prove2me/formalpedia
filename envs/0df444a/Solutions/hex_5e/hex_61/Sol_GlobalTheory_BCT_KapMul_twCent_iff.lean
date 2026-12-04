-- Prove2me | solution 1 for GlobalTheory.BCT.KapMul.twCent_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:04:42.771578+00:00
-- url     : https://prove2.me/submissions/442e70a3-daaf-4d82-8f57-7a93fa6a92b7

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_cc.hex_08.Thm_GlobalTheory_BCT_KapMul_twCent_star
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
variable {R : Type} [CommRing R] {n a b : ℕ}
namespace GlobalTheory.BCT.KapMul
theorem _root_.solution (c : R →+* R) (hc : ∀ x, c (c x) = x) (δ : GL (Fin n) R)
    (hs : (δ * thetaGL n c δ).val.charpoly.Separable) :
    (∀ g, g ∈ twCent (thetaGL n c) δ ↔ NormOne c (δ * thetaGL n c δ) g.val) ∧
    ∀ f : R[X], aeval (δ * thetaGL n c δ).val f = 0 → aeval ((δ * thetaGL n c δ)⁻¹).val (f.map c) = 0 := by
  letI : StarRing R :=
    { star := c
      star_involutive := hc
      star_mul := fun x y => by rw [mul_comm y x |>.symm]; exact (map_mul c y x).trans (by rfl) |>.trans rfl
      star_add := map_add c }
  have e : c = starRingEnd R := RingHom.ext fun _ => rfl
  rw [e] at hs ⊢
  exact twCent_star δ hs
end GlobalTheory.BCT.KapMul
