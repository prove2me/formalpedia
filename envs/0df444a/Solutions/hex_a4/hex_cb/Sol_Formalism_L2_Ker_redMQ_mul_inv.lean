-- Prove2me | solution 1 for Formalism.L2.Ker.redMQ_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T06:06:47.945873+00:00
-- url     : https://prove2.me/submissions/7aeb1259-0432-4e79-9be3-e044142ff29e

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_31.hex_ce.Thm_Formalism_L2_Ker_redV_map
import Theorems.hex_a6.hex_1b.Thm_Formalism_L2_Ker_redMQ_of
import Theorems.hex_eb.hex_86.Thm_Formalism_L2_Ker_glint_int
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
namespace Formalism.L2.Ker
theorem _root_.solution {n : ℕ} {f : Sp E n ≃ₗ[E] Sp E n} (hf : f ∈ GLint E n P) :
    redMQ P (f⁻¹ : Sp E n ≃ₗ[E] Sp E n).toLinearMap * redMQ P f.toLinearMap = 1 := by
  have hfi : (f⁻¹ : Sp E n ≃ₗ[E] Sp E n) ∈ GLint E n P := (GLint E n P).inv_mem hf
  have h1 : redMQ P (LinearMap.id : HomE E n n) = redMQ P (f⁻¹ : Sp E n ≃ₗ[E] Sp E n).toLinearMap * redMQ P f.toLinearMap := by
    refine redMQ_of P _ _ fun v hv => ?_
    have a1 : redV P (f v) = (redMQ P f.toLinearMap).mulVec (redV P v) := redV_map P f.toLinearMap (glint_int P hf) hv
    have a2 : redV P ((f⁻¹ : Sp E n ≃ₗ[E] Sp E n) (f v)) = (redMQ P (f⁻¹ : Sp E n ≃ₗ[E] Sp E n).toLinearMap).mulVec (redV P (f v)) :=
      redV_map P (f⁻¹ : Sp E n ≃ₗ[E] Sp E n).toLinearMap (glint_int P hfi) ((hf v).2 hv)
    rw [← Matrix.mulVec_mulVec, ← a1, ← a2]
    show redV P v = redV P (f.symm (f v))
    rw [LinearEquiv.symm_apply_apply]
  rw [← h1]
  refine redMQ_of P _ _ fun v _ => ?_
  rw [Matrix.one_mulVec]
  rfl
end Formalism.L2.Ker
