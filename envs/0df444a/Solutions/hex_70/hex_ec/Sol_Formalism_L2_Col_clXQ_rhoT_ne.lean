-- Prove2me | solution 1 for Formalism.L2.Col.clXQ_rhoT_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:52.439733+00:00
-- url     : https://prove2.me/submissions/e07783ef-c134-46ad-92e0-6f3de8d63d65

import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Theorems.hex_eb.hex_eb.Thm_Formalism_L2_Col_clX_unitV_ne
import Theorems.hex_d2.hex_fd.Thm_Formalism_L2_Ker_intAt_det
import Theorems.hex_32.hex_b7.Thm_Formalism_L2_Ker_intAt_det_inv
import Theorems.hex_7a.hex_a4.Thm_Formalism_L2_Ker_isUnit_reduction_of_integralAt_inv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution (i : ℕ) (w : rowSG Pr sel mu) {n : ℕ} {c : Sp X.E n ≃ₗ[X.E] Sp X.E n} (hc : c ∈ GLint X.E n w.1) :
    rhoT Ch sel mu i w ((LinearEquiv.det c : X.Eˣ) : X.E) ≠ 0 := by
  unfold rhoT
  exact clX_unitV_ne _ (isUnit_reduction_of_integralAt_inv (intAt_det c hc) (intAt_det_inv c hc) (Units.ne_zero _))
end Formalism.L2.Col
