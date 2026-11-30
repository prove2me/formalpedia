-- Prove2me | solution 1 for Formalism.L2.DIV.pairingBInvariantK_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:24:00.949708+00:00
-- url     : https://prove2.me/submissions/caecb1ed-dff6-4082-87f7-8bdcb3e8524c

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Theorems.hex_2c.hex_87.Thm_Formalism_L2_DIV_pairP_trivial
import Theorems.hex_1d.hex_16.Thm_Formalism_L2_DIV_invTrK_coe
import Theorems.hex_c6.hex_dc.Thm_Formalism_L2_DIV_pairTransport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution : PairBInvK := by
  intro K _ ι _ n lam g F F'
  rw [← pairP_trivial, ← pairP_trivial]
  let _ : StarRing K := starRingOfComm
  rw [pairTransport K ι n lam (fun _ => 1) (invTrK g) g F F']
  have hG : (fun τ => ((invTrK g τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᴴ * (1 : Matrix (Fin n) (Fin n) K) *
      ((g τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) = fun _ => 1 := by
    funext τ
    have h1 : ((invTrK g τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᴴ =
        (((g τ)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
      rw [invTrK_coe]
      ext i j
      rfl
    rw [h1, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hG]
end Formalism.L2.DIV
