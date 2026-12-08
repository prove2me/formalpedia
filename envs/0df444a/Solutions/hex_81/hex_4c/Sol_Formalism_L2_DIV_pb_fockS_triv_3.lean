-- Prove2me | solution 3 for Formalism.L2.DIV.pb_fockS_triv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:06.012158+00:00
-- url     : https://prove2.me/submissions/f1a484e2-681e-4d3d-afa5-5f73db25f226

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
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
variable {K : Type} [Field K]
theorem solution {σ : Type} (f g : MvPolynomial σ K) :
    @fockS K _ starRingOfComm σ f g = fockB f g := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fockS; try unfold starRingOfComm; try unfold fockB; first | rfl | ring | abel | norm_num | simp_all | grind)
