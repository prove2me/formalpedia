-- Prove2me | solution 1 for GlobalTheory.T.centralizer_scalar_padic_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:28:14.615167+00:00
-- url     : https://prove2.me/submissions/9e33e270-d1cd-4b75-85e6-0a9406f15152

import Mathlib
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianOneByOneIsScalar
import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_2e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerScalarPadicBounded
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d8.hex_87.Thm_GlobalTheory_StabFin_sim_norm_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : Pair G) (r : ℕ) (z : Gr G r) (K : Subgroup (Gr G r)) (g : Gr G r), 0 < r → Subgroup.Commensurable K (KHT p G.m G.n r G.Fw) → ∀ w : P.cent, P.toQr r z w ∈ K.map (MulAut.conj g).toMonoidHom → ‖(((w : G.Cˣ × ℚˣ).2 : ℚ) : ℚ_[p])‖ ≤ 1 := by
  first | (exact @GlobalTheory.StabFin.sim_norm_le_one) | (exact GlobalTheory.StabFin.sim_norm_le_one) | (intros; apply GlobalTheory.StabFin.sim_norm_le_one  <;> assumption)
end _root_.GlobalTheory.T
