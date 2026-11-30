-- Prove2me | solution 1 for GlobalTheory.LKCount.MassChange.card_stab_dq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:46:16.229977+00:00
-- url     : https://prove2.me/submissions/5c6baee7-769d-4364-bcd2-c0908f3bad6a

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
import Definitions.hex_a6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreFiniteCard
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurable
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_31.hex_28.Thm_Formalism_L2_SG_Pf_StabilizerMassQuotient_card_stab_of_orbitRel
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LKCount GlobalTheory.LKCount.MassChange
open Formalism.L2.SG.Pf.StabilizerMassQuotient
variable {H : Type} [Group H]
namespace GlobalTheory.LKCount.MassChange
theorem _root_.solution (A C : Subgroup H) (q : DoubleCoset.Quotient (A : Set H) (C : Set H)) :
    Nat.card (MulAction.stabilizer A (dqEquiv A C q).out) =
      Nat.card (A ⊓ C.map (MulAut.conj (Quotient.out q)).toMonoidHom : Subgroup H) := by
  have e : dqEquiv A C q = Quotient.mk _ ((Quotient.out q : H) : H ⧸ C) := by
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  rw [e, card_stab_of_orbitRel (Quotient.mk_out (s := MulAction.orbitRel A (H ⧸ C)) _),
    Nat.card_congr (stabEquivInf A C _)]
end GlobalTheory.LKCount.MassChange
