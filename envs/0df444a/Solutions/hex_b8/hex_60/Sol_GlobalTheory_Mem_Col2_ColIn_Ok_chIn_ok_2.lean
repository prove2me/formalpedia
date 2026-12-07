-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.ColIn.Ok.chIn_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:47:33.987689+00:00
-- url     : https://prove2.me/submissions/ce5d3ceb-de56-4211-ae19-eb4db2c64ef5

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsAtFiniteNonempty
import Definitions.hex_2b.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepAtZeroFree
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_96.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnChainsSatisfyConditions
import Theorems.hex_61.hex_b9.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_xi_unitary
import Theorems.hex_1b.hex_cb.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_stp_ok
import Theorems.hex_5e.hex_4a.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_stp_zero_free
import Theorems.hex_b1.hex_66.Thm_Formalism_L2_Col_posStar_of_ok
import Theorems.hex_85.hex_bd.Thm_Formalism_L2_DIV_CSD_DGam_pos
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_Mem_Col2_N_mem_gamRanks
import Theorems.hex_01.hex_4b.Thm_GlobalTheory_Mem_Col2_norm_rhoAt
import Theorems.hex_2f.hex_3d.Thm_GlobalTheory_Mem_Col2_stepY_dvd
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_40.hex_24.Thm_P2M_GlobalTheory_Mem_Col2_norm_rhoAt__3601c36e484a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Col2.TC
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.Mem.Col2.TC
namespace _root_.GlobalTheory.Mem.Col2.ColIn.Ok
theorem _root_.solution (h : I.Ok) (u : B.Word) (a : I.ι) : (I.chIn u a).Ok where
  step i := h.stp_ok u a i
  rho_norm i _ c := by
    show ‖((rhoAt I.SQ I.C (I.xi a) i _ : ℂˣ) : ℂ)‖ = 1
    exact norm_rhoAt I.SQ I.C (h.xi_unitary a) i _
  rho'_norm i _ c := by
    show ‖((rhoAt' I.SQ I.C (I.xi a) i _ : ℂˣ) : ℂ)‖ = 1
    exact norm_rhoAt' I.SQ I.C (h.xi_unitary a) i _
  DG_pos := DGam_pos (posStar_of_ok (base_fields_primes_ok B X).1) B.R
  dvd_DG i hi c := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hf := h.stp_zero_free u a
      haveI : Subsingleton ((I.stp u a 0).Stab c) :=
        ⟨fun x y => Subtype.ext ((hf c.1 x.1 _ x.2).trans (hf c.1 y.1 _ y.2).symm)⟩
      rw [Nat.card_unique]
      exact one_dvd _
    · exact stepY_dvd _ _ _ _ ((I.Tp a).pref u i) (base_fields_primes_ok B X).1 B.R (N_mem_gamRanks B.R hpos hi) c.1 ((I.stp u a i).rep c)
end _root_.GlobalTheory.Mem.Col2.ColIn.Ok
end GlobalTheory.Mem.Col2.TC
