-- Prove2me | solution 1 for GlobalTheory.TowerChain.tower_isChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:45.23042+00:00
-- url     : https://prove2.me/submissions/f16182d1-ef6e-42e0-adc6-a88f08c91b49

import Mathlib
import Definitions.hex_4f.hex_89.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TowerIsChain
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_fd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsAtAndSeedFacts
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpMulZero
import Definitions.hex_e1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupChars
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_9f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TowerIsChain
import Theorems.hex_80.hex_14.Thm_GlobalTheory_TowerChain_com_is
import Theorems.hex_d0.hex_0d.Thm_GlobalTheory_TowerChain_Q_eq_empty
import Theorems.hex_31.hex_f1.Thm_GlobalTheory_TowerChain_stages
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TowerChain
namespace GlobalTheory.TowerChain
theorem _root_.solution (D : D7) (W : GlobalTheory.Core.Rk.Tower D) (h : W.Is) : TowerIsChain W := by
  have hQ := Q_eq_empty D W h
  refine ⟨com_is D W h hQ, (stages D W h hQ).1, (stages D W h hQ).2, fun k hk => ⟨h.ωY k hk, ⟨W.xiR (), W.vac k, ?_⟩, h.ptY k hk, h.ItY k hk, h.ioY k (by omega)⟩, ⟨h.ωX, ⟨W.xiR (), W.vacX, ?_⟩, h.ptX, h.ItX, h.ioX⟩⟩
  · have := h.vY k hk; rw [hQ] at this; exact this
  · have := h.vX; rw [hQ] at this; exact this
end GlobalTheory.TowerChain
