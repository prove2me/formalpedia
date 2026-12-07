-- Prove2me | solution 1 for GlobalTheory.StdFrameExist.exists_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:13:54.009325+00:00
-- url     : https://prove2.me/submissions/bea771c7-eea5-46ba-863c-ef6403fee65c

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_7f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevels
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesStdMatched
import Theorems.hex_6a.hex_11.Thm_GlobalTheory_StdFrameExist_stdFrame_rowPsi
import Theorems.hex_43.hex_26.Thm_Formalism_IndefR_Seed_FrmP_isSDFrame_std
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_57.hex_64.Thm_GlobalTheory_AdelicOrthFrame_exists_orthonormal_baseFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open GlobalTheory GlobalTheory.StdFrameExist
variable {D : D7}
variable {V : HSp D} {γ : GL (Fin V.rank) (Lev.EAf D)}
namespace GlobalTheory.StdFrameExist
theorem _root_.solution (hF : D.host.F = maximalRealSubfield D.host.E) (V : HSp D) (hV : Seed.FrmC.StdLat V) (n : ℕ)
    (hn : V.rank = n) : ∃ P : principalLevelFrame.RowPsi V n, StdFrame hF P := by
  subst hn
  obtain ⟨c, hB⟩ := Seed.FrmP.isSDFrame_std V hV 1
  obtain ⟨u, hu⟩ := GlobalTheory.AdelicOrthFrame.exists_orthonormal_baseFrame V 1 _ _ hB
  rw [one_mul] at hu
  refine ⟨rowPsi V (intGL D.host.F D.host.E V.rank u) hu, stdFrame_rowPsi hF hV hu (fun i j => (u.1 i j).2) ?_⟩
  rw [← map_inv]
  exact fun i j => ((u⁻¹).1 i j).2
end GlobalTheory.StdFrameExist
