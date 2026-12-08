-- Prove2me | solution 1 for P2M_GlobalTheory_CoreFrameLat_qB___e6bb05190a72
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:30:54.617429+00:00
-- url     : https://prove2.me/submissions/e8f009c5-0729-46ef-bca0-baf5d43bde4c

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_a9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthDecSumLatticeSelfDual
import Definitions.hex_c4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLocalModelSliceSourceLine
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RatMulVecSec
import Theorems.hex_5f.hex_73.Thm_GlobalTheory_CoreFrameLat_qB_iA_k
import Theorems.hex_f3.hex_ec.Thm_GlobalTheory_CoreFrameLat_qB_iB_k
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ee.hex_2f.Thm_P2M_GlobalTheory_SliceModel___eq_90525a3c5a97


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CoreFrameLat
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CoreFrameLat
theorem _root_.solution {p : GlobalTheory.LocMod.Place D k} {ρ : ℕ} {B : BesLev D ρ} {s : k} {n : Type} [Fintype n] [DecidableEq n]
    {FA : GlobalTheory.LocMod.Frame k B.A.rank n} {C : GlobalTheory.LocMod.Frame k B.V₀.rank (n ⊕ Unit)} (h : p.IsCoreFrame B s FA C) :
    B.o.qB.map (GlobalTheory.SliceModel.prH p) * C.β =
      fromCols 0 (Matrix.of fun i (_ : Unit) => s * GlobalTheory.SliceModel.prH p (B.ζ i)) := by
  rw [GlobalTheory.SliceModel.β_eq h, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, qB_iA_k, qB_iB_k, Matrix.one_mul,
    Matrix.zero_mul, zero_add]
end GlobalTheory.CoreFrameLat
