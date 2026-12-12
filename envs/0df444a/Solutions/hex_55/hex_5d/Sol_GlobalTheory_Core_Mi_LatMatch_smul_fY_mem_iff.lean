-- Prove2me | solution 1 for GlobalTheory.Core.Mi.LatMatch.smul_fY_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:41:28.548675+00:00
-- url     : https://prove2.me/submissions/5ef03942-1677-4721-9386-7228b1e143ff

import Mathlib
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GramEqOfInst
import Definitions.hex_0b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameCoordsMemSelfDualLatticeCoordsIff
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_62.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowLatticeSelfDualComponentsRescaledWordFrame
import Theorems.hex_ec.hex_1d.Thm_GlobalTheory_Core_Mi_LatMatch_hT_eX_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.LatMatch
variable {D : D7}
namespace GlobalTheory.Core.Mi.LatMatch
theorem _root_.solution (X : HidaSetting D) (i : Fin D.R.rS) (c : D.host.E) :
    c • X.fY i ∈ (VS D).L0 ↔ c ∈ (aaD D i)⁻¹ := by
  constructor
  · intro hc
    have := hT_eX_mem X i hc
    rwa [map_smul, smul_eq_mul, X.ef, if_pos rfl, mul_one] at this
  · intro hc
    rw [X.Lam_split]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, c, hc, rfl⟩)
end GlobalTheory.Core.Mi.LatMatch
