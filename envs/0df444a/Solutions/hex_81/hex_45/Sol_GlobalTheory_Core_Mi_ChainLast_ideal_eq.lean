-- Prove2me | solution 1 for GlobalTheory.Core.Mi.ChainLast.ideal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:28:09.428068+00:00
-- url     : https://prove2.me/submissions/6d4c278f-7c74-4e6c-bf3c-04e860cbfd1e

import Mathlib
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_9c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMemLatOIff
import Definitions.hex_a2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeRationalLineTraceFractionalIdealStatement
import Definitions.hex_13.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionPropertiesAtPlaceStatement
import Definitions.hex_76.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualIsotropicLineMemCompletionIffStatement
import Definitions.hex_55.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineVectorPairingMemInverseIdealCompletionStatement
import Definitions.hex_f3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianPairingOntoInverseIdealAtPlaceStatement
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_70.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastWittLineOfBesselJacobiLatticesGood
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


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
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.ChainLast
variable {D : D7}
namespace GlobalTheory.Core.Mi.ChainLast
theorem _root_.solution (𝔟 𝔷 : FI D) (h𝔟0 : 𝔟 ≠ 0) (h𝔷0 : 𝔷 ≠ 0) :
    𝔟 * (D.host.AA : FI D) * 𝔷⁻¹ *
      (FractionalIdeal.spanSingleton _ D.host.xi0 * ((D.host.AAbar : FI D) * 𝔟⁻¹) * 𝔷) = GlobalTheory.SeeSaw.dI D := by
  calc 𝔟 * (D.host.AA : FI D) * 𝔷⁻¹ *
        (FractionalIdeal.spanSingleton _ D.host.xi0 * ((D.host.AAbar : FI D) * 𝔟⁻¹) * 𝔷)
      = FractionalIdeal.spanSingleton _ D.host.xi0 * (D.host.AA : FI D) * (D.host.AAbar : FI D) * (𝔟 * 𝔟⁻¹) *
          (𝔷 * 𝔷⁻¹) := by ring
    _ = GlobalTheory.SeeSaw.dI D := by rw [mul_inv_cancel₀ h𝔟0, mul_inv_cancel₀ h𝔷0, mul_one, mul_one]; rfl
end GlobalTheory.Core.Mi.ChainLast
