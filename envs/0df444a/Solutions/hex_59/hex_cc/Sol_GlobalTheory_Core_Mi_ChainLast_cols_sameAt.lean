-- Prove2me | solution 1 for GlobalTheory.Core.Mi.ChainLast.cols_sameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:28:06.676042+00:00
-- url     : https://prove2.me/submissions/094edf77-9dad-4e69-baec-102223d2eb9e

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
import Theorems.hex_3e.hex_5a.Thm_GlobalTheory_Core_Mi_ChainLast_mem_idAt_of_idV
import Theorems.hex_1b.hex_f2.Thm_GlobalTheory_Core_Mi_ChainLast_colMul_jX
import Theorems.hex_ae.hex_40.Thm_P2M_GlobalTheory_Core_Mi_ChainLast_smul_colMul__e91659d75b2c
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c9.hex_a7.Thm_GlobalTheory_CuspCharLattice_host_AA_ne_zero
import Theorems.hex_f6.hex_2a.Thm_GlobalTheory_T_fractionalIdealCompletion_properties_at_place
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ}
    {LV : Lat B.V} {LV₀ : Lat B.V₀} {LW : Lat J.W} {LW₀ : Lat J.W₀} {v : GlobalTheory.FinPl.Pl D}
    (hG : GoodBF ψ B J LV LV₀ LW LW₀ v) (i : Fin ρ) {𝔢 𝔟 : FI D} (h𝔟0 : 𝔟 ≠ 0)
    (h𝔢 : ∀ a ∈ idAt D (· = v), a • ratV (col B.d i) ∈ latV B.V LV (· = v) ↔ a ∈ idV 𝔢 v)
    (h𝔟 : ∀ a ∈ idAt D (· = v), a • ratV (col J.d i) ∈ latV J.W LW (· = v) ↔ a ∈ idV 𝔟 v) :
    SameAt v 𝔢 (𝔟 * (D.host.AA : FI D)) := by
  intro a ha
  obtain ⟨-, h2, -, -, -, -, h7⟩ := GlobalTheory.T.fractionalIdealCompletion_properties_at_place D ψ hψ v
  have hAA : (D.host.AA : FI D) ≠ 0 := GlobalTheory.CuspCharLattice.host_AA_ne_zero _
  rw [← h𝔢 a ha, ← colMul_jX, hG.cols i a ha, h7]
  have e : 𝔟 * (D.host.AA : FI D) = 𝔟 * ((D.host.AA : FI D)⁻¹)⁻¹ := by rw [inv_inv]
  rw [e, ← h2 _ _ (inv_ne_zero hAA) h𝔟0 a ha]
  constructor
  · rintro ⟨-, h⟩ t ht
    have htA := mem_idAt_of_idV hψ ht
    have h' := h t ht
    rw [smul_colMul', show xZero J.d = J.d.jX from rfl, colMul_jX, h𝔟 _ (Ideal.mul_mem_left _ t ha)] at h'
    rw [mul_comm]; exact h'
  · intro h
    refine ⟨fun k => Ideal.mul_mem_right _ _ ha, fun t ht => ?_⟩
    have htA := mem_idAt_of_idV hψ ht
    rw [smul_colMul', show xZero J.d = J.d.jX from rfl, colMul_jX, h𝔟 _ (Ideal.mul_mem_left _ t ha), mul_comm]
    exact h t ht
end GlobalTheory.Core.Mi.ChainLast
