-- Prove2me | solution 1 for PositivityTheory.ThKW.Trc.actR_add_infRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:39.368514+00:00
-- url     : https://prove2.me/submissions/06a65991-cebd-43e1-ac3a-6b99001b3da4

import Definitions.hex_c8.hex_6c.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutSer
import Definitions.hex_a4.hex_dc.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_HermitianFormRealCoordinateMatrixHermitianDetNeZ
import Definitions.hex_28.hex_ed.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldPoincareSeriesLatticeFourierStatement
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutTraceA
import Theorems.hex_7c.hex_ac.Thm_PositivityTheory_ThKW_Trc_act_ratW
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_05.hex_31.Thm_GlobalTheory_RatTrace_act_ratW
import Theorems.hex_eb.hex_de.Thm_PositivityTheory_ThKW_TauSpanIdentities_piWF_actOF
import Theorems.hex_0e.hex_68.Thm_PositivityTheory_ThKW_TauSpanIdentities_piWF_ratWF
import Theorems.hex_b6.hex_17.Thm_PositivityTheory_ThKW_piWF_actOF
import Theorems.hex_6f.hex_e1.Thm_PositivityTheory_ThKW_piWF_ratWF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Trc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}
  {s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ}
variable {g : GAF σ JS} {h : GAF σ JT} {a : Matrix (Fin nS) (Fin nS) E} {b : Matrix (Fin nT) (Fin nT) E}
namespace PositivityTheory.ThKW.Trc
theorem _root_.solution (C : Ctx σ B JS JT ξ₀ θ ι) (ha : IsRatF σ JS g a) (hb : IsRatF σ JT h⁻¹ b)
    (y : Matrix (Fin nT) (Fin nS) E) (v : IxF F nS nT → ℂ) :
    mMF σ JS JT θ (g⁻¹, h⁻¹) *ᵥ (infRatF (tauB B) y + v) =
      infRatF (tauB B) (b * y * a) + mMF σ JS JT θ (g⁻¹, h⁻¹) *ᵥ v := by
  rw [mulVec_add, ← piWF_ratWF C y, ← piWF_ratWF C (b * y * a), ← act_ratW ha hb, piWF_actOF C]
end PositivityTheory.ThKW.Trc
