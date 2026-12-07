-- Prove2me | solution 1 for PositivityTheory.ThKW.Trc.coefQF_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:22:11.70655+00:00
-- url     : https://prove2.me/submissions/be5f3637-e2c1-49ef-8d8d-2cac3c9ee3e2

import Definitions.hex_c8.hex_6c.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutSer
import Definitions.hex_a4.hex_dc.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_HermitianFormRealCoordinateMatrixHermitianDetNeZ
import Definitions.hex_28.hex_ed.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldPoincareSeriesLatticeFourierStatement
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutTraceA
import Theorems.hex_74.hex_aa.Thm_P2M_PositivityTheory_ThKW_Trc_symplOHF_zero_left__78d78621ac49
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_31.hex_3c.Thm_GlobalTheory_FinLatF_mem_latF
import Theorems.hex_72.hex_5c.Thm_GlobalTheory_FinWeilO_mem_latF
import Theorems.hex_4c.hex_67.Thm_PositivityTheory_ThKW_TauSpanIdentities_finIdem_smul_of_fin
import Theorems.hex_46.hex_79.Thm_PositivityTheory_ThKW_finIdem_smul_of_fin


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
namespace PositivityTheory.ThKW.Trc
theorem _root_.solution (w : 𝓞 E) {u : XFF F E nS nT} (hu : u ∈ latF F E nS nT Λ) :
    coefQF σ JS JT ξ₀ B s Λ w u 0 = 1 := by
  have e : ratWF (F := F) (0 : Matrix (Fin nT) (Fin nS) E) = 0 := Matrix.map_zero _ (incAF F E).map_zero
  rw [coefQF, e, zero_add, map_zero, symplOHF_zero_left', AddChar.map_zero_eq_one, one_mul, map_zero,
    LinearMap.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, chiLatF,
    finIdem_smul_of_fin u.fin, if_pos (mem_latF.1 hu), phaseF, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one]
end PositivityTheory.ThKW.Trc
