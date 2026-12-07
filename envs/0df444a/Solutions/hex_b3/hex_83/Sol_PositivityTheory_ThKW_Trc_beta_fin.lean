-- Prove2me | solution 1 for PositivityTheory.ThKW.Trc.beta_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:59:07.661187+00:00
-- url     : https://prove2.me/submissions/22236f0c-a73d-43df-945f-ab4457f1581a

import Definitions.hex_c8.hex_6c.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutSer
import Definitions.hex_a4.hex_dc.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_HermitianFormRealCoordinateMatrixHermitianDetNeZ
import Definitions.hex_28.hex_ed.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldPoincareSeriesLatticeFourierStatement
import Definitions.hex_c8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumOpTransversal
import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutTraceA
import Theorems.hex_89.hex_11.Thm_PositivityTheory_ThKW_Trc_piWF_of_fin
import Theorems.hex_6f.hex_09.Thm_PositivityTheory_ThKW_Trc_ratWF_eq
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_32.hex_4f.Thm_GlobalTheory_HeisDerivCM_symplOHF_add_left
import Theorems.hex_72.hex_dc.Thm_GlobalTheory_HeisDerivCM_symplOHF_add_right
import Theorems.hex_3a.hex_63.Thm_GlobalTheory_HeisLineDiffF_symplOHF_add_right
import Theorems.hex_8e.hex_97.Thm_GlobalTheory_HeisLineF_symplOHF_add_left
import Theorems.hex_15.hex_74.Thm_GlobalTheory_HeisLineF_symplOHF_add_right
import Theorems.hex_eb.hex_64.Thm_GlobalTheory_HeisThetaF_symplOHF_add_left
import Theorems.hex_d9.hex_e3.Thm_GlobalTheory_HeisThetaF_symplOHF_add_right
import Theorems.hex_1d.hex_10.Thm_GlobalTheory_RatTrace_beta_iota_left
import Theorems.hex_ca.hex_79.Thm_GlobalTheory_RatTrace_beta_iota_right
import Theorems.hex_aa.hex_68.Thm_PositivityTheory_ThKW_TauSpanIdentities_beta_iota_left
import Theorems.hex_fc.hex_a0.Thm_PositivityTheory_ThKW_TauSpanIdentities_beta_iota_right
import Theorems.hex_c2.hex_21.Thm_PositivityTheory_ThKW_TauSpanIdentities_piWF_of_fin
import Theorems.hex_0e.hex_68.Thm_PositivityTheory_ThKW_TauSpanIdentities_piWF_ratWF
import Theorems.hex_f5.hex_1b.Thm_PositivityTheory_ThKW_TauSpanIdentities_psi_rat
import Theorems.hex_98.hex_f5.Thm_PositivityTheory_ThKW_beta_iota_left
import Theorems.hex_83.hex_bc.Thm_PositivityTheory_ThKW_beta_iota_right
import Theorems.hex_6f.hex_e1.Thm_PositivityTheory_ThKW_piWF_ratWF
import Theorems.hex_7a.hex_39.Thm_PositivityTheory_ThKW_psi_rat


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
theorem _root_.solution (C : Ctx σ B JS JT ξ₀ θ ι) (x y : Matrix (Fin nT) (Fin nS) E) :
    B.ψ (symplOHF σ JS JT ξ₀ (finRatF F x : WOF F E nS nT) (finRatF F y)) *
      Complex.exp (-(Real.pi * Complex.I) *
        (omV (HMF JS JT ξ₀ (tauB B)) (infRatF (tauB B) x) (infRatF (tauB B) y) : ℝ)) = 1 := by
  have h1 := psi_rat C x y
  have h2 := beta_iota_left C (infRatF (tauB B) x) (ratWF (F := F) y)
  have h3 := beta_iota_right C (finRatF F x : WOF F E nS nT) (infRatF (tauB B) y)
  rw [piWF_of_fin (finRatF F x).fin, LinearMap.map_zero, LinearMap.zero_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero] at h3
  have d1 : symplOHF σ JS JT ξ₀ (ratWF x) (ratWF y) =
      symplOHF σ JS JT ξ₀ (iotaVF ι (infRatF (tauB B) x)) (ratWF y) +
        symplOHF σ JS JT ξ₀ (finRatF F x : WOF F E nS nT) (ratWF y) := by
    rw [← GlobalTheory.HeisLineF.symplOHF_add_left, ← ratWF_eq C]
  have d2 : symplOHF σ JS JT ξ₀ (finRatF F x : WOF F E nS nT) (ratWF y) =
      symplOHF σ JS JT ξ₀ (finRatF F x : WOF F E nS nT) (iotaVF ι (infRatF (tauB B) y)) +
        symplOHF σ JS JT ξ₀ (finRatF F x : WOF F E nS nT) (finRatF F y) := by
    rw [← GlobalTheory.HeisLineF.symplOHF_add_right, ← ratWF_eq C]
  rw [d1, d2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, h2, h3, one_mul, mul_comm, piWF_ratWF C] at h1
  exact h1
end PositivityTheory.ThKW.Trc
