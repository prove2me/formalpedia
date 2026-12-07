-- Prove2me | solution 1 for PositivityTheory.ThKW.IsRatF.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:17:35.901745+00:00
-- url     : https://prove2.me/submissions/8bfc856c-2007-4263-8e9c-abed9a225568

import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_6a.hex_04.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutGenA
import Definitions.hex_5a.hex_8c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfiniteNormOne
import Definitions.hex_5c.hex_a3.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutGen
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d7.hex_68.Thm_GlobalTheory_RatSubst_mt_mul
import Theorems.hex_b9.hex_00.Thm_GlobalTheory_SplitPlace_mt_mul
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_f8.hex_1c.Thm_PositivityTheory_ThKW_GenA_mt_mul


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
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}
  {s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ}
namespace PositivityTheory.ThKW
namespace IsRatF
theorem _root_.solution {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {g g' : GAF σ J} {a a'} (h : IsRatF σ J g a)
    (h' : IsRatF σ J g' a') : IsRatF σ J (g * g') (a * a') := by
  show mtF σ J (g * g') = (a * a').map (incAF F E)
  rw [GenA.mt_mul, show mtF σ J g = _ from h, show mtF σ J g' = _ from h', Matrix.map_mul]
end IsRatF
end PositivityTheory.ThKW
