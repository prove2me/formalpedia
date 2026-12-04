-- Prove2me | solution 1 for GlobalTheory.FormsFromXi.formLev_add_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T19:11:43.582481+00:00
-- url     : https://prove2.me/submissions/1ef40353-76e2-4502-aaf7-1cbd3fc5a719

import Mathlib
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_24.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWaveMain
import Definitions.hex_88.hex_36.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegrableWeightNormSq
import Theorems.hex_30.hex_c3.Thm_GlobalTheory_FormsFromXi_formLev_sesq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormsFromXi
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
variable (hXi : B.XiExists)
include hXi
open Matrix Finset Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBG
open scoped ComplexConjugate
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  (P0 : M.Par) (T : D.LevTower P0.k P0.r Wp Wq) (s : ℂ) (j : Fin (P0.r + 1)) (w : List C.Letter)
namespace GlobalTheory.FormsFromXi
theorem _root_.solution (x y₁ y₂ : Wd.Ix (Fin w.length) → B.Mat P0.k (P0.r - j) → (Wq →L[ℂ] Wp)) (c : ℂ)
    (hx : DecV x) (h₁ : DecV y₁) (h₂ : DecV y₂) :
    D.formLev T s j w x (y₁ + c • y₂) = D.formLev T s j w x y₁ + conj c * D.formLev T s j w x y₂ :=
  (formLev_sesq hXi P0 T s j w _ _ le_rfl le_rfl y₁ y₂ x c (fun a => h₁ a _ _)
    (fun a => h₂ a _ _) (fun a => hx a _ _)).2
end GlobalTheory.FormsFromXi
