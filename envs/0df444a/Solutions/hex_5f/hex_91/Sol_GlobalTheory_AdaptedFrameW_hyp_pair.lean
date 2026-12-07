-- Prove2me | solution 1 for GlobalTheory.AdaptedFrameW.hyp_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:50:48.343991+00:00
-- url     : https://prove2.me/submissions/b7a1168d-1b10-4ee3-b74f-1a6106ad01d0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_62.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteCompactLeviLift
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_85.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianVectorEigenDecompositionStatement
import Definitions.hex_dc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFrameOrthogonalExtensionStatement
import Definitions.hex_4c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealFrameExists
import Theorems.hex_7d.hex_ed.Thm_GlobalTheory_T_hermitian_vector_eigen_decomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory.RealLift Formalism.BasicNotions.TH Matrix
open GlobalTheory GlobalTheory.AdaptedFrameW
namespace GlobalTheory.AdaptedFrameW
theorem _root_.solution {n : ℕ} (M θ : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (hM : Mᴴ = M) (hθ : IsCartan M θ)
    (hx : x ≠ 0) (hxx : x ⬝ᵥ M *ᵥ star x = 0) :
    ∃ (e f : Fin n → ℂ) (k : ℂ), k ≠ 0 ∧ x = k • (e + f) ∧ θ *ᵥ x = k • (e - f) ∧ θ *ᵥ e = e ∧ θ *ᵥ f = -f ∧
      e ⬝ᵥ M *ᵥ star e = 1 ∧ f ⬝ᵥ M *ᵥ star f = -1 ∧ e ⬝ᵥ M *ᵥ star f = 0 ∧ f ⬝ᵥ M *ᵥ star e = 0 ∧
      ∀ u : Fin n → ℂ, u ⬝ᵥ M *ᵥ star x = 0 → u ⬝ᵥ M *ᵥ star (θ *ᵥ x) = 0 →
        u ⬝ᵥ M *ᵥ star e = 0 ∧ u ⬝ᵥ M *ᵥ star f = 0 ∧ e ⬝ᵥ M *ᵥ star u = 0 ∧ f ⬝ᵥ M *ᵥ star u = 0 :=
  GlobalTheory.T.hermitian_vector_eigen_decomposition M θ x hM hθ hx hxx
end GlobalTheory.AdaptedFrameW
