-- Prove2me | solution 1 for GlobalTheory.ModuPiLocal.modu_sPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:08:49.304706+00:00
-- url     : https://prove2.me/submissions/cfee08fc-cb38-4544-9464-0b95990991cd

import Mathlib
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusProductFormulaTotallyReal
import Definitions.hex_a3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarModulusOfUnitCompletionsAtPlacesEqProdNorm
import Theorems.hex_c8.hex_56.Thm_GlobalTheory_ModuPiLocal_distribHaarChar_pi
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_57.hex_e3.Thm_GlobalTheory_GaugeProdFormula_modu_finite
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.ModuLR
open scoped NNReal ENNReal TensorProduct Pointwise
open GlobalTheory GlobalTheory.ModuPiLocal
namespace GlobalTheory.ModuPiLocal
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (x : SPart F S), IsUnit x → (modu (SPart F S) x : ℝ) = ∏ v : S, ‖x v‖ := by
  intro F _ _ S x hx
  rw [modu, dif_pos hx, distribHaarChar_pi (fun v : S => Fv F v.1), NNReal.coe_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hv : IsUnit (x v) := (Pi.isUnit_iff.1 hx) v
  have h := GlobalTheory.GaugeProdFormula.modu_finite F v.1 (x v) hv.ne_zero
  rw [modu, dif_pos hv] at h
  rw [← h]
  congr 2
  ext
  rfl
end GlobalTheory.ModuPiLocal
