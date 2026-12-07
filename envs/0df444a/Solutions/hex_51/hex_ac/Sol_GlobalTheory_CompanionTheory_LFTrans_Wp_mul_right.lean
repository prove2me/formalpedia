-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFTrans.Wp_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:31.820942+00:00
-- url     : https://prove2.me/submissions/deca1d8f-3304-4bdc-ba73-d4b618dbffe6

import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionTranslation
import Theorems.hex_4a.hex_5b.Thm_GlobalTheory_CompanionTheory_LFTrans_mp_mul_one
import Theorems.hex_10.hex_cf.Thm_GlobalTheory_CompanionTheory_LFTrans_inn_rtr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFTrans
open Ad3 Ad3.LFS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.LFTrans
theorem _root_.solution (ψ : AddChar F Circle) (W' : GL (Fin 2) F → ℂ)
    (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h g : GL (Fin 3) F) :
    Wp ψ W' Φ (g * h) = Wp ψ W' (rtr h Φ) g := by
  unfold Wp
  have h1 : (fun k : GL (Fin 2) F => W' k⁻¹ * mp (GeneralLinearGroup.det k) (3 / 2) * inn ψ (rtr h Φ) k g)
      = fun k => mp (GeneralLinearGroup.det h) 1 *
        (W' k⁻¹ * mp (GeneralLinearGroup.det k) (3 / 2) * inn ψ Φ k (g * h)) := by
    funext k
    rw [inn_rtr]
    ring
  rw [h1, integral_const_mul, map_mul, mp_mul_one]
  ring
end GlobalTheory.CompanionTheory.LFTrans
