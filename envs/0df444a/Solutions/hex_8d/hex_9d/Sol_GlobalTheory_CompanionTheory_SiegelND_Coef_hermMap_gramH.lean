-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Coef.hermMap_gramH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:51:57.9693+00:00
-- url     : https://prove2.me/submissions/99212550-2b06-4118-8cfc-eee17cf247b0

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Theorems.hex_93.hex_76.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_hermMap_hR
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SiegelND.Coef
theorem _root_.solution {σ : E →ₐ[F] E} (hCM : IsCMExt F E σ) {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
    (hJ : IsHermND σ J) {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (f : R →ₐ[F] R')
    {n : ℕ} (X : Fin n → Fin M → R ⊗[F] E) :
    hermMap f σ (gramH hCM hJ R X) =
      gramH hCM hJ R' (fun a i => Algebra.TensorProduct.map f (AlgHom.id F E) (X a i)) := by
  apply Subtype.ext
  funext a c
  exact hermMap_hR f σ J (X a) (X c)
end GlobalTheory.CompanionTheory.SiegelND.Coef
