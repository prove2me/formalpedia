-- Prove2me | solution 1 for P2M_PI_OmLocU_countU_of_bas__3c328f805454
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:10:08.191025+00:00
-- url     : https://prove2.me/submissions/10620e2a-6b0f-4d67-ae1e-f3292b773b62

import Mathlib
import Definitions.hex_c7.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfBas
import Definitions.hex_1d.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MeasUOfBas
import Theorems.hex_d4.hex_24.Thm_PI_OmLocU_measU_of_bas
import Theorems.hex_47.hex_b3.Thm_PI_OmLocU_clsU_of
import Theorems.hex_0c.hex_b4.Thm_PI_OmLocU_countU_of
import Theorems.hex_f3.hex_3f.Thm_PI_OmLocU_idxU_of
import Theorems.hex_d7.hex_18.Thm_PI_OmLocU_idxV_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution (a : ℕ) (Y : TupV (E := E) v n a)
    (hB : LatBasO σ J ψ v Λ a Y) (hQ : ResIdx v) (hR : RedU σ J ψ v Λ a Y) : CountU σ J ψ v Λ a Y :=
  countU_of σ J ψ v Λ a Y (measU_of_bas σ J ψ v Λ a Y hB)
    (idxU_of σ J ψ v Λ a Y (idxV_of σ J ψ v Λ a Y hB hQ)) (clsU_of σ J ψ v Λ a Y hR)
end PI.OmLocU
