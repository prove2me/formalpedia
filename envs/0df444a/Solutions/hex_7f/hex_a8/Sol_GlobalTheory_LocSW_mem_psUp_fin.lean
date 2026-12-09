-- Prove2me | solution 1 for GlobalTheory.LocSW.mem_psUp_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:42:45.841782+00:00
-- url     : https://prove2.me/submissions/e3a7711f-4bdc-4279-82f5-511ebc5072b5

import Mathlib
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Theorems.hex_04.hex_75.Thm_GlobalTheory_LocSW_mem_psUp_of_continuous
import Theorems.hex_05.hex_88.Thm_GlobalTheory_LocSW_modNorm_sbClass
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.WeilM GlobalTheory.LocIntw
open GlobalTheory GlobalTheory.LocSW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n m : ℕ}
  {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable {σ} {hQ : Q = StdUnn.blk4 0 1 (-1) 0} {ψ : AddChar (AF F) ℂ} {χ : (AF F ⊗[F] E)ˣ →* Circle}
  {JA : Matrix (Fin m) (Fin m) E}
namespace GlobalTheory.LocSW
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {f : GLoc σ Q v → ℂ} (hf : f ∈ secFin σ hQ ψ χ JA v)
    (hc : Continuous f) : f ∈ psUp _ σ Q (absEv F E v) (KUpFin σ Q v) (charAt χ v) (((m : ℂ) - n) / 2) :=
  letI := invTwo F (Fv F v)
  modNorm_sbClass (E := E) v ▸ mem_psUp_of_continuous hf hc
end GlobalTheory.LocSW
