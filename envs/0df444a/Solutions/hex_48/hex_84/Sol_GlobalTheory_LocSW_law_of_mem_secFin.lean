-- Prove2me | solution 1 for GlobalTheory.LocSW.law_of_mem_secFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:03:36.08659+00:00
-- url     : https://prove2.me/submissions/a43b4fba-93f9-43fc-a2ec-bce0e7e36f27

import Mathlib
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Theorems.hex_f6.hex_9e.Thm_GlobalTheory_LocSW_law_of_mem_secLoc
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
    (p : upperParabolic (Fv F v) σ Q) (g : GLoc σ Q v) :
    f (p * g) = charAt χ v (aUp _ σ Q p) * npow (absEv F E v (aUp _ σ Q p)) ((m : ℂ) / 2) * f g :=
  letI := invTwo F (Fv F v)
  modNorm_sbClass (E := E) v ▸ law_of_mem_secLoc hf p g
end GlobalTheory.LocSW
