-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.map_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:36:50.034081+00:00
-- url     : https://prove2.me/submissions/8ad1f67d-2b6e-4462-a17f-3f9266ee24b4

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Theorems.hex_1a.hex_dd.Thm_PositivityTheory_ThKH_Iwas_piE_incl
import Theorems.hex_37.hex_07.Thm_PositivityTheory_ThKH_Iwas_piE_cA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Iwas
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
variable {ι κ μ : Type}
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution {h : w.under (𝓞 F) = v} {c : w.adicCompletion E →+* w.adicCompletion E} (hc : IsConjAt σ h c)
    (J : Matrix (Fin n) (Fin n) E) (M : Matrix (Fin n) ι (AE F E)) (N : Matrix (Fin n) κ (AE F E)) :
    (Mᵀ * incM F J * N.map (cA σ)).map (piE h) =
      (M.map (piE h))ᵀ * J.map (algebraMap E (w.adicCompletion E)) * (N.map (piE h)).map c := by
  rw [Matrix.map_mul, Matrix.map_mul]
  congr 1
  · congr 1
    exact Matrix.ext fun i j => piE_incl h _
  · exact Matrix.ext fun i j => piE_cA hc _
end PositivityTheory.ThKH.Iwas
