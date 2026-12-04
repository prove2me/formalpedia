-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.mat_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:17.070607+00:00
-- url     : https://prove2.me/submissions/9b3ed05a-2337-4b05-a845-986b748e1702

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Theorems.hex_57.hex_ad.Thm_PositivityTheory_ThKH_Iwas_vec_inj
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
theorem _root_.solution (hw : IsInertAt F E v w) (h : w.under (𝓞 F) = v) {M M' : Matrix ι κ (AE F E)} (hM : At (evFin F v) (M - M'))
    (e : M.map (piE h) = M'.map (piE h)) : M = M' := funext fun i =>
  vec_inj hw h (fun u hu => congrFun (hM u hu) i) (congrFun e i)
end PositivityTheory.ThKH.Iwas
