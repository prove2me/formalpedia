-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.vec_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:33:52.435725+00:00
-- url     : https://prove2.me/submissions/48febf13-e54b-42b5-adf9-db41229f0fc9

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Theorems.hex_a7.hex_74.Thm_PositivityTheory_ThKH_Iwas_eq_zero_of_at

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
variable {ι : Type}
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution (hw : IsInertAt F E v w) (h : w.under (𝓞 F) = v) {y y' : ι → AE F E} (hy : At (evFin F v) (y - y'))
    (e : piE h ∘ y = piE h ∘ y') : y = y' := funext fun i => sub_eq_zero.1 <|
  eq_zero_of_at (fun u hu => congrFun (hy u hu) i) ((toCompl_bijective hw h).1 (by
    change piE h (y i - y' i) = _
    rw [map_sub, map_zero, sub_eq_zero]; exact congrFun e i))
end PositivityTheory.ThKH.Iwas
