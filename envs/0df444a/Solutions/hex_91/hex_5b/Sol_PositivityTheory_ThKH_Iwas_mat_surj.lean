-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.mat_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:52.456478+00:00
-- url     : https://prove2.me/submissions/88488c3e-8575-461d-acd4-96e576e8699f

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Theorems.hex_f7.hex_2d.Thm_PositivityTheory_ThKH_Iwas_vec_surj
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
theorem _root_.solution (h : w.under (𝓞 F) = v) (N : Matrix ι κ (w.adicCompletion E)) :
    ∃ M : Matrix ι κ (AE F E), At (evFin F v) M ∧ M.map (piE h) = N := by
  choose M h1 h2 using fun i => vec_surj h (N i)
  exact ⟨Matrix.of M, fun u hu => funext fun i => h1 i u hu, funext h2⟩
end PositivityTheory.ThKH.Iwas
