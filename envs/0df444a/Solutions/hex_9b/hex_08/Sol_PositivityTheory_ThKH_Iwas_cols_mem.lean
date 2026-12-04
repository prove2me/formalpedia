-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.cols_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:21:25.697115+00:00
-- url     : https://prove2.me/submissions/83c9ebee-7c51-488a-a7c0-d33ba6a11079

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_7d.hex_51.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasLoc
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
import Theorems.hex_df.hex_1b.Thm_PositivityTheory_ThKH_Iwas_mulVec_int
import Theorems.hex_77.hex_94.Thm_PositivityTheory_ThKH_Iwas_one_int
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c6.hex_07.Thm_PositivityTheory_ThKH_Iwas_at_mulVec_left
import Theorems.hex_da.hex_73.Thm_PositivityTheory_ThKH_Iwas_mem_latW_iff
import Theorems.hex_5b.hex_17.Thm_PositivityTheory_ThKH_Iwas_piE_mulVec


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
open GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
variable (hw : IsInertAt F E v w) (h : w.under (𝓞 F) = v) {W : Spc F E n} {a : GL (Fin n) (w.adicCompletion E)}
  (ha : IsFrameAt w W.L a)
variable {m : ℕ} {f : Fin m → Fin n} {C : Matrix (Fin n) (Fin m) (AE F E)} (hC : At (evFin F v) C)
  (eC : C.map (piE h) = a.1.submatrix id f)
include hw ha hC eC
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution {s : Fin m → AE F E} (hs : ∀ j, piE h (s j) ∈ Ov E w) : C *ᵥ s ∈ latW W v := by
  refine (mem_latW_iff hw h W _).2 ⟨at_mulVec_left hC _, ?_⟩
  have e : a.1.submatrix id f = a.1 * (1 : Matrix (Fin n) (Fin n) (w.adicCompletion E)).submatrix id f := by
    conv_lhs => rw [← Matrix.mul_one a.1]
    rfl
  rw [piE_mulVec, eC, e, ← Matrix.mulVec_mulVec]
  exact (ha _).1 (mulVec_int (fun i j => one_int _ _) hs)
end PositivityTheory.ThKH.Iwas
