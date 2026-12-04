-- Prove2me | solution 1 for PositivityTheory.ThKH.Iwas.stab_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:27:01.416779+00:00
-- url     : https://prove2.me/submissions/d6a526c7-4b02-4e66-bff0-77f49b02f0af

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_7d.hex_51.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasLoc
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_9f.hex_14.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasMain
import Theorems.hex_df.hex_1b.Thm_PositivityTheory_ThKH_Iwas_mulVec_int
import Theorems.hex_77.hex_94.Thm_PositivityTheory_ThKH_Iwas_one_int
import Theorems.hex_8f.hex_b1.Thm_PositivityTheory_ThKH_Iwas_coord_int
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0e.hex_4b.Thm_PositivityTheory_ThKH_Iwas_at_mulVec_right
import Theorems.hex_da.hex_73.Thm_PositivityTheory_ThKH_Iwas_mem_latW_iff
import Theorems.hex_5b.hex_17.Thm_PositivityTheory_ThKH_Iwas_piE_mulVec
import Theorems.hex_f7.hex_2d.Thm_PositivityTheory_ThKH_Iwas_vec_surj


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
include hw ha
namespace PositivityTheory.ThKH.Iwas
theorem _root_.solution (g : Matrix (Fin n) (Fin n) (AE F E)) :
    (∀ y ∈ latW W v, g *ᵥ y ∈ latW W v) ↔ ∀ i j, ((a⁻¹).1 * g.map (piE h) * a.1) i j ∈ Ov E w := by
  constructor
  · intro hg i j
    obtain ⟨y, hy, ey⟩ := vec_surj h (a.1 *ᵥ fun k => (1 : Matrix _ _ (w.adicCompletion E)) k j)
    have h1 := ((mem_latW_iff hw h W _).1 (hg y ((mem_latW_iff hw h W y).2
      ⟨hy, ey ▸ (ha _).1 fun k => one_int k j⟩))).2
    have h2 := coord_int ha h1 i
    rw [piE_mulVec, ey, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h2
    change ((a⁻¹).1 * g.map (piE h) * a.1 * 1 : Matrix _ _ _) i j ∈ _ at h2
    rwa [Matrix.mul_one] at h2
  · intro hg y hy
    obtain ⟨h1, h2⟩ := (mem_latW_iff hw h W y).1 hy
    refine (mem_latW_iff hw h W _).2 ⟨at_mulVec_right _ h1, ?_⟩
    have := (ha _).1 (mulVec_int hg (coord_int ha h2))
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, ← piE_mulVec] at this
end PositivityTheory.ThKH.Iwas
