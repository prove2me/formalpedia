-- Prove2me | solution 1 for PositivityTheory.Sph.M2.Chart.free_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:17:53.135894+00:00
-- url     : https://prove2.me/submissions/a5a25427-d5f5-4414-ad38-1a0b21b159d0

import Definitions.hex_04.hex_e6.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ChartSt
import Definitions.hex_9c.hex_71.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemIntGLIff
import Definitions.hex_2c.hex_d2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsFrameLag
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0e.hex_4b.Thm_PositivityTheory_ThKH_Iwas_at_mulVec_right
import Theorems.hex_79.hex_90.Thm_PositivityTheory_ThKH_Iwas_at_sub
import Theorems.hex_1c.hex_29.Thm_PositivityTheory_ThKH_Iwas_at_zero
import Theorems.hex_5b.hex_17.Thm_PositivityTheory_ThKH_Iwas_piE_mulVec
import Theorems.hex_57.hex_ad.Thm_PositivityTheory_ThKH_Iwas_vec_inj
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
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2
open scoped Matrix
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
  PositivityTheory.ThK PositivityTheory.ThKH.Iwas GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
open PositivityTheory.Sph.M2.Chart
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {m : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
namespace PositivityTheory.Sph.M2.Chart
theorem _root_.solution (h : w.under (𝓞 F) = v) (hw : IsInertAt F E v w) {n : ℕ} {W : Spc F E n}
    {Cy : Matrix (Fin n) (Fin m) (AE F E)} (hL : IsLagAt σ W v Cy) (z : Fin m → w.adicCompletion E)
    (hz : Cy.map (piE h) *ᵥ z = 0) : z = 0 := by
  obtain ⟨t, ht, rfl⟩ := vec_surj h z
  have z0 : ∀ {k : ℕ}, piE h ∘ (0 : Fin k → AE F E) = 0 := funext fun _ => map_zero _
  rw [hL.free t ht (vec_inj hw h (at_sub (at_mulVec_right _ ht) at_zero) (by rw [piE_mulVec, hz, z0])), z0]
end PositivityTheory.Sph.M2.Chart
