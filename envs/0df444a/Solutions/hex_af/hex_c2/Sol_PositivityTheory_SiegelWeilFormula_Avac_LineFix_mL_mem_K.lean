-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Avac.LineFix.mL_mem_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:12:33.372904+00:00
-- url     : https://prove2.me/submissions/30229f1e-a07f-446b-aca5-0dd8ad7df14b

import Definitions.hex_64.hex_2c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_ParabolicThetaScalar
import Definitions.hex_f0.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_SiegelMultOf
import Definitions.hex_19.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IwaLine
import Theorems.hex_c9.hex_d1.Thm_PositivityTheory_SiegelWeilFormula_Avac_LineFix_inFrame_mL
import Theorems.hex_a4.hex_11.Thm_PositivityTheory_SiegelWeilFormula_Avac_LineFix_mL_inv
import Theorems.hex_c2.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_Avac_LineFix_Nk_int
import Theorems.hex_ea.hex_cb.Thm_PositivityTheory_SiegelWeilFormula_Avac_LineFix_Nk_unit
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.Avac.LineFix
variable {n : ℕ}
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.Avac.LineFix
theorem _root_.solution {κ : GL (Fin d.n) (AE F E)} (hκ : κ ∈ (PositivityTheory.RgEis.adCM σ d.χ).kGL (Fin d.n)) : mL d κ ∈ d.K := by
  refine (d.ok.stdK _).2 ⟨fun w => ?_, fun k' hk' i j => ?_⟩
  · rw [inFrame_mL]; exact Nk_unit d hκ w
  · rcases hk' with rfl | hk'
    · rw [inFrame_mL]; exact Nk_int d hκ i j
    · rw [Set.mem_singleton_iff] at hk'
      subst hk'
      rw [← mL_inv, inFrame_mL]
      exact Nk_int d (inv_mem hκ) i j
end PositivityTheory.SiegelWeilFormula.Avac.LineFix
