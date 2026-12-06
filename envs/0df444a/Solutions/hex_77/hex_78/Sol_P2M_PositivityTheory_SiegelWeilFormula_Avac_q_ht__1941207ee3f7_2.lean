-- Prove2me | solution 2 for P2M_PositivityTheory_SiegelWeilFormula_Avac_q_ht__1941207ee3f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:15.779212+00:00
-- url     : https://prove2.me/submissions/2f8c8d26-46c6-49bf-a907-c13257e9b80f

import Definitions.hex_e7.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IsParOfFrame
import Definitions.hex_6b.hex_62.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_EmEqInr
import Theorems.hex_c3.hex_7a.Thm_PositivityTheory_SiegelWeilFormula_Avac_a_j
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f8.hex_9c.Thm_PositivityTheory_SiegelWeilFormula_Avac_a_mul_par
import Theorems.hex_d7.hex_f5.Thm_PositivityTheory_SiegelWeilFormula_Avac_det_row
import Theorems.hex_e9.hex_93.Thm_PositivityTheory_SiegelWeilFormula_Avac_isPar_of_frame
import Theorems.hex_b8.hex_5a.Thm_PositivityTheory_SiegelWeilFormula_Avac_isQ_11
import Theorems.hex_93.hex_61.Thm_PositivityTheory_SiegelWeilFormula_Avac_isQ_21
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
open GlobalTheory.Doubling (absE)
namespace PositivityTheory.SiegelWeilFormula.Avac
theorem _root_.solution {d : SD σ} (L : LD d) {q : d.G} {lam : (AE F E)ˣ} (hq : IsQ F E L.i₀ (inFrame d.b q) lam) (h : L.sd.G) :
    d.a (q * L.j h) = (absE F E lam : ℝ) * L.a h := by
  obtain ⟨t, hp, hdet⟩ := isPar_of_frame d q (isQ_21 hq)
  have e : Matrix.GeneralLinearGroup.det t = lam :=
    Units.ext (by rw [hdet, det_row (isQ_11 hq).1, (isQ_11 hq).2])
  rw [a_mul_par d hp, e, a_j L h]
end PositivityTheory.SiegelWeilFormula.Avac
