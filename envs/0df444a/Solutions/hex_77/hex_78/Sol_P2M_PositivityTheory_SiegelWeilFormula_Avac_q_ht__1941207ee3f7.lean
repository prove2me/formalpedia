-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Avac_q_ht__1941207ee3f7
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:30:52.35063+00:00
-- url     : https://prove2.me/submissions/5d0ca5e1-511d-4650-9d2b-f618d7da1a76

import Definitions.hex_e7.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_IsParOfFrame
import Definitions.hex_6b.hex_62.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_EmEqInr
import Theorems.hex_c3.hex_7a.Thm_PositivityTheory_SiegelWeilFormula_Avac_a_j
import Theorems.hex_f8.hex_9c.Thm_PositivityTheory_SiegelWeilFormula_Avac_a_mul_par
import Theorems.hex_d7.hex_f5.Thm_PositivityTheory_SiegelWeilFormula_Avac_det_row
import Theorems.hex_e9.hex_93.Thm_PositivityTheory_SiegelWeilFormula_Avac_isPar_of_frame
import Theorems.hex_b8.hex_5a.Thm_PositivityTheory_SiegelWeilFormula_Avac_isQ_11
import Theorems.hex_93.hex_61.Thm_PositivityTheory_SiegelWeilFormula_Avac_isQ_21
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
theorem solution {d : SD σ} (L : LD d) {q : d.G} {lam : (AE F E)ˣ} (hq : IsQ F E L.i₀ (inFrame d.b q) lam) (h : L.sd.G) :
    d.a (q * L.j h) = (absE F E lam : ℝ) * L.a h := by
  obtain ⟨t, hp, hdet⟩ := isPar_of_frame d q (isQ_21 hq)
  have e : Matrix.GeneralLinearGroup.det t = lam :=
    Units.ext (by rw [hdet, det_row (isQ_11 hq).1, (isQ_11 hq).2])
  rw [a_mul_par d hp, e, a_j L h]
