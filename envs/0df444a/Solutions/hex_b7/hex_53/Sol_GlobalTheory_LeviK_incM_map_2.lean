-- Prove2me | solution 2 for GlobalTheory.LeviK.incM_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:22:43.685839+00:00
-- url     : https://prove2.me/submissions/e63c48c3-6589-497f-bc69-8b9c33295d29

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_13.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMaximalCompactExists
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ce.hex_5b.Thm_GlobalTheory_VacRestr_cA_incM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.LeviK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}
theorem _root_.solution {a b : ℕ} (A : Matrix (Fin a) (Fin b) E) : (incM F A).map (cA σ) = incM F (A.map σ) := by
  first
  | exact (GlobalTheory.VacRestr.cA_incM σ A)
  | (intros; exact (GlobalTheory.VacRestr.cA_incM σ A))
  | (apply GlobalTheory.VacRestr.cA_incM <;> first | assumption | infer_instance)
