-- Prove2me | solution 1 for GlobalTheory.SphLineComm.Bound.mem_satHat_of_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:26:30.709184+00:00
-- url     : https://prove2.me/submissions/aa885957-031e-41a6-80bd-93dd7e94d825

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjNeZero
import Definitions.hex_f3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixPreservesLatticeMultiple
import Theorems.hex_57.hex_fb.Thm_GlobalTheory_SphLineComm_Bound_single_unitAt_smul_mem
import Theorems.hex_c3.hex_65.Thm_GlobalTheory_SphLineComm_evFin_unitAt_self
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.SphLineComm GlobalTheory.SphLineComm.Bound
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SphLineComm.Bound
theorem _root_.solution {d : ℕ} (W : Spc F E d) (hL : W.L.IsLattice E) (v : Pl F) (y : Fin d → AE F E)
    (hy : At (evFin F v) y) : y ∈ satHat W := by
  have h1 : (1 - GlobalTheory.SphLineComm.unitAt v) • y = 0 :=
    hy _ (by rw [map_sub, map_one, GlobalTheory.SphLineComm.evFin_unitAt_self, sub_self])
  have h2 : y = GlobalTheory.SphLineComm.unitAt v • y := by
    rw [sub_smul, one_smul, sub_eq_zero] at h1; exact h1
  rw [h2, ← Finset.univ_sum_single (GlobalTheory.SphLineComm.unitAt v • y)]
  exact sum_mem fun i _ => single_unitAt_smul_mem W hL v i (y i)
end GlobalTheory.SphLineComm.Bound
