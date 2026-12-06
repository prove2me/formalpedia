-- Prove2me | solution 1 for GlobalTheory.SphLineComm.Bound.single_tmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:37:42.34958+00:00
-- url     : https://prove2.me/submissions/3feebb48-e416-47c0-b20d-675a97e600b7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjNeZero
import Definitions.hex_f3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatrixPreservesLatticeMultiple
import Theorems.hex_7e.hex_d9.Thm_GlobalTheory_SphLineComm_Bound_exists_nat_mul_mem_int
import Theorems.hex_ba.hex_3b.Thm_GlobalTheory_SphLineComm_Bound_exists_nat_smul_mem
import Theorems.hex_86.hex_1e.Thm_GlobalTheory_SphLineComm_Bound_atV_smul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_74.hex_33.Thm_GlobalTheory_AdeleDenominators_exists_nat_smul_mem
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
theorem _root_.solution {d : ℕ} (W : Spc F E d) (hL : W.L.IsLattice E) (v : Pl F) (c : Fv F v) (f : E) (i : Fin d) :
    (Pi.single i (atV v c ⊗ₜ[F] f) : Fin d → AE F E) ∈ satHat W := by
  classical
  obtain ⟨m, hm, hx⟩ := exists_nat_smul_mem W.L hL (Pi.single i f)
  obtain ⟨N, hN, hc⟩ := exists_nat_mul_mem_int v c
  refine ⟨N * m, mul_ne_zero hN hm, AddSubgroup.subset_closure
    ⟨atV v ((N : Fv F v) * c), ?_, fun w => ?_, m • Pi.single i f, hx, ?_⟩⟩
  · show InfiniteAdeleRing.ringEquiv_mixedSpace F 0 = 0
    exact map_zero _
  · show Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F w (singleFin v ((N : Fv F v) * c)) ∈ _
    by_cases e : w = v
    · subst e; rw [evalV_singleFin_self]; exact hc
    · rw [evalV_singleFin_ne e]; exact zero_mem _
  · funext j
    have hN' : (N : Fv F v) * c = (N : F) • c := by rw [Algebra.smul_def, map_natCast]
    change (N * m) • (Pi.single i (atV v c ⊗ₜ[F] f) : Fin d → AE F E) j =
      atV v ((N : Fv F v) * c) • ((1 : AF F) ⊗ₜ[F] ((m • Pi.single i f : Fin d → E) j))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Pi.smul_apply, hN', atV_smul]
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same, ← Nat.cast_smul_eq_nsmul F, ← Nat.cast_smul_eq_nsmul F (m : ℕ) f,
        TensorProduct.smul_tmul_smul]
      push_cast; rfl
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, smul_zero, smul_zero, TensorProduct.tmul_zero]
end GlobalTheory.SphLineComm.Bound
