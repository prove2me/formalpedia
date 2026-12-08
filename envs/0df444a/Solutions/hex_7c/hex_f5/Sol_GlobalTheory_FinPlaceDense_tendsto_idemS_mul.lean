-- Prove2me | solution 1 for GlobalTheory.FinPlaceDense.tendsto_idemS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:02:29.166778+00:00
-- url     : https://prove2.me/submissions/89ffc032-9735-4c7c-8742-c2a1500c1782

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_43.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFiniteAdeleLocalApproximation
import Definitions.hex_39.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TendstoUnitaryAdelicPointsAgreeOnGrowingFinset
import Definitions.hex_b0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitaryDenseClosureLocal
import Theorems.hex_b1.hex_c5.Thm_GlobalTheory_FinPlaceDense_idemS_fst
import Theorems.hex_15.hex_c0.Thm_GlobalTheory_FinPlaceDense_evFin_idemS
import Theorems.hex_14.hex_95.Thm_GlobalTheory_AdelicLimit_tendsto_finAdele


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Filter Topology GlobalTheory.AdelicLocalPoint
noncomputable section
open GlobalTheory GlobalTheory.FinPlaceDense
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.FinPlaceDense
theorem _root_.solution (a : AF F) :
    Tendsto (fun T => idemS T * a) atTop (𝓝 (idemFin F * a)) := by
  refine Tendsto.prodMk_nhds (mx := fun T => (idemS T * a).1) (my := fun T => (idemS T * a).2) ?_ ?_
  · have : (fun T => (idemS T * a).1) = fun _ => (0 : Ainf F) * a.1 := by
      funext T
      change fstA F (idemS T) * a.1 = _
      rw [idemS_fst]
    rw [this]
    exact tendsto_const_nhds
  · refine GlobalTheory.AdelicLimit.tendsto_finAdele _ _ 0 (fun T v hv => ?_) (fun T v hv => ?_)
    · change evFin F v (idemS T * a) = evalV F v (1 * a.2)
      rw [map_mul, evFin_idemS, if_pos hv, one_mul, one_mul]
      rfl
    · change evFin F v (idemS T * a) = 0
      rw [map_mul, evFin_idemS, if_neg hv, zero_mul]
end GlobalTheory.FinPlaceDense
