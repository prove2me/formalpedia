-- Prove2me | solution 1 for GlobalTheory.CoordPowScale.sigmaFinite_smul_of_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:27.462829+00:00
-- url     : https://prove2.me/submissions/1ece41ba-4cad-44bc-b583-4cc579ed2d0f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_82.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMeasureMapScaling
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.CoordPowScale
namespace GlobalTheory.CoordPowScale
theorem _root_.solution {α : Type} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {c : ENNReal} (hc : c ≠ ⊤) : SigmaFinite (c • μ) := by
  refine ⟨⟨⟨fun n => spanningSets μ n, fun _ => trivial, fun n => ?_, iUnion_spanningSets _⟩⟩⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top hc.lt_top (measure_spanningSets_lt_top _ n)
end GlobalTheory.CoordPowScale
