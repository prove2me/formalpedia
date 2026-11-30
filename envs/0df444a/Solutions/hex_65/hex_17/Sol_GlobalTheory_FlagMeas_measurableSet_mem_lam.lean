-- Prove2me | solution 1 for GlobalTheory.FlagMeas.measurableSet_mem_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:14:53.721368+00:00
-- url     : https://prove2.me/submissions/708940ff-ef9b-4afd-a93a-a3478d950217

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CongTop_adelic_topology
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution (I : AutInst) (y : Fin I.n → I.E) :
    MeasurableSet {x : I.GA | y ∈ lamX I x} := by
  obtain ⟨-, -, -, -, hKo, ⟨K, hK⟩, -⟩ := GlobalTheory.CongTop.adelic_topology I
  have hopen : IsOpen {g : I.Gf | y ∈ lamX I (1, g)} := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have h1 : (fun k => g * k) '' I.Kset ∈ nhds g := by
      refine (isOpenMap_mul_left g _ hKo).mem_nhds ⟨1, ?_, mul_one g⟩
      rw [← hK]
      exact K.one_mem
    refine Filter.mem_of_superset h1 ?_
    rintro _ ⟨k, hk, rfl⟩
    have := (GlobalTheory.PointLattice.lamX_selfDual I (1, g)).2.2.2.2 (1, k) hk
    show y ∈ lamX I (1, g * k)
    rw [show ((1, g * k) : I.GA) = (1, g) * (1, k) by rw [Prod.mk_mul_mk, one_mul], this]
    exact hg
  exact measurable_snd hopen.measurableSet
end GlobalTheory.FlagMeas
