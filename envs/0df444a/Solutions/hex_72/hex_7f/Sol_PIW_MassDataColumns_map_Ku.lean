-- Prove2me | solution 1 for PIW.MassDataColumns.map_Ku
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:02:37.223631+00:00
-- url     : https://prove2.me/submissions/2c4d9d24-5347-41cc-8409-430ec969ce12

import Definitions.hex_7d.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ClassCount
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_f4.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_Transfer
import Theorems.hex_14.hex_e4.Thm_PIW_MassDataColumns_hE_val
import Theorems.hex_ee.hex_ad.Thm_PIW_MassDataColumns_coe_K2Hg
import Theorems.hex_6e.hex_9e.Thm_PIW_MassDataColumns_mem_conjugate_level_finite_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.PoincareInHH PI.MassDataKppVolLemmas
open scoped TensorProduct
open Matrix
namespace PIW.MassDataColumns
theorem _root_.solution {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (u : D.what₂.Word) :
    (PoincareSetting.Ku X u hK).map (hE X hb u).toMonoidHom = unitaryLevelClosureSubgroup X hb u := by
  ext y
  rw [Subgroup.mem_map]
  have hy : y ∈ unitaryLevelClosureSubgroup X hb u ↔ (y : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) ∈ K2u X hb u := by
    rw [← SetLike.mem_coe, coe_K2Hg X hb hK u]
    rfl
  rw [hy]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, hE_val, mem_conjugate_level_finite_iff]
    exact hh
  · intro h2
    obtain ⟨h, rfl⟩ := (hE X hb u).surjective y
    refine ⟨h, ?_, rfl⟩
    rw [hE_val, mem_conjugate_level_finite_iff] at h2
    exact h2
end PIW.MassDataColumns
