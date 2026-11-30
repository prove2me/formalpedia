-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.OrbitSumPf.resZ_extOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:46:27.61759+00:00
-- url     : https://prove2.me/submissions/1d7cdf71-d6f8-4293-bfe1-f6b502031e9c

import Mathlib
import Definitions.hex_7b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeSameGenus
import Definitions.hex_04.hex_a9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteRepSetOfOrtho
import Definitions.hex_f2.hex_1a.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AutSubApplyMem
import Definitions.hex_a1.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsSmulMem
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_ed.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeMapExtension
import Theorems.hex_7f.hex_80.Thm_Formalism_HermitianLattices_Ext_L3_SplitBAux_res_spec
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_9e.hex_72.Thm_P2M_Formalism_HermitianLattices_Ext_L3_SplitBAux_extOf___ee27e8a53762


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.OrbitSumPf
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {V1 : Type} [AddCommGroup V1] [Module K V1] [FiniteDimensional K V1] [Module (𝓞 K) V1]
  [IsScalarTower (𝓞 K) K V1]
variable {h1 : V1 →ₗ⋆[K] V1 →ₗ[K] K} {z : V1}
variable (hz0 : h1 z z ≠ 0)
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.OrbitSumPf
theorem _root_.solution (hs : h1.IsSymm) {a : wPerp h1 z ≃ₗ[K] wPerp h1 z}
    (ha : a ∈ Formalism.HermitianLatticesTheory.isom (hPerp h1 z)) :
    resZ hz0 (extOf_mem_hz hz0 hs ha) = a := by
  ext w
  have := SplitBAux.res_spec (split h1 z hz0) _ (extOf_mem_hz hz0 hs ha).1 (extOf_mem_hz hz0 hs ha).2 w
  rw [SplitBAux.extOf_ι] at this
  exact congrArg Subtype.val ((split h1 z hz0).inj this)
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.OrbitSumPf
