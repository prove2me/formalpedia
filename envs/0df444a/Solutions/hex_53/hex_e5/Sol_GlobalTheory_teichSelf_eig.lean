-- Prove2me | solution 1 for GlobalTheory.teichSelf_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:30:11.581566+00:00
-- url     : https://prove2.me/submissions/3a0a80cc-be15-4444-a1a3-3cd1223ef25a

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsIntegralEndOfLadicActionLimitStatement
import Definitions.hex_4e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusLiftEmbeddingsUnitStatement
import Definitions.hex_ca.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointTeichmullerEndSelfConjugatePlace
import Theorems.hex_63.hex_fd.Thm_GlobalTheory_teichSelf_eq_zero
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_30.hex_19.Thm_GlobalTheory_ActLimit_TendsS_sub
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {C : Type} [Field C] {V : VF C} {dd : ℕ} (w e : Fin dd → C) (he : ∀ i, V.Ge 0 (e i))
    (z : C) (s : ℕ → C) (hs : ∀ K : ℕ, ∃ n0, ∀ n ≥ n0, V.Ge K (z - s n))
    (hw : ∀ (K : ℕ) i, ∃ n0, ∀ n ≥ n0, V.Ge K (w i - s n * e i)) (i : Fin dd) : w i = z * e i := by
  rw [← sub_eq_zero]
  refine teichSelf_eq_zero (V := V) fun K => ?_
  obtain ⟨n0, h0⟩ := hs K
  obtain ⟨n1, h1⟩ := hw K i
  have := (h1 (max n0 n1) (le_max_right _ _)).sub ((he i).mul_int (h0 (max n0 n1) (le_max_left _ _)))
  convert this using 1
  ring
end GlobalTheory
