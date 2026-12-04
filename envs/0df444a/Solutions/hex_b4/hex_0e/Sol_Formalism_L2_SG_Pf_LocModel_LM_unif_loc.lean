-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.LM.unif_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:44.741146+00:00
-- url     : https://prove2.me/submissions/5c058a8f-daa8-4d75-a50c-9acd26962c10

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel Formalism.L2.SG.Pf.LocModel.LM
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.LocModel.LM
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {sig : E →ₐ[F] E} {p : HeightOneSpectrum (𝓞 F)} (A : Loc.LocAt F E sig p) (y₀ : F)
    (hunif : ∀ y : F, p.valuation F y < 1 → p.valuation F y ≤ p.valuation F y₀) :
    ∀ x : A.Fp, x ∉ 𝒪[A.Fp] → (A.ιF y₀ * x)⁻¹ ∈ 𝒪[A.Fp] := by
  have := A.lf
  have key : ∀ x y : F, valuation A.Fp (A.ιF x) ≤ valuation A.Fp (A.ιF y) ↔
      p.valuation F x ≤ p.valuation F y := fun x y => by
    rw [← Valuation.vle_iff_le]; exact A.val x y
  have keylt1 : ∀ x : F, valuation A.Fp (A.ιF x) < 1 ↔ p.valuation F x < 1 := fun x => by
    have h := key 1 x
    rw [map_one, map_one, map_one] at h
    rw [← not_le, ← not_le, h]
  intro x hx
  have hv : 1 < valuation A.Fp x := by
    rw [Valuation.mem_integer_iff, not_le] at hx
    exact hx
  have hx0 : valuation A.Fp x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hv)
  have hw0 : valuation A.Fp x⁻¹ ≠ 0 := by rw [map_inv₀]; exact inv_ne_zero hx0
  have hw1 : valuation A.Fp x⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv
  have hS : {w : A.Fp | valuation A.Fp (w - x⁻¹) < valuation A.Fp x⁻¹} ∈ nhds (x⁻¹ : A.Fp) :=
    (IsValuativeTopology.hasBasis_nhds' (x⁻¹ : A.Fp)).mem_of_mem hw0
  obtain ⟨w, ⟨y, rfl⟩, hw⟩ := A.dense.inter_nhds_nonempty hS
  have hw' : valuation A.Fp (A.ιF y - x⁻¹) < valuation A.Fp x⁻¹ := hw
  have heq : valuation A.Fp (A.ιF y) = valuation A.Fp x⁻¹ := Valuation.map_eq_of_sub_lt _ hw'
  have hy1 : p.valuation F y < 1 := (keylt1 y).1 (heq ▸ hw1)
  have hle : valuation A.Fp x⁻¹ ≤ valuation A.Fp (A.ιF y₀) := by
    rw [← heq]; exact (key y y₀).2 (hunif y hy1)
  rw [Valuation.mem_integer_iff, map_inv₀, map_mul]
  have hpos : 0 < valuation A.Fp (A.ιF y₀) * valuation A.Fp x := by
    refine mul_pos ?_ (zero_lt_iff.2 hx0)
    exact lt_of_lt_of_le (zero_lt_iff.2 hw0) hle
  rw [inv_le_one₀ hpos]
  rw [map_inv₀] at hle
  calc (1 : _) = (valuation A.Fp x)⁻¹ * valuation A.Fp x := (inv_mul_cancel₀ hx0).symm
    _ ≤ valuation A.Fp (A.ιF y₀) * valuation A.Fp x := by gcongr
end Formalism.L2.SG.Pf.LocModel.LM
