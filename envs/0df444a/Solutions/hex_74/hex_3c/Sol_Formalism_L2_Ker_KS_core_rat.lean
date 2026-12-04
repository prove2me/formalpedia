-- Prove2me | solution 1 for Formalism.L2.Ker.KS.core_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:02:33.405477+00:00
-- url     : https://prove2.me/submissions/5783ce67-6a1d-422a-a1c1-09c651bd5c7b

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_83.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NsmulRelIdxMem
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_c8.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_KapNon
import Theorems.hex_da.hex_51.Thm_Formalism_L2_Ker_KS_core_int
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
variable {F : Type} [NormedField F] [IsUltrametricDist F]
namespace Formalism.L2.Ker.KS
theorem _root_.solution [CharZero F] (p d : ℕ) [Fact p.Prime] (hd : d.Prime) (hJ : jacobiSym (-(d : ℤ)) p ≠ 1)
    (h1 : ∀ m : ℤ, ¬ (p : ℤ) ∣ m → ‖(m : F)‖ = 1) (hlt : ‖(p : F)‖ < 1) (r : F) (hr : r ^ 2 = -(d : F))
    (a b : ℚ) : ‖(a : F) + b * r‖ = ‖(a : F) - b * r‖ := by
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have ha : (a.den : F) ≠ 0 := Nat.cast_ne_zero.2 a.den_ne_zero
  have hb : (b.den : F) ≠ 0 := Nat.cast_ne_zero.2 b.den_ne_zero
  have e : ∀ σ : F, (a : F) + b * σ =
      (((a.num * b.den : ℤ) : F) + ((b.num * a.den : ℤ) : F) * σ) / ((a.den : F) * (b.den : F)) := by
    intro σ
    rw [Rat.cast_def a, Rat.cast_def b]
    push_cast
    field_simp
  have e2 : (a : F) - b * r =
      (((a.num * b.den : ℤ) : F) - ((b.num * a.den : ℤ) : F) * r) / ((a.den : F) * (b.den : F)) := by
    have := e (-r)
    rw [mul_neg, ← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at this
    exact this
  rw [e r, e2, norm_div, norm_div, core_int p d hd hJ h1 hlt hp0 r hr]
end Formalism.L2.Ker.KS
