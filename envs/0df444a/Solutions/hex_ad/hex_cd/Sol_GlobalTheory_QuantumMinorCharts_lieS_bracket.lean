-- Prove2me | solution 1 for GlobalTheory.QuantumMinorCharts.lieS_bracket
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:37:31.865864+00:00
-- url     : https://prove2.me/submissions/8022a104-7dfd-4d62-9d91-2f4719390537

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_7a.hex_c7.Thm_GlobalTheory_QuantumMinorCharts_chart_lieD
import Theorems.hex_40.hex_4d.Thm_GlobalTheory_QuantumMinorCharts_contDiffAt_chart
import Theorems.hex_53.hex_d8.Thm_GlobalTheory_QuantumMinorCharts_inv_nhds
import Theorems.hex_34.hex_57.Thm_GlobalTheory_QuantumMinorCharts_isUnit_oneL
import Theorems.hex_9b.hex_ef.Thm_GlobalTheory_QuantumMinorCharts_one_mulL
import Theorems.hex_5f.hex_9d.Thm_GlobalTheory_QuantumMinorCharts_rmul_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
section Lie
open GlobalTheory.CuspRep NumberField
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem lieD_lieD (φ : Sm E a) (g : GA E a) (X Y : Lie E a) :
    lieD X (lieD Y φ.1) g = fderiv ℝ (fderiv ℝ (chart φ.1 g)) (oneL E a) X Y + lieD (mulL X Y) φ.1 g := by
  have h1 : chart (lieD Y φ.1) g =ᶠ[nhds (oneL E a)] fun x => fderiv ℝ (chart φ.1 g) x (rmul Y x) := by
    filter_upwards [inv_nhds (isUnit_oneL (E := E) (a := a))] with x hx
    exact chart_lieD φ g Y hx
  have hd : DifferentiableAt ℝ (fderiv ℝ (chart φ.1 g)) (oneL E a) :=
    ((contDiffAt_chart φ g isUnit_oneL).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := (hd.hasFDerivAt.clm_apply (rmul Y).hasFDerivAt).fderiv
  show fderiv ℝ (chart (lieD Y φ.1) g) (oneL E a) X = _ + fderiv ℝ (chart φ.1 g) (oneL E a) (mulL X Y)
  rw [h1.fderiv_eq, h2]
  simp [rmul_apply, one_mulL, add_comm]
end Lie
end GlobalTheory.QuantumMinorCharts
end
end
section
noncomputable section
namespace GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
section Lie
open GlobalTheory.CuspRep NumberField
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem lie_bracket (X Y : Lie E a) :
    lie E a X * lie E a Y - lie E a Y * lie E a X = lie E a (mulL X Y) - lie E a (mulL Y X) := by
  ext φ g
  show lieD X (lieD Y φ.1) g - lieD Y (lieD X φ.1) g = lieD (mulL X Y) φ.1 g - lieD (mulL Y X) φ.1 g
  have hs : IsSymmSndFDerivAt ℝ (chart φ.1 g) (oneL E a) :=
    (contDiffAt_chart φ g isUnit_oneL).isSymmSndFDerivAt (by simp)
  rw [lieD_lieD, lieD_lieD, hs X Y]
  abel
end Lie
end GlobalTheory.QuantumMinorCharts
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
open GlobalTheory.CuspRep NumberField
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem solution (i j k l : Fin a) (c d : Cinf E) :
    lieS E a i j c * lieS E a k l d - lieS E a k l d * lieS E a i j c =
      (if j = k then lieS E a i l (c * d) else 0) - (if l = i then lieS E a k j (c * d) else 0) := by
  have key : ∀ (i j k l : Fin a) (c d : Cinf E), lie E a (mulL (Matrix.single i j c) (Matrix.single k l d)) =
      if j = k then lieS E a i l (c * d) else 0 := by
    intro i j k l c d
    split_ifs with h
    · subst h
      exact congrArg (lie E a) (Matrix.single_mul_single_same c i j l d)
    · exact (congrArg (lie E a) (Matrix.single_mul_single_of_ne c i j k h d)).trans (map_zero _)
  have := lie_bracket (E := E) (a := a) (Matrix.single i j c) (Matrix.single k l d)
  rw [key, key, mul_comm d c] at this
  exact this
