-- Prove2me | solution 1 for GlobalTheory.Mean4O.An.QPolBd.qPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:15:04.760506+00:00
-- url     : https://prove2.me/submissions/2a910518-1c92-43bd-9127-a7c186d9e041

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] Man.top Man.cpt Man.t2 Man.ne
attribute [instance] Calc.grp Calc.mod
open GlobalTheory.Mean4O.An
variable {e : ℕ} {M : Man e} {ι : Type} [Fintype ι] {N : ℕ} (F : An M ι N) (j : ℕ)
omit [Fintype ι]
namespace GlobalTheory.Mean4O.An
namespace QPolBd
theorem _root_.solution {F : An M ι N} {d : ι → Fin N → ℝ} (h : F.QPolBd d) : F.QPol d := fun σ => by
  obtain ⟨h₁, -, L, s, g, h₂, h₃, h₄, ⟨n, m, W, h₅, -⟩, h₆⟩ := h σ
  refine ⟨h₁, 1, g, L, s, n, m, W, one_pos, h₂, h₃, h₄, h₅, fun j y hy w => (h₆ j y hy w).trans ?_⟩
  exact congrArg (levi · y w) (funext fun _ => congrArg (· + _) (one_mul _).symm)
end QPolBd
end GlobalTheory.Mean4O.An
