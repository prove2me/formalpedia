-- Prove2me | solution 1 for Formalism.L2.Col.hermForm_lastVector_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:18:38.563408+00:00
-- url     : https://prove2.me/submissions/b92ca5af-5e0d-434c-ac7e-d391d1f324c3

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Definitions.hex_84.hex_ab.Def_Formalism_LocalToGlobal_Columns_TiedXpB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_f7.hex_20.Thm_Formalism_L2_Col_rf_hform_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
variable (c₀ : DiaG X.E (Pr.vT u))
namespace Formalism.L2.Col
theorem _root_.solution (x : Fin n → X.E) :
    hform (hc.sig : X.E →+* X.E) (1 : Matrix (Fin n) (Fin n) X.E)
      (Pi.single (lastIdx n) (algebraMap (𝓞 X.E) X.E (Pr.piT u))) x =
      star (algebraMap (𝓞 X.E) X.E (Pr.piT u)) * x (lastIdx n) := by
  refine (rf_hform_one (X := X) _ _).trans ?_
  rw [hStd_apply, Finset.sum_eq_single (lastIdx n)]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
end Formalism.L2.Col
