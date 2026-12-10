-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.EhatT_wh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:13:01.184511+00:00
-- url     : https://prove2.me/submissions/ead45367-f10f-4272-b725-b0e246665b7e

import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Definitions.hex_00.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopKeyFormSelfSoft
import Theorems.hex_b5.hex_1b.Thm_Formalism_MainNotions_ColumnSystems_Pf_EhatT_eq_sum
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_00.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_mul
import Theorems.hex_1a.hex_2a.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_pow
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_ColumnSystems_Pf_SoftOK_pow
import Theorems.hex_6f.hex_81.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_mul
import Theorems.hex_ef.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (wt : VarH X → ℕ) (n : ℕ) (x : X.TT) (P : ℕ) (h : ∀ a, wt ((x, true), a) + wt ((x, false), a) = n) :
    IsWeightedHomogeneous wt (EhatT O X x P) (P * n) := by
  rw [EhatT_eq_sum]
  refine IsWeightedHomogeneous.sum _ _ _ (fun a _ => ?_)
  have h1 := ((isWeightedHomogeneous_X (KK O) wt ((x, true), a)).mul
    (isWeightedHomogeneous_X (KK O) wt ((x, false), a))).pow P
  rwa [h a, smul_eq_mul] at h1
end Formalism.MainNotions.ColumnSystems.Pf
