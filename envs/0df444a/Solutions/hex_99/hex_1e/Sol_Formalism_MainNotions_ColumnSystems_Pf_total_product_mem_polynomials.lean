-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.total_product_mem_polynomials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:42:00.867898+00:00
-- url     : https://prove2.me/submissions/6270d794-d95d-47af-a440-acc7730033d1

import Definitions.hex_29.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnWordMemPolynomialsOfDegree
import Definitions.hex_50.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RigFactorWeightedHomogeneousLetter
import Theorems.hex_7d.hex_6f.Thm_Formalism_MainNotions_ColumnSystems_Pf_rig_factor_weighted_homogeneous_letter
import Theorems.hex_92.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_multidegree_sum_eq_target_degrees
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_25.hex_cd.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_pow
import Theorems.hex_1a.hex_2a.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_pow
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_ColumnSystems_Pf_SoftOK_pow
import Theorems.hex_ef.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_pow
import Theorems.hex_6d.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_fMk_pol
import Theorems.hex_14.hex_9c.Thm_Formalism_MainNotions_ColumnSystems_Pf_hTop_pol
import Theorems.hex_49.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iff
import Theorems.hex_74.hex_3f.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_congr
import Theorems.hex_a0.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_total
import Theorems.hex_79.hex_39.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_mem_Pol_iff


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
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} {L : LvDat C0 CE1 CE2 mu X β}
  {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)}
variable (S : UniformizedDVR X.p O) (hS : S.SqP) (hD : D1num X) (h2 : 2 ≤ numSeg X.TT)
  (hβ : ∀ j, BLk C0 Cde CE1 CE2 X E j (β j))
  (Cs : ∀ j, ColSys C0 CE1 CE2 X O S.w mu β L j (G j)) (hG0 : ∀ j, G j ≠ 0) (j0 : Fin (numSeg X.TT)) (Std : MonH X)
  (hStd : (monomial Std (1 : KK O) : RHH O X) = ∏ j, L.stdPoly O j)
  (stdEq : Std = rig L (fun j => (Cs j).a0) j0 +
      ((∑ j, ∑ a, (Cs j).pl a) + ∑ a, multMk X β a • aMk C0 CE1 CE2 X a))
include hS hD h2 hβ hG0 hStd stdEq
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : l2sR O L (fun j => (Cs j).a0) j0 * ((∏ j, ∏ a, (Cs j).fC a) *
      ((∏ j, ∏ i, (hTop O X (l2x C0 CE1 CE2 mu X β j i) ^ l2P C0 CE1 CE2 mu X β j i) ^ L.lv j i) *
        ∏ a, fMk O C0 CE1 CE2 X a ^ multMk X β a)) ∈
    Pol (KK O) (ι := X.TT × Bool) (X.m + 1) (hhDegs X.TT X.aT X.bT) := by
  refine mem_Pol_iff.2 fun l => wh_congr (wh_total (wL X l) (rig_factor_weighted_homogeneous_letter (O := O) L (fun j => (Cs j).a0) j0 l)
    (sC := fun j a => (Cs j).fC a) (dC := fun j a => (Cs j).dgC a l)
    (fun j a => mem_Pol_iff.1 ((Cs j).fPol a) l)
    (dH := fun j i => l2P C0 CE1 CE2 mu X β j i * dgH (l2x C0 CE1 CE2 mu X β j i) l)
    (fun j i => ?_) (fun a => mem_Pol_iff.1 (fMk_pol C0 CE1 CE2 a) l) L.lv (multMk X β))
    (multidegree_sum_eq_target_degrees S hS hD h2 hβ Cs hG0 j0 Std hStd stdEq l)
  have := (mem_Pol_iff.1 (hTop_pol (O := O) (l2x C0 CE1 CE2 mu X β j i)) l).pow (l2P C0 CE1 CE2 mu X β j i)
  rwa [smul_eq_mul] at this
end Formalism.MainNotions.ColumnSystems.Pf
