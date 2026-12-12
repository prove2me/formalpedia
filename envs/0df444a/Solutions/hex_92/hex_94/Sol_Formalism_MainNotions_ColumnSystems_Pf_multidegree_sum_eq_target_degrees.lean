-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.multidegree_sum_eq_target_degrees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T08:53:52.709385+00:00
-- url     : https://prove2.me/submissions/0cd3b85f-fec2-4fbe-ae08-36b429354504

import Definitions.hex_29.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnWordMemPolynomialsOfDegree
import Definitions.hex_50.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RigFactorWeightedHomogeneousLetter
import Theorems.hex_ad.hex_6c.Thm_Formalism_MainNotions_ColumnSystems_Pf_soft_height_bound_segment_power
import Theorems.hex_7d.hex_6f.Thm_Formalism_MainNotions_ColumnSystems_Pf_rig_factor_weighted_homogeneous_letter
import Theorems.hex_f9.hex_d3.Thm_Formalism_MainNotions_ColumnSystems_Pf_balanced_word_homogeneous
import Theorems.hex_8b.hex_b5.Thm_Formalism_MainNotions_ColumnSystems_Pf_column_word_mem_polynomials_of_degree
import Theorems.hex_49.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iff
import Theorems.hex_69.hex_5d.Thm_Formalism_MainNotions_ColumnSystems_Pf_softMk
import Theorems.hex_4a.hex_74.Thm_Formalism_MainNotions_ColumnSystems_Pf_symPolBL
import Theorems.hex_66.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_sym_family_eq_sigma_product
import Theorems.hex_aa.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_sym_family_word_ne_zero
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
theorem _root_.solution (l : X.TT × Bool) : ((∑ j, L.jp j * dgH (topEnd X j) l) + multideg (rig L (fun j => (Cs j).a0) j0) l) +
      ((∑ j, ∑ a, (Cs j).dgC a l) + ((∑ j, ∑ i, L.lv j i * (l2P C0 CE1 CE2 mu X β j i * dgH (l2x C0 CE1 CE2 mu X β j i) l)) +
      ∑ a, multMk X β a * dgMk C0 CE1 CE2 X a l)) = hhDegs X.TT X.aT X.bT l := by
  have hp : 0 < X.p := by have := hD.2.1; omega
  have h := wh_total (wL X l) (rig_factor_weighted_homogeneous_letter (O := O) L (fun j => (Cs j).a0) j0 l)
    (sC := fun j a => l2sC Cs j a) (dC := fun j a => (Cs j).dgC a l)
    (fun j a => mem_Pol_iff.1 ((Cs j).polC a) l)
    (fun j i => mem_Pol_iff.1 (soft_height_bound_segment_power (C0 := C0) (CE1 := CE1) (CE2 := CE2) (mu := mu) (β := β) S hS j i).sgPol l)
    (fun a => mem_Pol_iff.1 (softMk (O := O) S hS hD h2 C0 CE1 CE2 a).sgPol l) L.lv (multMk X β)
  rw [sym_family_eq_sigma_product Cs j0 Std hStd stdEq] at h
  exact IsWeightedHomogeneous.inj_right (sym_family_word_ne_zero hp L G hG0 Std hStd) h
    (mem_Pol_iff.1 (symPolBL h2 β hβ _ (balanced_word_homogeneous L G (column_word_mem_polynomials_of_degree Cs))) l)
end Formalism.MainNotions.ColumnSystems.Pf
