-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.C_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:41:01.241291+00:00
-- url     : https://prove2.me/submissions/7676ce88-08d9-49f0-a378-fbb09f9ab048

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_30.hex_fe.Thm_Formalism_MainNotions_PrimeDegreeVariant_nbar_pos
import Theorems.hex_99.hex_d4.Thm_Formalism_MainNotions_PrimeDegreeVariant_nonemptyS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Y : Prov D X) (C : ℝ) (h0 : RowsExistSmall X) (h51 : GoodTypeGLattice Y) (hTt : adm3_alt Y) (h3 : PointsLemma Y C) :
    0 ≤ C := by
  obtain ⟨lab, hl, hgd⟩ := hTt
  obtain ⟨s⟩ := nonemptyS Y h0 h51
  have h := (h3 lab hl s (hgd s)).2
  have hr : 0 < D.R.r := by
    unfold Ranks.r
    have := D.R.two_le_m
    omega
  have hf : 0 < D.R.f := by
    unfold Ranks.f Ranks.n
    have := D.R.m_le_f
    have := D.R.two_le_m
    omega
  have hm : (0 : ℝ) < ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_min (D.host.g_prime 0).pos (D.host.g_prime 1).pos)
  have hpos : 0 < frg D * nbar D := by
    refine mul_pos ?_ (nbar_pos D)
    unfold frg
    exact div_pos (mul_pos (Nat.cast_pos.mpr hf) (Nat.cast_pos.mpr hr)) hm
  have habs := abs_nonneg ((nS Y.T Y.Ps s : ℝ) - nbar D)
  by_contra hneg
  push_neg at hneg
  nlinarith [mul_neg_of_neg_of_pos hneg hpos]
end Formalism.MainNotions.PrimeDegreeVariant
