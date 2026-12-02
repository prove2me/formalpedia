-- Prove2me | solution 1 for LateralTheory.E.TruncationInclusionIso.Trunc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:39:17.636845+00:00
-- url     : https://prove2.me/submissions/3e3a8fd9-bd31-4afd-b2ca-a156dffae6da

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Definitions.hex_fc.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_Truncation
import Theorems.hex_04.hex_fd.Thm_P2M_LateralTheory_E_TruncationInclusionIso_truncData__fd9af3d361ba
import Theorems.hex_61.hex_77.Thm_P2M_LateralTheory_E_TruncationInclusionIso_relK_of_square__8c4536b3f8be
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_48.hex_f7.Thm_LateralTheory_E_TruncPf_pull_bij_of_iso
import Theorems.hex_a5.hex_2a.Thm_LateralTheory_E_TruncPf_relK_of_isZero
import Theorems.hex_d2.hex_ef.Thm_LateralTheory_E_TruncPf_relK_of_square
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf LateralTheory.E.TruncPf
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncationInclusionIso
variable (R : Type) [CommRing R] (F : Shv R)
namespace LateralTheory.E.TruncationInclusionIso
theorem _root_.solution (hB : TruncBij) : LateralTheory.E.FiltPf.Trunc := by
  intro R _ F K L f n hz
  obtain ⟨P, K', L', f', g, h, hb, w, hiso, hzero⟩ := truncData' R f n hz
  refine ⟨P, K', L', f', hb, fun hp p => ?_, relK_of_square' R F f f' g h w n
    (hB R F g n fun q hq => (hiso q hq).1) (hB R F h n fun q hq => (hiso q hq).2)⟩
  by_cases hq : -(n + 1) ≤ -(p : ℤ)
  · have := (hiso _ hq).1
    have := (hiso _ hq).2
    refine relK_of_square R F (pieceC R f' p) (pieceC R f p)
      ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) (-(p : ℤ))).map (g.f _))
      ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) (-(p : ℤ))).map (h.f _)) ?_ n
      (fun m _ => pull_bij_of_iso R F _ m) (fun m _ => pull_bij_of_iso R F _ m) (hp p)
    simp only [pieceC, ← Functor.map_comp]
    congr 1
    have := congrArg (fun φ => HomologicalComplex.Hom.f φ (-(p : ℤ))) w
    simp only [HomologicalComplex.comp_f] at this
    exact this.symm
  · exact relK_of_isZero R F _ n
      (Functor.map_isZero _ (hzero _ (by omega)).1) (Functor.map_isZero _ (hzero _ (by omega)).2)
end LateralTheory.E.TruncationInclusionIso
