-- Prove2me | solution 1 for GlobalTheory.ResidueTensorRank.finrank_pushout_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:38:53.640957+00:00
-- url     : https://prove2.me/submissions/9b304ab3-7330-4e79-bc4e-9b03abd59cde

import Mathlib
import Definitions.hex_72.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankTensorResidueDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open GlobalTheory GlobalTheory.ResidueTensorRank
namespace GlobalTheory.ResidueTensorRank
theorem _root_.solution {K A B P : CommRingCat.{0}} (hK : IsField K) (hA : IsField A) (a : K ⟶ A) (b : K ⟶ B)
    (i : A ⟶ P) (j : B ⟶ P) (h : IsPushout a b i j) :
    @Module.finrank A P _ _ i.hom.toModule = @Module.finrank K B _ _ b.hom.toModule := by
  letI := hK.toField
  letI := hA.toField
  algebraize [a.hom, b.hom, i.hom, j.hom, (a ≫ i).hom]
  haveI : IsScalarTower K A P := .of_algebraMap_eq' rfl
  haveI : IsScalarTower K B P := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have hp : Algebra.IsPushout K A B P := CommRingCat.isPushout_iff_isPushout.mp h
  exact hp.out.finrank_eq
end GlobalTheory.ResidueTensorRank
