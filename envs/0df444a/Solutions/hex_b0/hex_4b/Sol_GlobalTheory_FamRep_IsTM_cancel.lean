-- Prove2me | solution 1 for GlobalTheory.FamRep.IsTM.cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:56:27.878593+00:00
-- url     : https://prove2.me/submissions/ba8555db-897a-4a1d-85e2-d4b402f4da2c

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_0b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SurjectiveAppTopPullbackSndOfApp
import Definitions.hex_03.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppTopSurjective
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_71.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGrpPullbackOfLoc
import Theorems.hex_de.hex_fd.Thm_GlobalTheory_FamRep_lbIso_pull_pull
import Theorems.hex_42.hex_d2.Thm_GlobalTheory_FamRep_lbIso_pull
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.FamRep
variable {o : Type} [CommRing o] {S S' S'' : Scheme.{0}} {g k : ℕ} {J : Type} {b : TBase o k}
  {s : S ⟶ Sp o} {s' : S' ⟶ Sp o} {s'' : S'' ⟶ Sp o}
namespace GlobalTheory.FamRep
namespace IsTM
theorem _root_.solution {t'' : TObj g k J b s''} {t' : TObj g k J b s'} {t : TObj g k J b s} {f : S' ⟶ S} {f' : S'' ⟶ S'}
    {φ : t'.A.left ⟶ t.A.left} {ψ : t''.A.left ⟶ t.A.left} (h : IsTM t' t f φ) (n : IsTM t'' t (f' ≫ f) ψ) :
    ∃ φ', φ' ≫ φ = ψ ∧ IsTM t'' t' f' φ' := by
  have hp := h.1.1
  let F : t''.A.left ⟶ t'.A.left := hp.lift ψ (t''.A.hom ≫ f') (by rw [n.1.1.w, Category.assoc])
  have hF : F ≫ φ = ψ := hp.lift_fst _ _ _
  have hw : F ≫ t'.A.hom = t''.A.hom ≫ f' := hp.lift_snd _ _ _
  refine ⟨F, hF, h.1.cancel (by rw [hF]; exact n.1) hw, ?_, fun i => ?_, fun j => ?_⟩
  · have H := n.2.1
    rw [← hF] at H
    exact LBIso.trans t''.isLB (pull_isLB t.isLB _) (pull_isLB t'.isLB _) H
      (LBIso.trans (pull_isLB t'.isLB _) (pull_isLB (pull_isLB t.isLB _) _) (pull_isLB t.isLB _)
        (lbIso_pull h.2.1 F) (lbIso_pull_pull t.isLB φ F)).symm
  · apply hp.hom_ext
    · rw [Category.assoc, hF, n.2.2.1, Category.assoc, Category.assoc, h.2.2.1]
    · have a1 : (t''.pt i).left ≫ t''.A.hom = 𝟙 _ := Over.w _
      have a2 : (t'.pt i).left ≫ t'.A.hom = 𝟙 _ := Over.w _
      rw [Category.assoc, hw, ← Category.assoc, a1, Category.assoc, a2]; simp
  · apply hp.hom_ext
    · rw [Category.assoc, hF, n.2.2.2, Category.assoc, h.2.2.2, ← Category.assoc, hF]
    · rw [Category.assoc, hw, ← Category.assoc, Over.w, Category.assoc, Over.w, hw]
end IsTM
end GlobalTheory.FamRep
