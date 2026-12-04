-- Prove2me | solution 1 for GlobalTheory.ProjFlat.projRep_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:42:29.69749+00:00
-- url     : https://prove2.me/submissions/28eea195-0346-4aa1-ad0c-7913a37fc05e

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFla
import Theorems.hex_fd.hex_cc.Thm_GlobalTheory_ProjFlat_formIdeal_le_ker_pt_iff
import Theorems.hex_f7.hex_a4.Thm_GlobalTheory_ProjFlat_vanish_iff
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
open GlobalTheory GlobalTheory.ProjFlat
open MvPolynomial TopologicalSpace GlobalTheory.ProjSpace GlobalTheory.ProjQuot GlobalTheory.QCoh.Qcqs
variable {R A : Type} [CommRing R] [CommRing A] {n : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type} (e : σ ≃ Fin (n + 1)) (I : Ideal (MvPolynomial σ R))
namespace GlobalTheory.ProjFlat
theorem _root_.solution (hI : ∀ F ∈ I, ∀ t, homogeneousComponent t F ∈ I) :
    ProjRep I (emb e I ≫ PSpace.str R n) ((O1 R n).pull (emb e I))
      (fun a => Cartier.secPull (coord R n (e a)) (emb e I)) := by
  refine ⟨LB.isLB_pull (O1_isLB R n) _, fun R' _ β x v hx h => ?_, fun R' _ β v hv h => ?_⟩
  · obtain ⟨hv, hp⟩ := (ProjCoord.secCoord_iff e _ β x ((Category.assoc _ _ _).trans hx) v).1 h
    refine ⟨ProjCoord.range_comp_symm e v ▸ hv, (vanish_iff e I hI β v).1 ?_⟩
    rw [← formIdeal_le_ker_pt_iff _ β _ hv, ← hp]
    exact (Scheme.IdealSheafData.ker_subschemeι _).ge.trans (x.le_ker_comp _)
  · have hv' : Ideal.span (Set.range (v ∘ e.symm)) = ⊤ := by rwa [ProjCoord.range_comp_symm]
    have hle : (emb e I).ker ≤ (pt β _ hv').ker := (Scheme.IdealSheafData.ker_subschemeι _).le.trans
      ((formIdeal_le_ker_pt_iff _ β _ hv').2 ((vanish_iff e I hI β v).2 h))
    have hl := IsClosedImmersion.lift_fac (emb e I) _ hle
    have hs : (IsClosedImmersion.lift (emb e I) _ hle ≫ emb e I) ≫ PSpace.str R n = spMap β := by
      rw [hl, pt_str]
    refine ⟨_, ⟨(Category.assoc _ _ _).symm.trans hs, (ProjCoord.secCoord_iff e _ β _ hs v).2 ⟨hv', hl⟩⟩,
      fun x hx => ?_⟩
    obtain ⟨_, hp⟩ := (ProjCoord.secCoord_iff e _ β x ((Category.assoc _ _ _).trans hx.1) v).1 hx.2
    rw [← cancel_mono (emb e I), hl, hp]
end GlobalTheory.ProjFlat
