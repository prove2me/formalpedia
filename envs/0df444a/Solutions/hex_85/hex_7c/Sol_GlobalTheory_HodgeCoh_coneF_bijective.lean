-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.coneF_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:34:04.1698+00:00
-- url     : https://prove2.me/submissions/a9a7ed29-1caa-4f01-b5d1-64f731c111b6

import Mathlib
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
import Theorems.hex_dc.hex_2a.Thm_GlobalTheory_HodgeCoh_compat_of_d_eq_zero
import Theorems.hex_d3.hex_55.Thm_GlobalTheory_HodgeCoh_BF_self
import Theorems.hex_af.hex_6b.Thm_GlobalTheory_HodgeCoh_eq_ofTop
import Theorems.hex_77.hex_ab.Thm_GlobalTheory_HodgeCoh_dTot_top
import Theorems.hex_45.hex_12.Thm_GlobalTheory_HodgeCoh_backOm_coneTerm
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_8f.hex_06.Thm_GlobalTheory_CechDR_SemiHom_mOm_dOm
import Theorems.hex_ae.hex_c3.Thm_GlobalTheory_CechDR_SemiHom_mOm_mOm
import Theorems.hex_98.hex_70.Thm_GlobalTheory_CechDR_SemiHom_of_algHom
import Theorems.hex_12.hex_ec.Thm_GlobalTheory_HodgeCoh_HypF_mk_eq_zero
import Theorems.hex_e0.hex_8e.Thm_GlobalTheory_HodgeCoh_HypF_mk_surjective
import Theorems.hex_8e.hex_73.Thm_GlobalTheory_HodgeCoh_Hyp_mk_eq_zero
import Theorems.hex_f3.hex_61.Thm_GlobalTheory_HodgeCoh_Hyp_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory KaehlerDifferential
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  {C : Type u} [Category.{v} C] {F : C ⥤ CommAlgCat.{0} R}
  (e : ∀ T : C, B →ₐ[R] F.obj T) (he : ∀ ⦃T T' : C⦄ (φ : T ⟶ T') (b : B), mp F φ (e T b) = e T' b)
variable {T₀ : C} (hb : Function.Bijective (e T₀))
include hb
namespace GlobalTheory.HodgeCoh
theorem _root_.solution (h : Limits.IsInitial T₀) (n : ℕ) : Function.Bijective (coneF e he n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun ω hω ↦ ?_, fun x ↦ ?_⟩
  · have h1 : ofTop F n (coneTerm e n ω.1) ∈ BF F n n := HypF.mk_eq_zero.1 hω
    rw [BF_self] at h1
    have h2 := (ofTop_same (coneTerm e n ω.1) (zero_add n)).symm.trans
      (congrFun (show ofTop F n (coneTerm e n ω.1) = 0 from h1) _)
    refine Subtype.ext ?_
    rw [← backOm_coneTerm e hb ω.1, h2]
    exact map_zero _
  · obtain ⟨c, rfl⟩ := HypF.mk_surjective F n n x
    have h1 := dH_lead F (zero_add n) c
    have h2 := (dTot_top c.1 (zero_add _)).symm.trans
      (congrFun (show dTot F n c.1 = 0 from c.2.2) _)
    refine ⟨⟨backOm e hb n (c.1 ⟨(0, n), zero_add n⟩ (ComposableArrows.mk₀ T₀)), ?_⟩, ?_⟩
    · refine (SemiHom.mOm_dOm _ _).symm.trans ?_
      have h3 : dOm R (F.obj T₀) n (c.1 ⟨(0, n), zero_add n⟩ (ComposableArrows.mk₀ T₀)) = 0 :=
        congrFun h2 (ComposableArrows.mk₀ T₀)
      exact (congrArg (backOm e hb (n + 1)) h3).trans (map_zero _)
    · refine congrArg (HypF.mk F n n) (Subtype.ext ?_)
      refine (congrArg (ofTop F n) (funext fun s ↦ ?_)).trans (eq_ofTop c.2.1).symm
      obtain ⟨T, rfl⟩ := s.mk₀_surjective
      refine Eq.trans ?_ (compat_of_d_eq_zero (OmF F n) h1 (h.to T))
      exact SemiHom.mOm_mOm _ (SemiHom.of_algHom (e T)) (semiHom_mp F (h.to T))
        (fun b ↦ (he (h.to T) _).symm.trans
          (congrArg (mp F (h.to T)) ((AlgEquiv.ofBijective _ hb).apply_symm_apply b))) _
end GlobalTheory.HodgeCoh
