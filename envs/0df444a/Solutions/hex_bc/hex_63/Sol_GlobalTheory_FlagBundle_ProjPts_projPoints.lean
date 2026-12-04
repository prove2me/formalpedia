-- Prove2me | solution 1 for GlobalTheory.FlagBundle.ProjPts.projPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:20:23.396578+00:00
-- url     : https://prove2.me/submissions/aacf89bc-0855-4963-9efa-33c6fb563b9a

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_0a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjectiveBundlePointsOfRationalModel
import Theorems.hex_a7.hex_a0.Thm_GlobalTheory_FlagBundle_ProjPts_exists_affine_basis
import Theorems.hex_68.hex_e2.Thm_GlobalTheory_FlagBundle_ProjPts_exists_point
import Theorems.hex_b8.hex_0d.Thm_GlobalTheory_FlagBundle_ProjPts_ext_of_val
import Theorems.hex_38.hex_e3.Thm_GlobalTheory_FlagBundle_ProjPts_val_eq_of_adjoin
import Theorems.hex_06.hex_3f.Thm_GlobalTheory_FlagBundle_ProjPts_exists_ringHom
import Theorems.hex_7a.hex_f2.Thm_GlobalTheory_FlagBundle_ProjPts_div_of_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_c5.hex_77.Thm_GlobalTheory_ZH_RatModel_IsHom_val_comp
import Theorems.hex_87.hex_7b.Thm_GlobalTheory_ZH_RatModel_div_genericPoint
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_ZH_RatModel_range_eq_singleton
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_8d.hex_ba.Thm_ReciprocityTheory_AnForm_R_val_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.ProjPts
open GlobalTheory.ZH.RatModel GlobalTheory.Points
variable {F Ω Ω' : Type} [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
  {M : RatModel F Ω} {M' : RatModel F Ω'} {φ : Ω →ₐ[F] Ω'} {f : M'.Z ⟶ M.Z}
variable {K : Type} [Field K]
namespace GlobalTheory.FlagBundle.ProjPts
theorem _root_.solution {J : Type} [Fintype J] [DecidableEq J] {EE : M.Lat J} {s : J → Ω'}
    (H : ProjBundle M EE M' φ f s) : ProjPoints M EE M' φ f s := by
  refine ⟨H.hom, fun z' B _ hB => ?_, fun K _ x B hB hE c hc => ?_⟩
  · obtain ⟨W, hW, hz, hE⟩ := exists_affine_basis EE B hB
    exact (H.chart W B hW ⟨_, hz⟩ hE).1 z' hz
  obtain ⟨W, hW, hz, hEW⟩ := exists_affine_basis EE B hE
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  replace hi : c i ≠ 0 := hi
  obtain ⟨hti, hind⟩ := H.gen B hB i
  obtain ⟨U, hU, hUeq, hR⟩ := (H.chart W B hW ⟨_, hz⟩ hEW).2 i hti
  set t := (B.map φ).mulVec s with ht
  have hmem : ∀ z', z' ∈ U ↔ f z' ∈ W ∧ M'.Div t i z' := fun z' => Set.ext_iff.1 hUeq z'
  have hne : (U : Set M'.Z).Nonempty := by
    refine ⟨genericPoint M'.Z, (hmem _).2 ⟨?_, div_genericPoint hti⟩⟩
    rw [← M'.pt_apply (IsLocalRing.closedPoint Ω')]
    have e : (M'.pt ≫ f) (IsLocalRing.closedPoint Ω') ∈ W := by
      rw [H.hom]
      exact M.top_le_preimage_pt ⟨_, hz⟩ (x := spMap φ.toRingHom (IsLocalRing.closedPoint Ω')) trivial
    exact e
  let v : M.ringOn W →+* K := (valHom x _ (range_eq_singleton x (IsLocalRing.closedPoint K))).comp
    (Subalgebra.inclusion (ringOn_le_O hz)).toRingHom
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_ringHom (M.ringOn W) _ hind (M'.ringOn U) hR (by
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · exact Or.inl (by rw [hj]; exact div_self hti)
    · exact Or.inr ⟨⟨j, hj⟩, rfl⟩) v fun j => c j.1 / c i
  obtain ⟨p, hp, hv⟩ := exists_point hU hne ψ
  have hφ : ∀ a ∈ M.ringOn W, φ a ∈ M'.ringOn U := fun a ha =>
    hR ▸ Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  have hcomp : ∀ q : Sp K ⟶ M'.Z, q (IsLocalRing.closedPoint K) ∈ U → ∀ a ∈ M.ringOn W,
      M.val (q ≫ f) a = M'.val q (φ a) := fun q hq a ha =>
    H.hom.val_comp q _ (ringOn_le_O ((hmem _).1 hq).1 ha)
  have hpf : p ≫ f = x := by
    refine ext_of_val hW ((hmem _).1 hp).1 hz fun a ha => ?_
    exact (hcomp p hp a ha).trans ((hv ⟨_, hφ a ha⟩).trans (hψ₁ ⟨a, ha⟩ _))
  have hrat : ∀ j, M'.val p (t j / t i) = c j / c i := fun j => by
    by_cases hj : j = i
    · rw [hj, div_self hti, div_self hi, RatModel.val_one]
    · have hm : t j / t i ∈ M'.ringOn U := hR ▸ Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
      exact (hv ⟨_, hm⟩).trans (hψ₂ ⟨j, hj⟩ hm)
  refine ⟨p, ⟨hpf, i, ((hmem _).1 hp).2, fun j => by rw [hrat, mul_div_cancel₀ _ hi]⟩, ?_⟩
  rintro q ⟨hqf, k, hk, hq⟩
  obtain ⟨hd, hqr⟩ := div_of_ne_zero hi hk hq
  have hqU : q (IsLocalRing.closedPoint K) ∈ U := (hmem _).2 ⟨by rw [← hqf] at hz; exact hz, hd⟩
  have hb : ∀ a ∈ M.ringOn W, M'.val q (φ a) = M'.val p (φ a) := fun a ha => by
    rw [← hcomp q hqU a ha, ← hcomp p hp a ha, hqf, hpf]
  refine ext_of_val hU hqU hp (val_eq_of_adjoin hqU hp hR (fun a => ?_) ?_)
  · rw [← φ.commutes]
    exact hb _ (Subalgebra.algebraMap_mem _ a)
  · rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · exact hb a ha
    · exact (hqr j).trans (hrat j).symm
end GlobalTheory.FlagBundle.ProjPts
