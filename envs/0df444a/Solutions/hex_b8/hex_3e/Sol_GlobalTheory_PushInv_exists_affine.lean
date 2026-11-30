-- Prove2me | solution 1 for GlobalTheory.PushInv.exists_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:33:53.731642+00:00
-- url     : https://prove2.me/submissions/093142df-ba18-4411-a218-8c29331c375b

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
import Theorems.hex_19.hex_22.Thm_GlobalTheory_PushInv_stalk_inj
import Theorems.hex_f9.hex_fb.Thm_GlobalTheory_PushInv_gm_comp
import Theorems.hex_72.hex_1f.Thm_GlobalTheory_PushInv_mem_chart
import Theorems.hex_ac.hex_64.Thm_GlobalTheory_PushInv_gm_lpow
import Theorems.hex_cc.hex_4e.Thm_GlobalTheory_PushInv_w_snd
import Theorems.hex_4e.hex_a7.Thm_GlobalTheory_PushInv_range_snd
import Theorems.hex_c9.hex_51.Thm_GlobalTheory_PushInv_gs_fst
import Theorems.hex_a6.hex_61.Thm_GlobalTheory_PushInv_fromSpec_bij
import Theorems.hex_ac.hex_ec.Thm_GlobalTheory_LBGerm_gs_secOn
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.PushInv
open LBGerm
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] (L : LB A.left)
variable {A L} {V : S.Opens} {θ : ∀ i, Γ(A.left, A.hom ⁻¹ᵁ V ⊓ L.U i)}
namespace GlobalTheory.PushInv
theorem _root_.solution (H : IsBasisOn A L V θ) {W W₀ : S.Opens} (hW : IsAffineOpen W) (hWV : W ≤ V) (h₀ : W ≤ W₀)
    {s : ∀ i, Γ(A.left, A.hom ⁻¹ᵁ W₀ ⊓ L.U i)} (hs : s ∈ secOn L (A.hom ⁻¹ᵁ W₀)) :
    ∃ a : Γ(S, W), ∀ (g : A.left) i, A.hom g ∈ W → g ∈ L.U i →
      gs (𝟙 _) g _ (s i) = gs A.hom g W a * gs (𝟙 _) g _ (θ i) := by
  let q : Spec (CommRingCat.of Γ(S, W)) ⟶ S := hW.fromSpec
  let T : Over S := Over.mk q
  haveI : IsOpenImmersion T.hom := inferInstanceAs (IsOpenImmersion hW.fromSpec)
  haveI : IsOpenImmersion (snd T A).left := inferInstanceAs (IsOpenImmersion (pullback.snd T.hom A.hom))
  have hz : ∀ z, A.hom ((snd T A).left z) ∈ W := fun z => by
    rw [← Scheme.Hom.comp_apply, w_snd, Scheme.Hom.comp_apply]; exact fromSpec_le hW trivial
  have le : ∀ j : Fin 1 → L.ι, (LPow A L (1 : ℕ) T).U j ≤ (snd T A).left ⁻¹ᵁ (A.hom ⁻¹ᵁ W₀ ⊓ L.U (j 0)) :=
    fun j z h => ⟨h₀ (hz z), (mem_chart A L T _ z j).1 h⟩
  have v : ∀ (j : Fin 1 → L.ι) z, z ∈ (LPow A L (1 : ℕ) T).U j →
      gs (𝟙 _) z _ (((snd T A).left.appLE _ _ (le j)).hom (s (j 0))) =
        ((snd T A).left.stalkMap z).hom (gs (𝟙 _) _ _ (s (j 0))) := fun j z h => by
    rw [gs_appLE _ _ _ (le j) (𝟙 _) z h, Category.id_comp]
    exact gs_stalkMap _ z (A.hom ⁻¹ᵁ W₀ ⊓ L.U (j 0)) (le j h) _
  let s' : LB.Sec (LPow A L (1 : ℕ) T) := secOfGerm (fun j => ((snd T A).left.appLE _ _ (le j)).hom (s (j 0)))
    fun z i j hi hj => by
      rw [v i z hi, v j z hj, gm_lpow A L T (𝟙 _) z i j hi hj, Category.id_comp,
        gs_secOn hs _ (i 0) (j 0) (h₀ (hz z)) (le i hi).2 (le j hj).2, map_mul,
        ← gm_comp _ (𝟙 _) z (L.U (i 0) ⊓ L.U (j 0)) ⟨(le i hi).2, (le j hj).2⟩, Category.comp_id]
  obtain ⟨r, hr⟩ := (H Γ(S, W) q (hW.range_fromSpec.le.trans hWV)).1 s'
  obtain ⟨a, rfl⟩ := (fromSpec_bij hW).2 r
  refine ⟨a, fun g i hg hi => ?_⟩
  obtain ⟨z, rfl⟩ : g ∈ Set.range (snd T A).left := by
    rw [range_snd]
    exact hW.range_fromSpec.ge hg
  apply stalk_inj (snd T A).left z
  rw [map_mul, ← gs_stalkMap _ z (A.hom ⁻¹ᵁ V ⊓ L.U i) ⟨hWV hg, hi⟩]
  exact ((v (fun _ => i) z ((mem_chart A L T _ z _).2 hi)).symm.trans (hr z i hi)).trans
    (congrArg (· * _) (gs_fst T W (fromSpec_le hW) a z))
end GlobalTheory.PushInv
