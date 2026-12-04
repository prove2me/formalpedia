-- Prove2me | solution 1 for GlobalTheory.TranslateAdditive.exists_iso_of_cube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:57:39.282964+00:00
-- url     : https://prove2.me/submissions/b8cd07b7-9ef6-4639-a765-f809c22ca5bd

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_5c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TranslateDivAdditive
import Theorems.hex_fa.hex_c6.Thm_GlobalTheory_TranslateAdditive_exists_gen_additive
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.TranslateAdditive
namespace GlobalTheory.TranslateAdditive
theorem _root_.solution {S : Scheme.{0}} [Unique S] {G : Over S} [GrpObj G] [IsCommMonObj G] {L : LB G.left}
    (hL : L.IsLB) (t : LB.Gen (Theta G L)) (ht : t.IsGen) (x : 𝟙_ (Over S) ⟶ G) :
    ∃ w : LB.Iso
      ((LB.LinComb L (K := Fin 2) ![(lift (toUnit G ≫ x) (𝟙 G) ≫ μ[G]).left, 𝟙 G.left] ![1, -1]).pull μ[G].left)
      (tw ((LB.LinComb L (K := Fin 2) ![(lift (toUnit G ≫ x) (𝟙 G) ≫ μ[G]).left, 𝟙 G.left] ![1, -1]).pull
          (fst G G).left)
        ((LB.LinComb L (K := Fin 2) ![(lift (toUnit G ≫ x) (𝟙 G) ≫ μ[G]).left, 𝟙 G.left] ![1, -1]).pull
          (snd G G).left) 1), w.IsGen := by
  let χ : Fin 2 → ((𝟙_ (Over S)).left ⟶ G.left) := ![x.left, (1 : 𝟙_ (Over S) ⟶ G).left]
  choose i hi using fun k => exists_chart hL (χ k (default : S))
  have e : ∀ k, (![(toUnit (G ⊗ G) ≫ x).left, (1 : G ⊗ G ⟶ G).left] k) = (toUnit (G ⊗ G)).left ≫ χ k := by
    intro k
    fin_cases k
    · rfl
    · show _ = (toUnit (G ⊗ G) ≫ (1 : 𝟙_ (Over S) ⟶ G)).left
      rw [MonObj.comp_one]; rfl
  obtain ⟨u, hu⟩ := exists_gen_additive hL t ht (toUnit (G ⊗ G) ≫ x) (fst G G) (snd G G) i (fun k z => by
    rw [e k]
    have h : (toUnit (G ⊗ G)).left z = (default : S) := Subsingleton.elim (α := S) _ _
    exact (congrArg (fun s => χ k s ∈ L.U (i k)) h).mpr (hi k))
  have key : ∀ b : G ⊗ G ⟶ G, ∀ k, (![((toUnit (G ⊗ G) ≫ x) * b).left, b.left] k) =
      b.left ≫ ![(lift (toUnit G ≫ x) (𝟙 G) ≫ μ[G]).left, 𝟙 G.left] k := by
    intro b k
    fin_cases k
    · show _ = (b ≫ ((toUnit G ≫ x) * 𝟙 G)).left
      rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit]; rfl
    · exact (Category.comp_id _).symm
  have hμ : fst G G * snd G G = μ[G] := by
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  refine gen_chartPull (chartPullTw L _ (chartPullOut L _ _ _ _ fun k => ?_) (chartPullOut L _ _ _ _ (key _))
    (chartPullOut L _ _ _ _ (key _))) u hu
  rw [_root_.mul_assoc, hμ]
  exact key _ k
end GlobalTheory.TranslateAdditive
