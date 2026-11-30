-- Prove2me | solution 1 for GlobalTheory.exists_local_section_ne_zero_on_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:59:23.617432+00:00
-- url     : https://prove2.me/submissions/e96eb5f1-5746-4b22-85e3-eb78c91f33dd

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfNormOneGenerators
import Definitions.hex_6e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalSectionNeZeroOnFibres
import Theorems.hex_f1.hex_82.Thm_GlobalTheory_ThetaLocal_exists_local_section
import Theorems.hex_48.hex_b9.Thm_GlobalTheory_ThetaLocal_exists_rational_section
import Theorems.hex_bb.hex_a1.Thm_GlobalTheory_ZJ_AddExt_isIntegral_and_normal
import Theorems.hex_5f.hex_23.Thm_GlobalTheory_ZJ_AddExt_isPullback_a
import Theorems.hex_b4.hex_c5.Thm_GlobalTheory_ZJ_Core_isPullback_a
import Theorems.hex_c0.hex_de.Thm_GlobalTheory_jacobson_closedPoints_tools_int
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory
open ThetaLocal NormGlue
namespace GlobalTheory
theorem _root_.solution : ∀ (C : Core) (L : C.Law) (T : C.Theta) (Om : Set C.G.toScheme) (ν), IsOpen Om → T.Norms Om ν → L.CompanionTheory Om → (∃ (M : LB C.G.toScheme) (w : LB.Iso (M.pull C.a) T.L.L) (D : M.ι → C.A.left.Opens), M.IsLB ∧ w.IsGen ∧ (∀ i, (D i : Set C.A.left).Nonempty) ∧ ∀ (p : ℕ) [Fact p.Prime] (x : Sp (PadicAlgCl p) ⟶ C.A.left) (i : M.ι) (j : T.L.L.ι), IntAt C.a (M.U i) x → Set.range x ⊆ T.L.L.U j → Set.range x ⊆ D i → ‖valF x _ (w.s (j, fun _ => i)).val‖ * ν p x j = 1) → ∃ M : LB C.G.toScheme, M.IsLB ∧ LBIso (M.pull C.a) T.L.L ∧ ∀ z : C.Z, ∃ (N : C.Z.Opens) (σ : LB.Sec (M.pull (C.GG.hom ⁻¹ᵁ N).ι)), z ∈ N ∧ ∀ z' ∈ N, ∃ x ∈ Out.nonzeroLocus σ, C.GG.hom ((C.GG.hom ⁻¹ᵁ N).ι x) = z' := by
  rintro C L T Om ν hOm hν hS ⟨M, w, D, hM, hw, hD, hn⟩
  refine ⟨M, hM, ⟨w, hw⟩, fun z => ?_⟩
  obtain ⟨E, t, hE, hne, ht, hδ⟩ := exists_rational_section T Om ν hν M w D hw hD hn
  have hA := C.isPullback_a
  have := L.smooth
  have : Smooth C.GG.hom := SmoothOfRelativeDimension.smooth C.g _
  obtain ⟨hI, hN, -⟩ := AddExt.isIntegral_and_normal C
    (pullback.map C.A.hom C.A.hom C.GG.hom C.GG.hom C.a C.a C.U.ι hA.w.symm hA.w.symm)
    ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hI' : IsIntegral (pullback C.GG.hom C.GG.hom) := hI
  have := C.lft
  have := C.flat
  obtain ⟨-, -, -, hcl, -⟩ := GlobalTheory.jacobson_closedPoints_tools_int C.G.toScheme (C.GG.hom ≫ C.π)
  obtain ⟨x₀, hx₀, hsp, -⟩ := hcl (C.e z) PEmpty (fun k => k.elim) ⊤ trivial
  have hz : z ⤳ C.GG.hom x₀ := by
    have e : C.GG.hom (C.e z) = z := congrArg (fun s : C.Z ⟶ C.Z => s z) C.e_sec
    exact e ▸ hsp.map C.GG.hom.continuous
  obtain ⟨N, b, c, K, _, s, x, b', c', hx, hb, -, H⟩ := hS x₀ hx₀
  let k : Sp K := IsLocalRing.closedPoint K
  have h₁ : x.left k = x₀ := by
    have : x.left k ∈ Set.range x.left := ⟨k, rfl⟩
    rwa [hx] at this
  have h₂ : N.ι (s k) = C.GG.hom x₀ := by
    rw [← h₁]
    exact (congrArg (fun q : Sp K ⟶ C.Z => q k) (Over.w x)).symm
  have h₃ : b.left (s k) ∈ Om := by
    have := H b' (by simp) ⟨k, rfl⟩
    rw [hb] at this
    exact this
  obtain ⟨i₀, hi₀⟩ := exists_chart hM (b.left (s k))
  let W : C.G.toScheme.Opens := ⟨Om, hOm⟩ ⊓ M.U i₀
  let b₀ : N.toScheme ⟶ C.G.toScheme := b.left
  have hb₀ : b₀ ≫ C.GG.hom = N.ι := Over.w b
  let N' : C.Z.Opens := N.ι ''ᵁ (b₀ ⁻¹ᵁ W)
  have le : N' ≤ N := N.ι_image_le _
  obtain ⟨σ, hσ⟩ := exists_local_section (pullback.fst C.GG.hom C.GG.hom) (pullback.snd C.GG.hom C.GG.hom)
    (pullback.fst C.GG.hom C.GG.hom ≫ C.GG.hom ≫ C.π) hN C.GG.hom (IsPullback.of_hasPullback _ _) M E hE hne t ht
    Om hδ W i₀ inf_le_right (fun _ h => h.1) ⟨_, h₃, hi₀⟩ N' (C.Z.homOfLE le ≫ b₀)
    (by rw [Category.assoc, hb₀, Scheme.homOfLE_ι]) (by
      intro v
      have e : N.ι (C.Z.homOfLE le v) = N'.ι v :=
        congrArg (fun q : N'.toScheme ⟶ C.Z => q v) (Scheme.homOfLE_ι _ le)
      exact (N.ι.preimage_image_eq (b₀ ⁻¹ᵁ W)).le (show N.ι (C.Z.homOfLE le v) ∈ N' from e ▸ v.2))
  exact ⟨N', σ, hz.mem_open N'.isOpen ⟨s k, ⟨h₃, hi₀⟩, h₂⟩, hσ⟩
end GlobalTheory
