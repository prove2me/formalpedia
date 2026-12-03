-- Prove2me | solution 1 for GlobalTheory.SS.PowLocus.card_torsion_powLocus_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:56.091161+00:00
-- url     : https://prove2.me/submissions/d30343ec-c837-40a0-859d-151faccee439

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_66.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QuasiAffineSubgroupContainingTorusEqTorusStatement
import Definitions.hex_89.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AmpleCubPullAndPullPow
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_d1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionPullbackPowerLocusLe
import Theorems.hex_5b.hex_91.Thm_GlobalTheory_SS_PowLocus_card_torsion_le
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_SS_PowLocus_torus_torsion
import Theorems.hex_c9.hex_04.Thm_GlobalTheory_SS_PowLocus_exists_lift
import Theorems.hex_4b.hex_6e.Thm_GlobalTheory_SS_PowLocus_exists_finite_classes
import Theorems.hex_89.hex_dd.Thm_GlobalTheory_SS_PowLocus_exists_basicOpen_eq_of_pullPow
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_4f.hex_b9.Thm_GlobalTheory_QuasiAffineTorus_exists_lift
import Theorems.hex_ba.hex_14.Thm_GlobalTheory_ReducedSubgroup_exists_smooth_closed_subgroup
import Theorems.hex_83.hex_ad.Thm_GlobalTheory_SS_AmpSub_ampleCub_pull_and_pullPow
import Theorems.hex_fc.hex_0a.Thm_GlobalTheory_T_quasiAffine_subgroup_containing_torus_eq_torus
import Theorems.hex_c1.hex_8c.Thm_GlobalTheory_exists_neutralComponent
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_03.hex_76.Thm_GlobalTheory_splitTorus_properties
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.PowLocus
open GlobalTheory.AbLaw
namespace GlobalTheory.SS.PowLocus
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Over (Sp k)) [GrpObj G], SmConn G →  ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (B : Over (Sp k)) [GrpObj B] (i : splitTorus (Sp k) X ⟶ G) (q : G ⟶ B), IsQuot i q → IsAbelianScheme B → ∀ (L : LB G.left), AmpleCub G L → ∀ (F : G ⟶ G) (Q : ℕ), 2 ≤ Q → IsMonHom F → PullPow F.left L Q → i ≫ F = i ^ Q → ∃ C : ℕ, ∀ n, 1 ≤ n → Finite {x : (𝟙_ (Over (Sp k)) ⟶ G) // x ≫ F = x ^ Q ∧ x ^ n = 1} ∧ Nat.card {x : (𝟙_ (Over (Sp k)) ⟶ G) // x ≫ F = x ^ Q ∧ x ^ n = 1} ≤ C * n ^ Module.finrank ℤ X := by
  intro k _ _ G _ hG X _ _ _ B _ i q hq hB L hL F Q hQ hF hP hi
  obtain ⟨hc, hsm, hsep, hqc, hgc⟩ := id hG
  obtain ⟨hi₁, -, -, -, -, hpb, -⟩ := id hq
  have hcomm : ∀ a b : 𝟙_ (Over (Sp k)) ⟶ G, Commute a b := fun a b => mul_comm a b
  have hred₁ : IsReduced (𝟙_ (Over (Sp k))).left := inferInstanceAs (IsReduced (Sp k))

  let e := equalizer.ι F ((𝟙 G) ^ Q)
  have he : IsClosedImmersion e.left := isClosedImmersion_equalizer_ι_left _ _
  have hpw : ∀ {T : Over (Sp k)} (x : T ⟶ G), x ≫ (𝟙 G) ^ Q = x ^ Q := fun x => by
    rw [MonObj.comp_pow, Category.comp_id]
  have hin : ∀ {T : Over (Sp k)} (x : T ⟶ G), x ≫ F = x ^ Q → Set.range x.left ⊆ Set.range e.left := by
    intro T x hx
    rw [← equalizer.lift_ι (f := F) (g := (𝟙 G) ^ Q) x (hx.trans (hpw x).symm), Over.comp_left]
    rintro _ ⟨p, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ p).symm⟩
  have hout : ∀ {T : Over (Sp k)} [IsReduced T.left] (x : T ⟶ G),
      Set.range x.left ⊆ Set.range e.left → x ≫ F = x ^ Q := by
    intro T _ x hx
    obtain ⟨l, rfl⟩ := exists_lift e x hx
    refine Eq.trans ?_ (hpw _)
    rw [Category.assoc, Category.assoc, equalizer.condition]
  let C : Subgroup (𝟙_ (Over (Sp k)) ⟶ G) :=
    { carrier := {x | x ≫ F = x ^ Q}
      one_mem' := (MonObj.one_comp F).trans (one_pow Q).symm
      mul_mem' := fun {a b} ha hb => (MonObj.mul_comp a b F).trans
        ((congrArg₂ (· * ·) ha hb).trans ((hcomm a b).mul_pow Q).symm)
      inv_mem' := fun {a} ha => (GrpObj.inv_comp a F).trans
        ((congrArg (·⁻¹) ha).trans (inv_pow a Q).symm) }
  obtain ⟨N, _, ν, hν, hνc, hNs, hr⟩ := ReducedSubgroup.exists_smooth_closed_subgroup k G inferInstance C
    (Set.range e.left) e.left.isClosedEmbedding.isClosed_range fun x => ⟨hin x, hout x⟩
  have hNq : QuasiCompact N.hom := by rw [← Over.w ν]; infer_instance
  obtain ⟨N₀, _, μ₀, g, hμ, hμo, hμc, hgc₀, hsm₀, -⟩ := exists_neutralComponent k N hNs hNq
  have : Mono ν := Over.mono_of_mono_left ν
  have : Mono μ₀ := Over.mono_of_mono_left μ₀
  have hs₀ : Smooth N₀.hom := SmoothOfRelativeDimension.smooth g _
  have hN₀ : SmConn N₀ := by
    refine ⟨⟨?_⟩, hs₀, ?_, ?_, hgc₀⟩
    · rw [← cancel_mono (μ₀ ≫ ν), Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
        ← BraidedCategory.braiding_naturality, Category.assoc, IsCommMonObj.mul_comm]
    · rw [← Over.w (μ₀ ≫ ν), Over.comp_left]; infer_instance
    · rw [← Over.w (μ₀ ≫ ν), Over.comp_left]; infer_instance
  have hcl₀ : IsClosedImmersion (μ₀ ≫ ν).left := by rw [Over.comp_left]; infer_instance

  obtain ⟨-, -, -, -, -, -, hTi, -⟩ := (splitTorus_properties (Sp k)).1 X
  have hT : IsIntegral (splitTorus (Sp k) X).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (splitTorus (Sp k) X).hom
  obtain ⟨i₁, hi₁'⟩ := exists_lift ν i (hr ▸ hin i hi)
  have hone : (1 : 𝟙_ (Over (Sp k)) ⟶ _) ≫ i₁ = (1 : 𝟙_ (Over (Sp k)) ⟶ _) ≫ μ₀ := by
    rw [← cancel_mono ν, Category.assoc, hi₁', MonObj.one_comp, MonObj.one_comp, MonObj.one_comp]
  obtain ⟨i', hi'⟩ := exists_lift μ₀ i₁ ((isPreconnected_range i₁.left.continuous).subset_isClopen
    ⟨μ₀.left.isClosedEmbedding.isClosed_range, μ₀.left.isOpenEmbedding.isOpen_range⟩
    ⟨((1 : 𝟙_ (Over (Sp k)) ⟶ _) ≫ i₁).left (IsLocalRing.closedPoint k),
      ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩, by
        rw [hone]; exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩⟩)

  have hNl : IsLocallyNoetherian N.left := LocallyOfFiniteType.isLocallyNoetherian N.hom
  have hNr : IsReduced N₀.left := GlobalTheory.isReduced_of_smooth_of_isReduced N₀.hom
  have hF₀ : (μ₀ ≫ ν).left ≫ F.left = (μ₀ ≫ ν).left ≫ ((𝟙 G) ^ Q).left := by
    rw [← Over.comp_left, ← Over.comp_left, hpw]
    refine congrArg _ (hout _ ?_)
    rw [← hr, Over.comp_left]
    rintro _ ⟨p, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ p).symm⟩
  obtain ⟨hA, hB'⟩ := AmpSub.ampleCub_pull_and_pullPow (Sp k) G L hL
  obtain ⟨-, -, -, n, -, hamp⟩ := hA N₀ (μ₀ ≫ ν) inferInstance hcl₀
  have h₂ := hB' ((Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.isLocalRing)
    inferInstance Q
  have hqa : ∀ x : N₀.left, ∃ f : Γ(N₀.left, ⊤), x ∈ N₀.left.basicOpen f ∧
      IsAffineOpen (N₀.left.basicOpen f) := by
    intro x
    obtain ⟨s, hx, hs⟩ := hamp x
    obtain ⟨f, hf⟩ := exists_basicOpen_eq_of_pullPow hL.1 (μ₀ ≫ ν).left
      (by have : (2 : ℤ) ≤ Q := by exact_mod_cast hQ
          nlinarith) hP h₂ hF₀ n s
    exact ⟨f, hf ▸ hx, hf ▸ hs⟩
  have hK := GlobalTheory.T.quasiAffine_subgroup_containing_torus_eq_torus k G hG X B i q hq hB N₀ (μ₀ ≫ ν) i' hN₀ inferInstance hcl₀
    (by rw [← Category.assoc, hi', hi₁']) hqa

  have : CompactSpace N.left := QuasiCompact.compactSpace_of_compactSpace N.hom
  have : IsNoetherian N.left := {}
  obtain ⟨J, _, c, hc'⟩ := exists_finite_classes μ₀
  have hl : ∀ x : {x : 𝟙_ (Over (Sp k)) ⟶ G // x ≫ F = x ^ Q}, ∃ l, l ≫ ν = x.1 :=
    fun x => exists_lift ν x.1 (hr ▸ hin x.1 x.2)
  choose l hl using hl
  have : Mono i := ⟨fun a b h => hpb.hom_ext h (toUnit_unique _ _)⟩
  refine ⟨Nat.card J, fun r hr1 => ?_⟩
  obtain ⟨hfin, hle⟩ := torus_torsion k X r hr1
  obtain ⟨h3, h4⟩ := card_torsion_le hcomm
    (MonoidHom.mk' (fun t : 𝟙_ (Over (Sp k)) ⟶ splitTorus (Sp k) X => t ≫ i) fun a b => MonObj.mul_comp a b i)
    (fun a b h => (cancel_mono i).1 h) (fun x => x ≫ F = x ^ Q) (fun x => c (l x)) (fun x y h => by
      obtain ⟨z, hz⟩ := hc' _ _ h
      obtain ⟨t, ht⟩ := hK z
      refine ⟨t, ht.trans ?_⟩
      rw [← Category.assoc, hz, MonObj.mul_comp, GrpObj.inv_comp, hl, hl]) r
  exact ⟨h3, h4.trans (Nat.mul_le_mul_left _ hle)⟩
end GlobalTheory.SS.PowLocus
