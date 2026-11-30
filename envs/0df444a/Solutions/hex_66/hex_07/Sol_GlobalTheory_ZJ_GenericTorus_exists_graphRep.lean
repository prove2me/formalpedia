-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericTorus.exists_graphRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:39:36.45754+00:00
-- url     : https://prove2.me/submissions/619b5a16-7589-4b26-9ddc-c6ae076ea4f2

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusKernelGenericFibre
import Theorems.hex_0b.hex_95.Thm_GlobalTheory_ZJ_GenericTorus_exists_zeroScheme
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_40.hex_d8.Thm_GlobalTheory_ZJ_SplitPull_appLE_appLE_top
import Theorems.hex_86.hex_ac.Thm_GlobalTheory_ZJ_SplitPull_appTop_appLE
import Theorems.hex_03.hex_76.Thm_GlobalTheory_splitTorus_properties
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericTorus
open GlobalTheory.ZJ.SplitPull
namespace GlobalTheory.ZJ.GenericTorus
theorem _root_.solution {S : Scheme.{0}} [IsAffine S] {G : Over S} [GrpObj G] [LocallyOfFiniteType G.hom]
    (C : Charts G.left) {d : ℕ} (a : {i // C.wt i = C.c₀}) (j : Fin d → C.I) (he : ⊤ ≤ eSec G ⁻¹ᵁ C.W a) :
    ∃ (K₀ K₁ : Over S) (_ : IsAffine K₀.left) (_ : IsAffine K₁.left) (_ : LocallyOfFiniteType K₀.hom)
      (_ : LocallyOfFiniteType K₁.hom) (κ : K₀ ⟶ G) (p : K₁ ⟶ K₀) (u : K₁ ⟶ splitTorus S (Fin d → ℤ)),
      GraphRep C a j κ p u := by
  let ε : C.I → Γ(S, ⊤) := fun i => ((eSec G).appLE (C.W a) ⊤ he).hom (C.r a i)
  have h1 : ∀ Y : Over S, ⊤ ≤ (1 : Y ⟶ G).left ⁻¹ᵁ C.W a := fun Y => by
    rw [one_left_eq]
    exact fun x _ => he (Set.mem_univ _)
  have hε : ∀ (Y : Over S) (h₁ : ⊤ ≤ (1 : Y ⟶ G).left ⁻¹ᵁ C.W a) (i : C.I),
      ((1 : Y ⟶ G).left.appLE _ ⊤ h₁).hom (C.r a i) = Y.hom.appTop.hom (ε i) :=
    fun Y h₁ i => (appTop_appLE Y.hom (eSec G) _ (one_left_eq Y) _ he h₁ _).symm
  obtain ⟨Z₀, _, z₀, _, hz₀⟩ := exists_zeroScheme G.left (C.W a) (C.aff a)
    fun i : {i // C.wt i = C.c₀} => C.r a i.1 - (G.hom.appLE ⊤ (C.W a) le_top).hom (ε i.1)
  let K₀ : Over S := Over.mk (z₀ ≫ G.hom)
  let κ : K₀ ⟶ G := Over.homMk z₀ rfl
  have hK₀ : IsAffine K₀.left := ‹IsAffine Z₀›
  have fK₀ : LocallyOfFiniteType K₀.hom := inferInstanceAs (LocallyOfFiniteType (z₀ ≫ G.hom))
  have hκ : ⊤ ≤ κ.left ⁻¹ᵁ C.W a := ((hz₀ _ z₀).2 ⟨𝟙 _, (Category.id_comp _).symm⟩).1
  let T := splitTorus S (Fin d → ℤ)
  have fT : LocallyOfFinitePresentation T.hom := ((splitTorus_properties S).1 (Fin d → ℤ)).2.1
  have hP : IsAffine (K₀ ⊗ T).left := inferInstanceAs (IsAffine (pullback K₀.hom T.hom))
  have fP : LocallyOfFiniteType (K₀ ⊗ T).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst K₀.hom T.hom ≫ K₀.hom))
  obtain ⟨Z₁, _, z₁, _, hz₁⟩ := exists_zeroScheme (K₀ ⊗ T).left ⊤ (isAffineOpen_top _)
    fun n : Fin d => (fst K₀ T).left.appTop.hom ((κ.left.appLE _ ⊤ hκ).hom (C.r a (j n))) -
      (snd K₀ T).left.appTop.hom (charUnit S (Fin d → ℤ) (Pi.single n 1)).val * (K₀ ⊗ T).hom.appTop.hom (ε (j n))
  let K₁ : Over S := Over.mk (z₁ ≫ (K₀ ⊗ T).hom)
  let v : K₁ ⟶ K₀ ⊗ T := Over.homMk z₁ rfl
  have mκ : Mono κ := Over.mono_of_mono_left κ (hk := inferInstanceAs (Mono z₀))
  have mv : Mono v := Over.mono_of_mono_left v (hk := inferInstanceAs (Mono z₁))
  have lift₀ : ∀ {Z : Scheme.{0}} {A : Over S} (z : Z ⟶ A.left) (Y : Over S) (k : Y ⟶ A),
      (∃ l, k.left = l ≫ z) ↔ ∃ l : Y ⟶ Over.mk (z ≫ A.hom), k = l ≫ Over.homMk z rfl := by
    intro Z A z Y k
    constructor
    · rintro ⟨l, hl⟩
      refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.hom) hl.symm)).trans (Over.w k)
    · rintro ⟨l, rfl⟩
      exact ⟨l.left, rfl⟩
  refine ⟨K₀, K₁, hK₀, ‹IsAffine Z₁›, fK₀, inferInstanceAs (LocallyOfFiniteType (z₁ ≫ (K₀ ⊗ T).hom)), κ,
    v ≫ fst _ _, v ≫ snd _ _, mκ, fun Y k => ?_, fun Y m m' h h' => ?_, fun Y l s => ?_⟩
  · refine Iff.trans ?_ ((hz₀ _ k.left).trans (lift₀ z₀ Y k))
    constructor
    · rintro ⟨h, h₁, hh⟩
      refine ⟨h, fun i => ?_⟩
      rw [map_sub, hh i.1 i.2, hε, appLE_appLE_top _ _ _ (Over.w k), sub_self]
    · rintro ⟨h, hh⟩
      refine ⟨h, h1 Y, fun i hi => ?_⟩
      have := hh ⟨i, hi⟩
      rw [map_sub, appLE_appLE_top _ _ _ (Over.w k), sub_eq_zero] at this
      rw [hε, this]
  · rw [← cancel_mono v]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h) (by simpa using h')
  · have e : (∃ m : Y ⟶ K₁, lift l s = m ≫ v) ↔ ∃ m : Y ⟶ K₁, m ≫ v ≫ fst _ _ = l ∧ m ≫ v ≫ snd _ _ = s := by
      refine exists_congr fun m => ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
      · rw [← Category.assoc, ← h, lift_fst]
      · rw [← Category.assoc, ← h, lift_snd]
      · exact CartesianMonoidalCategory.hom_ext _ _ (by simpa using h.1.symm) (by simpa using h.2.symm)
    refine Iff.trans ?_ (((hz₁ _ (lift l s).left).trans (lift₀ z₁ Y (lift l s))).trans e)
    have c : ∀ {A : Scheme.{0}} (g : (K₀ ⊗ T).left ⟶ A) (g' : Y.left ⟶ A) (_ : (lift l s).left ≫ g = g')
        (h : ⊤ ≤ (lift l s).left ⁻¹ᵁ ⊤) (x : Γ(A, ⊤)),
        ((lift l s).left.appLE ⊤ ⊤ h).hom (g.appTop.hom x) = g'.appTop.hom x := by
      intro A g g' hg h x
      subst hg
      erw [Scheme.Hom.appLE_eq_app]
      rw [Scheme.Hom.comp_appTop]
      rfl
    have c₁ : (lift l s).left ≫ (fst K₀ T).left = l.left := by rw [← Over.comp_left, lift_fst]
    have c₂ : (lift l s).left ≫ (snd K₀ T).left = s.left := by rw [← Over.comp_left, lift_snd]
    have hl : ⊤ ≤ (l ≫ κ).left ⁻¹ᵁ C.W a := fun x _ => hκ (Set.mem_univ _)
    constructor
    · intro hh
      refine ⟨(Scheme.Hom.preimage_top _).ge, fun n => ?_⟩
      rw [map_sub, map_mul, c _ _ c₁, c _ _ c₂, c _ _ (Over.w (lift l s)),
        appTop_appLE l.left κ.left (l ≫ κ).left rfl _ hκ hl, hh n hl (h1 Y), hε, sub_self]
    · rintro ⟨h, hh⟩ n h' h₁
      have := hh n
      rw [map_sub, map_mul, c _ _ c₁, c _ _ c₂, c _ _ (Over.w (lift l s)),
        appTop_appLE l.left κ.left (l ≫ κ).left rfl _ hκ h', sub_eq_zero] at this
      rw [hε, this]
end GlobalTheory.ZJ.GenericTorus
