-- Prove2me | solution 1 for GlobalTheory.FrameCmp.exists_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:44:20.220396+00:00
-- url     : https://prove2.me/submissions/10ca3a4e-e621-4c24-8871-1e58afbb1423

import Mathlib
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_4d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoOfAmpleDeterminantFrames
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_e1.hex_82.Thm_GlobalTheory_FrameCmp_ev_cv
import Theorems.hex_5a.hex_e3.Thm_GlobalTheory_FrameCmp_exists_isVal
import Theorems.hex_26.hex_d4.Thm_GlobalTheory_FrameCmp_rel_of_lin
import Theorems.hex_08.hex_7d.Thm_GlobalTheory_FrameCmp_bas_of_basisAlong
import Theorems.hex_cc.hex_d5.Thm_GlobalTheory_FrameCmp_exists_lift_open
import Theorems.hex_0e.hex_32.Thm_GlobalTheory_FrameCmp_gs_topIso
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.FrameCmp
variable {Z : Scheme.{0}} (P : Probes Z)
variable {P} {R R' : Type} [CommRing R] [CommRing R'] {l m n : ℕ}
variable {x : Sp R ⟶ Z} {b : Fin n → P.F} {b' : Fin m → P.F} {b'' : Fin l → P.F}
open MonoidalCategory CartesianMonoidalCategory ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.LN TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
variable {Z Z₁ : Scheme.{0}}
variable {G : Over Z} {G₁ : Over Z₁} {L : LB G.left} {L₁ : LB G₁.left} {f : Z ⟶ Z₁} {φ : G.left ⟶ G₁.left}
  (w : LB.Iso L (L₁.pull φ)) {N n : ℕ}
variable {w} (hφ : IsPullback φ G.hom G₁.hom f) (hw : PGen w) (hL : L.IsLB) (hL₁ : L₁.IsLB)
include hφ hw hL hL₁
namespace GlobalTheory.FrameCmp
theorem _root_.solution (A : AmpFrames G₁ L₁ N) (hab : ∀ η : Z, GenPt η → f η ∈ abLocus G₁) :
    ∃ (θ : A.A.ι → Fin 1 → (probes G L).F) (v : A.A.ι → Fin A.n → (probes G L).F),
      (∀ (i : A.A.ι) (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ χ : Sp W ⟶ Z,
        (∀ q, f (χ q) ∈ A.A.U i) → (∀ q, GenPt ((jK W ≫ χ) q)) → Bas 1 χ (θ i) ∧ Bas N χ (v i)) ∧
      Tr A.A f A.r A.s θ v := by
  have mo : ∀ i, Mono (Over.mk (A.A.U i).ι).hom := fun i => inferInstanceAs (Mono (A.A.U i).ι)
  choose θ hθ using fun i => exists_isVal hw hL hL₁ (A.th i)
  choose v hv using fun i k => exists_isVal hw hL hL₁ (A.b i k)
  refine ⟨fun i _ => θ i, v, fun i W _ _ _ hW χ hχ hg => ?_, fun i j K _ x pt hi hj => ?_⟩
  · obtain ⟨χ₁, e⟩ := exists_lift_open (χ ≫ f) (A.A.U i) hχ
    obtain ⟨t₁, t₂⟩ := A.trait i W hW χ₁ (by
      rw [e]
      rintro _ ⟨q, rfl⟩
      exact hab _ (hg q))
    exact ⟨bas_of_basisAlong hφ hw hL hL₁ (fun _ => hθ i) χ e _ t₁, bas_of_basisAlong hφ hw hL hL₁ (hv i) χ e _ t₂⟩
  · obtain ⟨x', e⟩ := exists_lift_open (x ≫ f) (A.A.U i ⊓ A.A.U j) fun q => by
      rw [Subsingleton.elim (α := PrimeSpectrum K) q pt]; exact ⟨hi, hj⟩
    obtain ⟨c, M, t₁, t₂, t₃⟩ := A.trans i j
    let ρ : Γ((A.A.U i ⊓ A.A.U j).toScheme, ⊤) →+* (Sp K).presheaf.stalk pt := (ev (𝟙 (Sp K)) pt).comp (cv x')
    have R₁ := rel_of_lin (T' := Over.mk (A.A.U i ⊓ A.A.U j).ι) hφ hL₁ (b₁ := fun _ : Fin 1 => A.th i)
      (b₂ := fun _ : Fin 1 => A.th j) (Matrix.of fun _ _ => c.val) (fun _ => t₁) (fun _ => hθ i) (fun _ => hθ j) x x' e
    have R₂ := rel_of_lin (T' := Over.mk (A.A.U i ⊓ A.A.U j).ι) hφ hL₁ M.val t₂ (hv i) (hv j) x x' e
    refine ⟨_, _, Units.map ρ.toMonoidHom c, Units.map ρ.toMonoidHom (Matrix.GeneralLinearGroup.det M), R₁, R₂,
      congrArg (ev (𝟙 (Sp K)) pt) (Matrix.det_fin_one _), congrArg (ev (𝟙 (Sp K)) pt) ((cv x').map_det M.val).symm,
      Units.ext ?_⟩
    rw [← map_zpow, ← map_zpow, ← map_mul, ← gs_unit (x ≫ f) pt (A.A.U i ⊓ A.A.U j) ⟨hi, hj⟩, ← e, ← gs_topIso, t₃]
    exact ((ev_cv x' (𝟙 _) pt _).trans (by rw [Category.id_comp])).symm
end GlobalTheory.FrameCmp
