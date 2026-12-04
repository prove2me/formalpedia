-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeParam.exists_map_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:34:24.124484+00:00
-- url     : https://prove2.me/submissions/3bc3d450-e65b-4ac9-8d22-68ec919d0cbc

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Theorems.hex_ad.hex_67.Thm_GlobalTheory_Pst_BridgeParam_map_zpow_apply
import Theorems.hex_66.hex_a4.Thm_GlobalTheory_Pst_BridgeParam_exists_isTwist
import Theorems.hex_9e.hex_8d.Thm_GlobalTheory_Pst_BridgeParam_conjD_surjective
import Theorems.hex_c2.hex_78.Thm_GlobalTheory_Pst_BridgeParam_conjD_phiD
import Theorems.hex_3b.hex_b0.Thm_GlobalTheory_Pst_BridgeParam_conjD_monD
import Theorems.hex_b0.hex_cd.Thm_GlobalTheory_Pst_BridgeParam_conjD_mulD
import Theorems.hex_31.hex_fa.Thm_GlobalTheory_Pst_BridgeParam_conjD_actD
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_dc.hex_81.Thm_GlobalTheory_Pst_BridgeInd_e_symm_conj
import Theorems.hex_7c.hex_12.Thm_GlobalTheory_Pst_BridgeInd_mem_GK_conj
import Theorems.hex_64.hex_96.Thm_GlobalTheory_Pst_BridgeInd_mem_Kur_iff
import Theorems.hex_fb.hex_fb.Thm_GlobalTheory_Pst_weilD_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.BridgeParam
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O O' : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [CommRing O'] [Algebra ℤ_[l] O'] [TopologicalSpace O']
  (B : LocBridge l E Ω (Dec (F := E) A) O) (B' : LocBridge l E Ω (Dec (F := E) A) O')
  (h : IsPlaceOver A w) (hj : Induces B) (hj' : Induces B')
namespace GlobalTheory.Pst.BridgeParam
theorem _root_.solution {L : Type} [Field L] [Algebra ℚ_[l] L] {V : Type} [AddCommGroup V] [Module L V]
    [Module ℚ_[l] V] [IsScalarTower ℚ_[l] L V]
    {ρ : Representation L ↥(GK B.Kw) V} {ρ' : Representation L ↥(GK B'.Kw) V} {g : GQ l}
    [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ)] [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ')]
    (hg : ∀ x, g (B.j x) = B'.j x) (hK : ∀ x, x ∈ B.Kw.1 ↔ g x ∈ B'.Kw.1)
    (hρ : ∀ (k : ↥(GK B.Kw)) (k' : ↥(GK B'.Kw)), (k' : GQ l) = g * k * g⁻¹ → ρ' k' = ρ k) :
    ∃ (S : ↥(Dpst P ρ) →ₗ[L] ↥(Dpst P ρ')) (a : L), a ≠ 0 ∧ Function.Surjective S ∧
      (∀ c x, S (mulD P ρ c x) = mulD P ρ' c (S x)) ∧
      (∀ σ x, S (weilD B h P ρ σ x) = weilD B' h P ρ' σ (S x)) ∧
      ∀ x, S (monD P ρ x) = a • monD P ρ' (S x) := by
  obtain ⟨T, h1, h2, h3, a, ha, h4⟩ := exists_isTwist P ρ' g⁻¹
  have hW : ∀ σ, (weilToGK B' h σ : GQ l) = g * (weilToGK B h σ : GQ l) * g⁻¹ := fun σ => by
    let k' : ↥(GK B'.Kw) := ⟨g * (weilToGK B h σ : GQ l) * g⁻¹, BridgeInd.mem_GK_conj hK (weilToGK B h σ).2⟩
    have e1 := BridgeInd.e_symm_conj B B' hg (weilToGK B h σ) k' rfl
    have e2 : B.e.symm (weilToGK B h σ) = Subgroup.inclusion (Weil_le_Dec h) σ := B.e.symm_apply_apply _
    rw [e2, MulEquiv.symm_apply_eq] at e1
    exact congrArg Subtype.val e1.symm
  let S : ↥(Dpst P ρ) →ₗ[L] ↥(Dpst P ρ') := (T : End L ↥(Dpst P ρ')).comp (conjD P hρ hK)
  have hS : ∀ x, S x = (T : End L ↥(Dpst P ρ')) (conjD P hρ hK x) := fun _ => rfl
  have hphi : ∀ x, S ((phiU P ρ : End L ↥(Dpst P ρ)) x) = (phiU P ρ' : End L ↥(Dpst P ρ')) (S x) := fun x => by
    rw [hS, hS, coe_phiU, coe_phiU, conjD_phiD]
    exact LinearMap.congr_fun h3.eq _
  refine ⟨S, a, ha, fun y => ?_, fun c x => ?_, fun σ x => ?_, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := conjD_surjective P hρ hK (((T⁻¹ : (End L ↥(Dpst P ρ'))ˣ) : End L ↥(Dpst P ρ')) y)
    refine ⟨x, ?_⟩
    rw [hS, hx, ← End.mul_apply, Units.mul_inv]
    rfl
  · let c' : ↥(MaximalUnramifiedExtension l) := ⟨g c, (BridgeInd.mem_Kur_iff g _).1 c.2⟩
    rw [hS, hS, conjD_mulD P hρ hK c c' rfl]
    exact LinearMap.congr_fun (h1 c' c (g.symm_apply_apply _)) _
  · have e1 : ∀ y, S (actD P ρ (weilToGK B h σ) y) = actD P ρ' (weilToGK B' h σ) (S y) := fun y => by
      rw [hS, hS, conjD_actD P hρ hK _ _ (hW σ)]
      exact LinearMap.congr_fun (h2 _).eq _
    rw [weilD_apply, weilD_apply, End.mul_apply, End.mul_apply, e1, map_zpow_apply S (phiU P ρ) (phiU P ρ') hphi]
  · rw [hS, hS, conjD_monD]
    exact LinearMap.congr_fun h4 _
end GlobalTheory.Pst.BridgeParam
