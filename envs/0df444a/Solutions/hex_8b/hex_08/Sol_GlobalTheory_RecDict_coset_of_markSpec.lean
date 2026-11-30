-- Prove2me | solution 1 for GlobalTheory.RecDict.coset_of_markSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:34:05.020621+00:00
-- url     : https://prove2.me/submissions/cf7ecebc-53d0-4ee7-9bd1-266b8b728ce5

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_2d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ConjEquivApply
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_6c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ComponentAttainedAtBaseFrame
import Definitions.hex_72.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedPartsStatement
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingThird
import Theorems.hex_f6.hex_e1.Thm_GlobalTheory_RecDict_coset_fv_mulVec
import Theorems.hex_47.hex_a4.Thm_GlobalTheory_RecDict_coset_mulVec_mem_hat
import Theorems.hex_10.hex_8e.Thm_GlobalTheory_RecDict_coset_congr_hat
import Theorems.hex_ea.hex_8a.Thm_GlobalTheory_RecDict_coset_det_ne_zero
import Theorems.hex_0c.hex_8d.Thm_GlobalTheory_RecDict_coset_archM_mul
import Theorems.hex_de.hex_f9.Thm_GlobalTheory_RecDict_coset_archM_one
import Theorems.hex_e0.hex_e2.Thm_GlobalTheory_RecDict_coset_exists_rat
import Theorems.hex_9d.hex_41.Thm_GlobalTheory_RecDict_coset_latGHat
import Theorems.hex_16.hex_a3.Thm_GlobalTheory_RecDict_coset_unscale
import Theorems.hex_83.hex_ef.Thm_GlobalTheory_RecDict_coset_fin
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_a8.hex_95.Thm_GlobalTheory_AdLat_cap_fv_add
import Theorems.hex_4c.hex_43.Thm_GlobalTheory_AdLat_cap_fv_nsmul
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_20.hex_1d.Thm_GlobalTheory_RecDict_comp_latG
import Theorems.hex_29.hex_8b.Thm_GlobalTheory_T_adelicUnitary_exists_with_prescribed_parts
import Theorems.hex_3a.hex_81.Thm_P2M_GlobalTheory_AdLat_Half_fv_mem_hat__c076b46fc3eb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
open GlobalTheory GlobalTheory.RecDict
open scoped Matrix nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.RecDict
theorem _root_.solution (V : HSp D) {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
    {Xo : Moduli Dw l} {σ' : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (D.host.E →+* ℂ)} (F : FamilyUnif Xo σ' ty)
    {r : ℕ} (hr : V.rank = r) (M : GlobalTheory.FrameUnif.ModelsOf F r)
    (io : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E))
    (th : ∀ k, (M.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    (x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ) (hok : RecOK M V hr io th x₀)
    (Kf : Subgroup (GA D V)) (hK : KfHalf V Kf l.M (l.Mb.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E)))
    (h h' : GA D V) (p : Σ k, Frame (M.X k).Ψ r) (γ' : GL (Fin r) D.host.E) (hγ' : γ' ∈ (M.X p.1).Γ)
    (h1 : MarkSpec M V hr io th x₀ h p) (h2 : MarkSpec M V hr io th x₀ h' ⟨p.1, lact γ' p.2⟩) :
    ∃ γ ∈ GQ V, ∃ k ∈ Kf, h' = γ * h * k := by
  subst hr
  obtain ⟨k, x⟩ := p
  obtain ⟨hbase, hW, ⟨-, hrange⟩, -, hth, hx⟩ := hok
  obtain ⟨γ₁, hγ₁, hL₁, hm₁, hf₁⟩ := h1
  obtain ⟨γ₂, hγ₂, hL₂, hm₂, hf₂⟩ := h2
  have hΛ₁ : ((M.X k).Λ : Set (Fin V.rank → D.host.E)) = latG V (γ₁ * h) := hL₁.trans (Set.image_id _)
  have hΛ₂ : ((M.X k).Λ : Set (Fin V.rank → D.host.E)) = latG V (γ₂ * h') := hL₂.trans (Set.image_id _)
  have hT₁ : latGHat V (γ₁ * h) = AdLat.hat D.host.F ((M.X k).Λ : Set (Fin V.rank → D.host.E)) := by
    rw [coset_latGHat, hΛ₁]
  have hT₂ : latGHat V (γ₂ * h') = AdLat.hat D.host.F ((M.X k).Λ : Set (Fin V.rank → D.host.E)) := by
    rw [coset_latGHat, hΛ₂]
  obtain ⟨⟨hU, hst⟩, hhalf, -⟩ := (hbase.gam k γ').1 hγ'
  have hst' := ((M.X k).Γ_stab _ (inv_mem hγ')).2
  have hG : (M.X k).Gm = -V.gramᵀ := (hW k).1
  rw [hG] at hU
  obtain ⟨δ, hδ, hδf, hδa⟩ := coset_exists_rat V γ' hU
  refine ⟨γ₂⁻¹ * δ * γ₁, mul_mem (mul_mem (inv_mem hγ₂) hδ) hγ₁, (δ * (γ₁ * h))⁻¹ * (γ₂ * h'), ?_, by group⟩
  refine (hK _).2 ⟨((GlobalTheory.T.adelicUnitary_exists_with_prescribed_parts D V).2 (M.X k).Ψ (th k) (M.X k).cmType (hth k)).1 _ fun τ => ?_, fun b hb z hz => ?_⟩
  · have e₁ : mat x τ = archM V (th k τ) (γ₁ * h) * x₀ τ.1 := hf₁ τ
    have e₂ : γ'.1.map τ.1 * mat x τ = archM V (th k τ) (γ₂ * h') * x₀ τ.1 := hf₂ τ
    have hdet := coset_det_ne_zero _ _ _ _ (hx k τ.1 τ.2)
    have hu : IsUnit (x₀ τ.1) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    rw [e₁, ← hδa τ.1 _ (hth k τ), ← mul_assoc, ← coset_archM_mul] at e₂
    rw [coset_archM_mul, ← hu.mul_right_cancel e₂, ← coset_archM_mul, inv_mul_cancel, coset_archM_one]
  · have hδi : ((finHom V δ)⁻¹).1 = (γ'⁻¹).1.map (inclR (Af D.host.F)) := by
      apply Units.inv_eq_of_mul_eq_one_right
      rw [hδf, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    refine coset_unscale V _ l.M (inclR (F := D.host.F) (Af D.host.F) (b : D.host.E)) (fun z hz => ?_) z hz
    rw [coset_latGHat] at hz ⊢
    refine coset_congr_hat _ _ _ _ (fun v hv => ?_) z hz
    have hv' : v ∈ LinearMap.range io := by rw [hrange]; exact hv
    obtain ⟨a, rfl⟩ := hv'
    have hba : b • a ∈ l.Mb.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) • (⊤ : Submodule (𝓞 D.host.E) Dw.La) :=
      Submodule.smul_mem_smul hb Submodule.mem_top
    obtain ⟨w₁, hw₁, e₁⟩ := hm₁ _ hba
    obtain ⟨w₂, hw₂, e₂⟩ := hm₂ _ hba
    obtain ⟨c, e₃⟩ := hhalf (F.t k (b • a)) (by
      rw [map_smul]; exact Submodule.smul_mem_smul hb Submodule.mem_top)
    have ev : inclR (F := D.host.F) (Af D.host.F) (b : D.host.E) • AdLat.fv D.host.F (io a) =
        AdLat.fv D.host.F (io (b • a)) := by
      rw [map_smul]
      funext i
      exact (map_mul (inclR (F := D.host.F) (Af D.host.F)) _ _).symm
    rw [ev, map_mul, map_inv, map_mul]
    rw [hT₁] at hw₁
    rw [hT₂] at hw₂
    refine coset_fin _ (AdLat.hat D.host.F ((M.X k).Λ : Set (Fin V.rank → D.host.E))) _ _ _ l.M (fun w hw => ?_)
      (fun w hw => ?_) (fun w hw => ?_) (AdLat.fv D.host.F (M.φ k (F.t k (b • a)) : Fin V.rank → D.host.E)) _ w₁ w₂
      (AdLat.fv D.host.F (M.φ k c : Fin V.rank → D.host.E)) hw₁ hw₂ (AdLat.Half.fv_mem_hat' _ _ (M.φ k c).2)
      e₁ e₂ ?_
    · rw [← hT₁, ← SetLike.mem_coe, ((comp_latG D V).2.2 _).2] at hw
      exact hw
    · rw [hδf]
      exact coset_mulVec_mem_hat _ _ (fun y hy => (hst y).1 hy) w hw
    · rw [hδi]
      exact coset_mulVec_mem_hat _ _ (fun y hy => (hst' y).1 hy) w hw
    · rw [hδf, coset_fv_mulVec, e₃, AdLat.cap_fv_add, AdLat.cap_fv_nsmul]
end GlobalTheory.RecDict
