-- Prove2me | solution 1 for GlobalTheory.MarkDict.markSpec_mul_inf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:23:26.786479+00:00
-- url     : https://prove2.me/submissions/7e2e58a5-ee2d-4138-afd0-1b83f3a3e0d9

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_4c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedParts
import Definitions.hex_6c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ComponentAttainedAtBaseFrame
import Definitions.hex_ad.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReindexUnitary
import Definitions.hex_92.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecondStatement
import Definitions.hex_1c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingThirdStatement
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingFourth
import Theorems.hex_f8.hex_1a.Thm_GlobalTheory_MarkDict_archM_mul
import Theorems.hex_b4.hex_9a.Thm_GlobalTheory_MarkDict_orth_mem_dom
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
open GlobalTheory GlobalTheory.MarkDict
theorem solution {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
    {Xo : Moduli Dw l} {σ' : KA l →+* ℂ} {g : ℕ} {ty : Fin g → (D.host.E →+* ℂ)} {F : FamilyUnif Xo σ' ty} {r : ℕ}
    (M : GlobalTheory.FrameUnif.ModelsOf F r) (V : HSp D) (hr : V.rank = r)
    (io : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E))
    (th : ∀ k, (M.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    (x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ) (hx : ∀ k, IsOrthogonalFrame (M.X k) x₀)
    (h h' : GA D V) (hh' : h' ∈ GinfC V) (p : Σ k, Frame (M.X k).Ψ r) (hp : MarkSpec M V hr io th x₀ h p) :
    MarkSpec M V hr io th x₀ (h * h')
      ⟨p.1, rmul p.2 (archMat V th hr (fun c (τ : (M.X c).Ψ) => (x₀ τ.1 : Fin r → Fin r → ℂ)) h' p.1)⟩ := by
  obtain ⟨γ, hγ, h1, h2, h3⟩ := hp
  have hf : finHom V (γ * (h * h')) = finHom V (γ * h) := by
    rw [← mul_assoc, map_mul (finHom V) (γ * h), (show finHom V h' = 1 from hh'), mul_one]
  have hg : gLat V (γ * (h * h')) = gLat V (γ * h) := by unfold gLat; rw [hf]
  have hl : latG V (γ * (h * h')) = latG V (γ * h) := by unfold latG; rw [hg]
  have hl' : latGHat V (γ * (h * h')) = latGHat V (γ * h) := by unfold latGHat; rw [hg]
  refine ⟨γ, hγ, ?_, ?_, fun τ => ?_⟩
  · rw [hl]; exact h1
  · rw [hl', hf]; exact h2
  · have hd : IsUnit (x₀ τ.1).det := isUnit_iff_ne_zero.2 (orth_mem_dom (M.X p.1) x₀ (hx p.1) τ).1
    show mat p.2 τ * ((x₀ τ.1)⁻¹ * Matrix.reindex (finCongr hr) (finCongr hr) (archM V (th p.1 τ) h') * x₀ τ.1) = _
    rw [h3 τ, ← mul_assoc γ, archM_mul V _ (γ * h) h']
    simp only [Matrix.reindex_apply, ← Matrix.submatrix_mul_equiv _ _ _ (finCongr hr).symm _, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ hd]
