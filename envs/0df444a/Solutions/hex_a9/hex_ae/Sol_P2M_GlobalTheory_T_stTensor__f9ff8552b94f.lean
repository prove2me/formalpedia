-- Prove2me | solution 1 for P2M_GlobalTheory_T_stTensor__f9ff8552b94f
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:36:46.75227+00:00
-- url     : https://prove2.me/submissions/398a1fb9-59d2-44a5-b5d3-1558e33b8cff

import Mathlib
import Definitions.hex_8f.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StTensor
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_5d.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StTensorStatement
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_AdelicU_mem_levelOff
import Theorems.hex_32.hex_30.Thm_GlobalTheory_AutFunCompare_HA_ext
import Theorems.hex_be.hex_97.Thm_GlobalTheory_AutFunCompare_infTens_ext
import Theorems.hex_3b.hex_24.Thm_GlobalTheory_AutFunCompare_mat_mapH
import Theorems.hex_d0.hex_3b.Thm_GlobalTheory_AutMult_continuous_embPl
import Theorems.hex_fa.hex_bc.Thm_GlobalTheory_AutMult_projPl_embPl_ne
import Theorems.hex_6e.hex_e0.Thm_GlobalTheory_CompanionTheory_RestT_IsOpFam_adjoint_eq
import Theorems.hex_e4.hex_3f.Thm_GlobalTheory_CompanionTheory_RestT_commute_embPl
import Theorems.hex_90.hex_b4.Thm_GlobalTheory_CompanionTheory_RestT_embPl_mem_levelOff
import Theorems.hex_b4.hex_dc.Thm_GlobalTheory_CompanionTheory_RestT_eventually_line
import Theorems.hex_2e.hex_ff.Thm_GlobalTheory_CompanionTheory_RestT_exists_finset_projPl_mem
import Theorems.hex_78.hex_8d.Thm_GlobalTheory_CompanionTheory_RestT_exists_fixed_of_finset
import Theorems.hex_9d.hex_52.Thm_GlobalTheory_CompanionTheory_RestT_exists_good
import Theorems.hex_92.hex_90.Thm_GlobalTheory_CompanionTheory_RestT_exists_isRestrTensor
import Theorems.hex_e1.hex_84.Thm_GlobalTheory_CompanionTheory_RestT_exists_levelOff_fixed
import Theorems.hex_bb.hex_87.Thm_GlobalTheory_CompanionTheory_RestT_projPl_eq_one_of_mem_levelOff
import Theorems.hex_3e.hex_0c.Thm_GlobalTheory_PlaceGen_levelOff_anti
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct Matrix RestrictedProduct
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField E]
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Lemmas
omit [NumberField E]
end Lemmas
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Subgroups
omit [NumberField E]
variable {σ J}
end Subgroups
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
omit [NumberField F] [NumberField E]
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Lemmas
omit [NumberField E]
end Lemmas
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Subgroups
omit [NumberField E]
variable {σ J}
end Subgroups
end GlobalTheory.AdelicU
end
end
section
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.AutMult
section Hom
variable {G G' H H' K K' : Type} [Group G] [Group G'] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
variable {π : G →* (H →L[ℂ] H)} {π' : G →* (H' →L[ℂ] H')} {ρ : G →* (K →L[ℂ] K)} {ρ' : G →* (K' →L[ℂ] K')}
  {U U' W : Submodule ℂ K} {T T' : H →L[ℂ] K}
variable [TopologicalSpace G]
end Hom
end GlobalTheory.AutMult
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Lemmas
omit [NumberField E]
end Lemmas
end GlobalTheory.AdelicU
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Lemmas
omit [NumberField E]
end Lemmas
end GlobalTheory.AdelicU
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Mult MeasureTheory IsDedekindDomain
open NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Mem.Th
open Formalism.MainNotions.KudlaSiegelWeil (Restr)
open GlobalTheory.PRep (smoothPart smoothRep IsSmooth IsAdmissible fixed)
open GlobalTheory.Orb (dsRep TypeDataG)
open scoped TensorProduct ComplexConjugate InnerProductSpace
namespace GlobalTheory.AutMult
section Places
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
end Places
end GlobalTheory.AutMult
end
end
section
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.AutMult
section Hom
variable {G G' H H' K K' : Type} [Group G] [Group G'] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
variable {π : G →* (H →L[ℂ] H)} {π' : G →* (H' →L[ℂ] H')} {ρ : G →* (K →L[ℂ] K)} {ρ' : G →* (K' →L[ℂ] K')}
  {U U' W : Submodule ℂ K} {T T' : H →L[ℂ] K}
end Hom
end GlobalTheory.AutMult
end
end
section
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.AutMult
section Hom
variable {G G' H H' K K' : Type} [Group G] [Group G'] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
variable {π : G →* (H →L[ℂ] H)} {π' : G →* (H' →L[ℂ] H')} {ρ : G →* (K →L[ℂ] K)} {ρ' : G →* (K' →L[ℂ] K')}
  {U U' W : Submodule ℂ K} {T T' : H →L[ℂ] K}
theorem isoPart_le (hW : IsClosed (W : Set K)) (h : ∀ T ∈ homIn π ρ U, ∀ x, T x ∈ W) : isoPart π ρ U ≤ W :=
  Submodule.topologicalClosure_minimal _ (iSup₂_le fun T hT => by rintro _ ⟨x, rfl⟩; exact h T hT x) hW
end Hom
end GlobalTheory.AutMult
end
end
section
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.CompanionTheory.RestT
section Local
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}
theorem ext_of_hom (hi : IsIsotypic δ ρ) {C D : H →L[ℂ] H}
    (h : ∀ T ∈ homIn δ ρ ⊤, ∀ x, C (T x) = D (T x)) : C = D := by
  have hle : isoPart δ ρ ⊤ ≤ LinearMap.ker ((C - D : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
    isoPart_le (ContinuousLinearMap.isClosed_ker (C - D)) fun T hT x => by
      simp [h T hT x]
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v ∈ LinearMap.ker ((C - D : H →L[ℂ] H) : H →ₗ[ℂ] H) :=
    hle (by rw [show isoPart δ ρ ⊤ = ⊤ from hi]; exact Submodule.mem_top)
  simpa [sub_eq_zero] using hv
end Local
end GlobalTheory.CompanionTheory.RestT
end
end
section
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.CompanionTheory.RestT
section Local
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}
theorem IsOpFam.commute (hA : IsOpFam δ ρ A) (hi : IsIsotypic δ ρ) {C : H →L[ℂ] H}
    (hC : ∀ g, Commute C (ρ g)) (y ξ : X) : Commute (A y ξ) C := by
  refine ext_of_hom hi fun T hT x => ?_
  have hCT : C ∘L T ∈ homIn δ ρ ⊤ := mem_homIn_top.2 fun g x => by
    have := DFunLike.congr_fun (hC g) (T x)
    simp only [ContinuousLinearMap.mul_apply] at this
    simp [(mem_homIn_top.1 hT) g x, this]
  have h1 := hA y ξ _ hCT x
  simp only [ContinuousLinearMap.comp_apply] at h1
  simp [h1, hA y ξ T hT x]
end Local
end GlobalTheory.CompanionTheory.RestT
end
end
section
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.CompanionTheory.RestT
section Local
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}
theorem eq_zero_of_hom [CompleteSpace H] (hi : IsIsotypic δ ρ) {v : H}
    (h : ∀ T ∈ homIn δ ρ ⊤, ∀ x, ⟪T x, v⟫_ℂ = 0) : v = 0 := by
  have hle : isoPart δ ρ ⊤ ≤ (ℂ ∙ v)ᗮ :=
    isoPart_le (Submodule.isClosed_orthogonal _) fun T hT x =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.2 (h T hT x)
  have hv : v ∈ (ℂ ∙ v)ᗮ := hle (by rw [show isoPart δ ρ ⊤ = ⊤ from hi]; exact Submodule.mem_top)
  exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_left.1 hv)
end Local
end GlobalTheory.CompanionTheory.RestT
end
end
section
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.CompanionTheory.RestT
section Local
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}
theorem IsOpFam.exists_ne_zero [CompleteSpace H] (hA : IsOpFam δ ρ A) (hi : IsIsotypic δ ρ) (hδ : IsIrrUnitary δ)
    (hρ : IsUnitaryRep ρ) {w : H} (hw : w ≠ 0) : ∃ ξ : X, ‖ξ‖ = 1 ∧ A ξ ξ w ≠ 0 := by
  have := hδ.complete
  obtain ⟨T, hT, x, hx⟩ : ∃ T ∈ homIn δ ρ ⊤, ∃ x, ⟪T x, w⟫_ℂ ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hw (eq_zero_of_hom hi hn)
  set z := ContinuousLinearMap.adjoint T w with hz
  have hz0 : z ≠ 0 := fun e => hx (by rw [← ContinuousLinearMap.adjoint_inner_right, ← hz, e, inner_zero_right])
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz0
  refine ⟨(‖z‖ : ℂ)⁻¹ • z, ?_, fun e => ?_⟩
  · simp [norm_smul, hz0]
  set ξ := (‖z‖ : ℂ)⁻¹ • z with hξ
  have h1 : ‖ξ‖ = 1 := by simp [hξ, norm_smul, hz0]
  have h2 : ⟪A ξ ξ (T ξ), w⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq hi hδ hρ, e, inner_zero_right]
  rw [hA ξ ξ T hT ξ, inner_self_eq_norm_sq_to_K, h1] at h2
  have h3 : ⟪ξ, z⟫_ℂ = 0 := by
    rw [hz, ContinuousLinearMap.adjoint_inner_right]
    simpa using h2
  rw [hξ, inner_smul_left, inner_self_eq_norm_sq_to_K] at h3
  simp [hz0] at h3
end Local
end GlobalTheory.CompanionTheory.RestT
end
end
section
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.CompanionTheory.RestT
section Local
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}
theorem IsOpFam.mul (hA : IsOpFam δ ρ A) (hi : IsIsotypic δ ρ) (y ξ y' ξ' : X) :
    A y ξ * A y' ξ' = ⟪ξ, y'⟫_ℂ • A y ξ' := by
  refine ext_of_hom hi fun T hT x => ?_
  simp [hA y' ξ' T hT x, hA y ξ T hT y', hA y ξ' T hT x, smul_smul, mul_comm]
end Local
end GlobalTheory.CompanionTheory.RestT
end
end
section
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.CompanionTheory.RestT
section Local
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}
theorem IsOpFam.rep_mul (hA : IsOpFam δ ρ A) (hi : IsIsotypic δ ρ) (g : G) (y ξ : X) :
    ρ g * A y ξ = A (δ g y) ξ := by
  refine ext_of_hom hi fun T hT x => ?_
  simp [hA y ξ T hT x, hA (δ g y) ξ T hT x, (mem_homIn_top.1 hT) g y]
end Local
end GlobalTheory.CompanionTheory.RestT
end
end
section
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.AutMult CompanionTheory.Rg.Fl
open GlobalTheory.PRep (IsAdmissible fixed)
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.RestT
theorem stTensor : StTensor := by
  intro hOp hFix hAdm F E _ _ _ _ _ σ hc n J hJ H _ _ π hπ R hR
  classical
  haveI := hπ.complete
  haveI hL : Submodule.IsLattice E (stdLattice E n) := isLattice_stdLattice
  set L := stdLattice E n with hLdef
  let ρ : ∀ v, GPl σ J v →* (H →L[ℂ] H) := fun v => π.comp (embPl σ J v)
  have hρ : ∀ v, IsUnitaryRep (ρ v) := fun v => isUnitaryRep_comp hπ.unitary (continuous_embPl σ J v)
  have hA' := fun v => hOp (GPl σ J v) (R v).H H (R v).π (ρ v) (R v).isIrr (hρ v) (hR v)
  choose A hA0 using hA'
  have hA : ∀ v, IsOpFam (R v).π (ρ v) (A v) := hA0
  have hi : ∀ v, IsIsotypic (R v).π (ρ v) := hR
  have hcommπ : ∀ v g, projPl σ J v g = 1 → ∀ y ξ, Commute (π g) (A v y ξ) := fun v g h y ξ =>
    ((hA v).commute (hi v) (C := π g) (fun x => (commute_embPl h x).map π) y ξ).symm
  have hAA : ∀ u v, u ≠ v → ∀ y ξ y' ξ', Commute (A u y ξ) (A v y' ξ') := fun u v huv y ξ y' ξ' =>
    (hA u).commute (hi u) (C := A v y' ξ')
      (fun x => (hcommπ v (embPl σ J u x) (projPl_embPl_ne σ J huv.symm x) y' ξ').symm) y ξ
  obtain ⟨S, w₀, hw₀, hfix₀⟩ := exists_levelOff_fixed (σ := σ) (J := J) hFix L hπ
  have hbad := Filter.eventually_cofinite.1 (eventually_line hAdm hc hJ L)
  set S₁ := S ∪ hbad.toFinset with hS₁
  set s : Finset (Formalism.MainNotions.SchurIrreducible.Pl F) := Finset.univ.image Sum.inl ∪ S₁.image Sum.inr with hs
  have hinl : ∀ w, (Sum.inl w : Formalism.MainNotions.SchurIrreducible.Pl F) ∈ s := fun w =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  have hinr : ∀ v, v ∈ S₁ → (Sum.inr v : Formalism.MainNotions.SchurIrreducible.Pl F) ∈ s := fun v hv =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
  have hmems : ∀ u ∈ s, ∀ v, u = .inr v → v ∈ S₁ := fun u hu v e => by
    subst e
    rcases Finset.mem_union.1 hu with h | h
    · obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h
      exact absurd hw (by simp)
    · obtain ⟨v', hv', e⟩ := Finset.mem_image.1 h
      exact Sum.inr_injective e ▸ hv'
  have hoff : levelOff σ J L S₁ ≤ levelOff σ J L S := GlobalTheory.PlaceGen.levelOff_anti σ J L Finset.subset_union_left
  have hKlev : ∀ u, u ∉ s → ∀ k ∈ plK σ J L u, embPl σ J u k ∈ levelOff σ J L S₁ := fun u hu k hk => by
    rcases u with w | v
    · exact absurd (hinl w) hu
    · exact embPl_mem_levelOff (fun h => hu (hinr v h)) hk
  have hgood : ∀ u, ∃ ξ : (R u).H, u ∉ s → ‖ξ‖ = 1 ∧ (∀ k ∈ plK σ J L u, (R u).π k ξ = ξ) ∧
      ∀ h : H, (∀ k ∈ plK σ J L u, ρ u k h = h) → A u ξ ξ h = h := fun u => by
    by_cases hu : u ∈ s
    · exact ⟨0, fun h => absurd hu h⟩
    · rcases u with w | v
      · exact absurd (hinl w) hu
      · have hv : v ∉ hbad.toFinset := fun h => hu (hinr v (Finset.mem_union_right _ h))
        have hl : ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
            (δ : GLoc σ J v →* (X →L[ℂ] X)), IsIrrUnitary δ → ∀ x : X, x ≠ 0 → (∀ k ∈ stabLoc σ J L v, δ k x = x) →
              ∀ y, (∀ k ∈ stabLoc σ J L v, δ k y = y) → ∃ c : ℂ, y = c • x := by
          by_contra hn
          exact hv (hbad.mem_toFinset.2 hn)
        obtain ⟨ξ, h1, h2, h3⟩ := exists_good (hA (.inr v)) (hi (.inr v)) (R (.inr v)).isIrr (hρ (.inr v))
          (plK σ J L (.inr v)) (hl _ _ (R (.inr v)).isIrr) hw₀
          (fun k hk => hfix₀ _ (hoff (hKlev _ hu k hk)))
        exact ⟨ξ, fun _ => ⟨h1, h2, h3⟩⟩
  choose ξg hξg using hgood
  let Inv : H → Prop := fun w => (∀ k ∈ levelOff σ J L S₁, π k w = w) ∧ ∀ u, u ∉ s → A u (ξg u) (ξg u) w = w
  have hproj : ∀ i (ξ : (R i).H), ‖ξ‖ = 1 → A i ξ ξ * A i ξ ξ = A i ξ ξ := fun i ξ h => by
    rw [(hA i).mul (hi i), inner_self_eq_norm_sq_to_K, h]
    simp
  obtain ⟨ξs, w₁, hw₁, hI, hξs⟩ := exists_fixed_of_finset (A := A) hAA
    (fun i w hw => (hA i).exists_ne_zero (hi i) (R i).isIrr (hρ i) hw) hproj Inv s
    (fun i his ξ w hw => ⟨fun k hk => by
        have hc1 := (hcommπ i k (projPl_eq_one_of_mem_levelOff hk (hmems i his)) ξ ξ).eq
        have := DFunLike.congr_fun hc1 w
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [this, hw.1 k hk],
      fun u hu => by
        have hne : u ≠ i := fun e => hu (e ▸ his)
        have := DFunLike.congr_fun (hAA u i hne (ξg u) (ξg u) ξ ξ).eq w
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [this, hw.2 u hu]⟩)
    (w₀ := w₀) ⟨fun k hk => hfix₀ k (hoff hk), fun u hu =>
      (hξg u hu).2.2 w₀ fun k hk => hfix₀ _ (hoff (hKlev u hu k hk))⟩ hw₀
  let ξ : ∀ u, (R u).H := fun u => if u ∈ s then ξs u else ξg u
  have hξ : ∀ u, ‖ξ u‖ = 1 := fun u => by
    by_cases hu : u ∈ s
    · simp only [ξ, if_pos hu]
      exact (hξs u hu).1
    · simp only [ξ, if_neg hu]
      exact (hξg u hu).1
  have hfixall : ∀ u, A u (ξ u) (ξ u) w₁ = w₁ := fun u => by
    by_cases hu : u ∈ s
    · simp only [ξ, if_pos hu]
      exact (hξs u hu).2
    · simp only [ξ, if_neg hu]
      exact hI.2 u hu
  have hn : (‖w₁‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw₁
  set w := (‖w₁‖ : ℂ)⁻¹ • w₁ with hwdef
  have hw1 : ‖w‖ = 1 := by simp [hwdef, norm_smul, hw₁]
  have hlev : ∀ k ∈ levelOff σ J L S₁, π k w = w := fun k hk => by
    rw [hwdef, map_smul, hI.1 k hk]
  let a : ∀ u, (R u).H → (H →L[ℂ] H) := fun u y => A u y (ξ u)
  have hac : ∀ i j, i ≠ j → ∀ y y', Commute (a i y) (a j y') := fun i j h y y' => hAA i j h _ _ _ _
  obtain ⟨B, hB⟩ := exists_isRestrTensor (a := a) (ξ := ξ) (w := w) (p := projPl σ J) (e := embPl σ J)
    (δ := fun v => (R v).π) (π := π) hac hπ.irred hξ hw1
    (fun i => by simp only [a, hwdef, map_smul, hfixall i])
    (fun i y y' => by
      simp only [a]
      rw [(hA i).adjoint_eq (hi i) (R i).isIrr (hρ i), (hA i).mul (hi i)])
    (fun i x => projPl_embPl_self σ J i x) (fun i j h x => projPl_embPl_ne σ J h.symm x)
    (fun v g h y => hcommπ v g h y _)
    (fun i x y => (hA i).rep_mul (hi i) x y (ξ i))
    (fun g => by
      obtain ⟨t, ht⟩ := exists_finset_projPl_mem (σ := σ) (J := J) L g
      refine ⟨s ∪ t, fun i hi' => ?_, fun s' hs' k hk1 hk2 => hlev k ?_⟩
      · have h1 : i ∉ s := fun h => hi' (Finset.mem_union_left _ h)
        have h2 : i ∉ t := fun h => hi' (Finset.mem_union_right _ h)
        simp only [ξ, if_neg h1]
        exact (hξg i h1).2.1 _ (ht i h2)
      · refine mem_levelOff.2 ⟨mem_finPts_iff_forall.2 fun w => hk1 _ (hs' (Finset.mem_union_left _ (hinl w))),
          fun v hv => hk1 _ (hs' (Finset.mem_union_left _ (hinr v hv))), fun v hv => ?_⟩
        by_cases h : (Sum.inr v : Formalism.MainNotions.SchurIrreducible.Pl F) ∈ s'
        · have : projPl σ J (.inr v) k = 1 := hk1 _ h
          change projPl σ J (.inr v) k ∈ stabLoc σ J L v
          rw [this]
          exact one_mem _
        · have h3 : (Sum.inr v : Formalism.MainNotions.SchurIrreducible.Pl F) ∉ t := fun h' => h (hs' (Finset.mem_union_right _ h'))
          change projPl σ J (.inr v) k ∈ stabLoc σ J L v
          rw [hk2 _ h]
          exact ht _ h3)
  exact ⟨ξ, B, hB⟩
end GlobalTheory.CompanionTheory.RestT
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.Fl
set_option maxHeartbeats 1000000
theorem solution : StTensor := by
  first | exact @GlobalTheory.CompanionTheory.RestT.stTensor | exact GlobalTheory.CompanionTheory.RestT.stTensor | (intros; apply GlobalTheory.CompanionTheory.RestT.stTensor <;> assumption)
