-- Prove2me | solution 1 for GlobalTheory.CommonField.exists_common_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:09.179417+00:00
-- url     : https://prove2.me/submissions/2fe290a3-45b2-4aa8-9e0e-373ea87cfea0

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivativeClosure
import Definitions.hex_b8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivBaseChange
import Definitions.hex_81.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllipticCurveLatticeBaseChangeStable
import Definitions.hex_2e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MultiplierIffExistsHom
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivDescendsToNumberField
import Definitions.hex_95.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldDefiningCmCurveHoms
import Theorems.hex_97.hex_b2.Thm_GlobalTheory_CommonField_HomOf_fibre
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_3a.hex_16.Thm_GlobalTheory_CommonField_exists_field
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_05.hex_a5.Thm_GlobalTheory_curve_lattice_baseChange
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory GlobalTheory.CommonField
namespace GlobalTheory.CommonField
theorem _root_.solution : ThetaUnifAV → Out.PolBaseChangeSt → ∀ (K : Type) [Field
    K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (σ₀
    : K →+* ℂ), ¬ ComplexEmbedding.IsReal σ₀ → ∀ (𝔟 : ClassGroup (𝓞 K) → nonZeroDivisors (Ideal (𝓞
    K))), (∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (κ : K →+* M) (P : Out.PolAV (Sp (𝓞
    M))) (v : epsR (𝓞 M) ⟶ P.A) (L₀ : (𝓞 M →+* ℂ) → PeriodPair) (Q : ClassGroup (𝓞
    K) → Out.PolAV (Sp (𝓞 M))) (t : ∀ C, epsR (𝓞 M) ⟶ (Q C).A) (L : ClassGroup (𝓞 K) → (𝓞 M →+*
    ℂ) → PeriodPair) (δ : ClassGroup (𝓞 K) → (𝓞 M)ˣ), (∀ a, (κ a : ℂ) = σ₀ a) ∧ (P.g = 1 ∧
    IsLieBasis ![v] ∧ (∀ (R' : Type) [CommRing R'] (f' : (𝓞 M) →+* R') (P' : Out.PolAV (Sp R')) (φ'
    : P'.A.left ⟶ P.A.left) (v'
    : epsR R' ⟶ P'.A), IsPolFibre f' P P' φ' → IsVecOver f' φ' v v' → IsLieBasis ![v']) ∧ ∀ s' : (𝓞
    M) →+* ℂ, (∀ (P' : Out.PolAV (Sp ℂ)) (φ' : P'.A.left ⟶ P.A.left) (v' : epsR ℂ ⟶ P'.A) (u'
    : HolUnif P'.A P'.L P'.g) (w'
    : Fin P'.g → ℂ), IsPolFibre s' P P' φ' → IsVecOver s' φ' v v' → u'.IsDiff w' v' → w' ≠ 0 ∧ ∀ z : ℂ, z ∈ (L₀
    s').lattice ↔ z • w' ∈ u'.Λ)) ∧ (∀ C, ((Q C).g = 1 ∧ IsLieBasis ![(t C)] ∧ (∀ (R'
    : Type) [CommRing R'] (f' : (𝓞 M) →+* R') (P' : Out.PolAV (Sp R')) (φ' : P'.A.left ⟶ (Q
    C).A.left) (v' : epsR R' ⟶ P'.A), IsPolFibre f' (Q C) P' φ' → IsVecOver f' φ' (t
    C) v' → IsLieBasis ![v']) ∧ ∀ s' : (𝓞 M) →+* ℂ, (∀ (P' : Out.PolAV (Sp ℂ)) (φ' : P'.A.left ⟶ (Q
    C).A.left) (v' : epsR ℂ ⟶ P'.A) (u' : HolUnif P'.A P'.L P'.g) (w'
    : Fin P'.g → ℂ), IsPolFibre s' (Q C) P' φ' → IsVecOver s' φ' (t
    C) v' → u'.IsDiff w' v' → w' ≠ 0 ∧ ∀ z : ℂ, z ∈ (L C s').lattice ↔ z • w' ∈ u'.Λ))) ∧ (∀ C s, (L
    C s).g₂ ^ 3 - 27 * (L C s).g₃ ^ 2 = s (δ C : 𝓞 M)) ∧ (∃ c : ℂ, c ≠ 0 ∧ ∀ z, z ∈ (L₀ ((algebraMap
    M ℂ).comp (algebraMap (𝓞 M) M))).lattice ↔ ∃ a : 𝓞 K, z = c * σ₀ (a : K)) ∧ ∃ β : ClassGroup (𝓞
    K) → ℂ, (∀ C, β C ≠ 0) ∧ (∀ C (x : K), (∀ b ∈ (𝔟 C : Ideal (𝓞 K)), IsIntegral ℤ (x * (b
    : K))) → ∀ z ∈ (L₀ ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M))).lattice, β C * σ₀ x * z ∈ (L C
    ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M))).lattice) ∧ ∀ C, ∀ y ∈ (𝔟 C : Ideal (𝓞
    K)), ∀ z ∈ (L C ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M))).lattice, (β C)⁻¹ * σ₀ (y
    : K) * z ∈ (L₀ ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M))).lattice) → ∃ (M
    : IntermediateField ℚ ℂ) (_ : NumberField M) (κ : K →+* M) (P : Out.PolAV (Sp (𝓞 M))) (v
    : epsR (𝓞 M) ⟶ P.A) (L₀ : (𝓞 M →+* ℂ) → PeriodPair) (Q : ClassGroup (𝓞 K) → Out.PolAV (Sp (𝓞
    M))) (t : ∀ C, epsR (𝓞 M) ⟶ (Q C).A) (L : ClassGroup (𝓞 K) → (𝓞 M →+* ℂ) → PeriodPair) (δ
    : ClassGroup (𝓞 K) → (𝓞 M)ˣ), (∀ a, (κ a : ℂ) = σ₀ a) ∧ (P.g = 1 ∧ IsLieBasis ![v] ∧ (∀ (R'
    : Type) [CommRing R'] (f' : (𝓞 M) →+* R') (P' : Out.PolAV (Sp R')) (φ'
    : P'.A.left ⟶ P.A.left) (v'
    : epsR R' ⟶ P'.A), IsPolFibre f' P P' φ' → IsVecOver f' φ' v v' → IsLieBasis ![v']) ∧ ∀ s' : (𝓞
    M) →+* ℂ, (∀ (P' : Out.PolAV (Sp ℂ)) (φ' : P'.A.left ⟶ P.A.left) (v' : epsR ℂ ⟶ P'.A) (u'
    : HolUnif P'.A P'.L P'.g) (w'
    : Fin P'.g → ℂ), IsPolFibre s' P P' φ' → IsVecOver s' φ' v v' → u'.IsDiff w' v' → w' ≠ 0 ∧ ∀ z : ℂ, z ∈ (L₀
    s').lattice ↔ z • w' ∈ u'.Λ)) ∧ (∀ C, ((Q C).g = 1 ∧ IsLieBasis ![(t C)] ∧ (∀ (R'
    : Type) [CommRing R'] (f' : (𝓞 M) →+* R') (P' : Out.PolAV (Sp R')) (φ' : P'.A.left ⟶ (Q
    C).A.left) (v' : epsR R' ⟶ P'.A), IsPolFibre f' (Q C) P' φ' → IsVecOver f' φ' (t
    C) v' → IsLieBasis ![v']) ∧ ∀ s' : (𝓞 M) →+* ℂ, (∀ (P' : Out.PolAV (Sp ℂ)) (φ' : P'.A.left ⟶ (Q
    C).A.left) (v' : epsR ℂ ⟶ P'.A) (u' : HolUnif P'.A P'.L P'.g) (w'
    : Fin P'.g → ℂ), IsPolFibre s' (Q C) P' φ' → IsVecOver s' φ' (t
    C) v' → u'.IsDiff w' v' → w' ≠ 0 ∧ ∀ z : ℂ, z ∈ (L C s').lattice ↔ z • w' ∈ u'.Λ))) ∧ (∀ C s, (L
    C s).g₂ ^ 3 - 27 * (L C s).g₃ ^ 2 = s (δ C : 𝓞 M)) ∧ (∃ c : ℂ, c ≠ 0 ∧ ∀ z, z ∈ (L₀ ((algebraMap
    M ℂ).comp (algebraMap (𝓞 M) M))).lattice ↔ ∃ a : 𝓞 K, z = c * σ₀ (a : K)) ∧ ∃ β : ClassGroup (𝓞
    K) → M, (∀ C, β C ≠ 0) ∧ (∀ a : 𝓞 K, (∀ (P₁ Q₁ : Out.PolAV (Sp M)) (φ₁
    : P₁.A.left ⟶ P.A.left) (ψ₁ : Q₁.A.left ⟶ P.A.left) (v₁ : epsR M ⟶ P₁.A) (t₁
    : epsR M ⟶ Q₁.A), IsPolFibre (algebraMap (𝓞 M) M) P P₁ φ₁ → IsPolFibre (algebraMap (𝓞 M)
    M) P Q₁ ψ₁ → IsVecOver (algebraMap (𝓞 M) M) φ₁ v v₁ → IsVecOver (algebraMap (𝓞 M)
    M) ψ₁ v t₁ → ∃ f₁ : P₁.A ⟶ Q₁.A, IsMonHom f₁ ∧ IsLieComb ![κ (a : K)] ![t₁] (v₁ ≫
    f₁))) ∧ (∀ C (x : K), (∀ b ∈ (𝔟 C : Ideal (𝓞 K)), IsIntegral ℤ (x * (b : K))) → (∀ (P₁ Q₁
    : Out.PolAV (Sp M)) (φ₁ : P₁.A.left ⟶ P.A.left) (ψ₁ : Q₁.A.left ⟶ (Q C).A.left) (v₁
    : epsR M ⟶ P₁.A) (t₁ : epsR M ⟶ Q₁.A), IsPolFibre (algebraMap (𝓞 M)
    M) P P₁ φ₁ → IsPolFibre (algebraMap (𝓞 M) M) (Q C) Q₁ ψ₁ → IsVecOver (algebraMap (𝓞 M)
    M) φ₁ v v₁ → IsVecOver (algebraMap (𝓞 M) M) ψ₁ (t
    C) t₁ → ∃ f₁ : P₁.A ⟶ Q₁.A, IsMonHom f₁ ∧ IsLieComb ![β C * κ x] ![t₁] (v₁ ≫
    f₁))) ∧ ∀ C, ∀ y ∈ (𝔟 C : Ideal (𝓞 K)), (∀ (P₁ Q₁ : Out.PolAV (Sp M)) (φ₁ : P₁.A.left ⟶ (Q
    C).A.left) (ψ₁ : Q₁.A.left ⟶ P.A.left) (v₁ : epsR M ⟶ P₁.A) (t₁
    : epsR M ⟶ Q₁.A), IsPolFibre (algebraMap (𝓞 M) M) (Q C) P₁ φ₁ → IsPolFibre (algebraMap (𝓞 M)
    M) P Q₁ ψ₁ → IsVecOver (algebraMap (𝓞 M) M) φ₁ (t C) v₁ → IsVecOver (algebraMap (𝓞 M)
    M) ψ₁ v t₁ → ∃ f₁ : P₁.A ⟶ Q₁.A, IsMonHom f₁ ∧ IsLieComb ![(β C)⁻¹ * κ (y : K)] ![t₁] (v₁ ≫
    f₁)) := by
  intro hU hB K _ _ hK2 σ₀ hσ 𝔟 hyp
  classical
  obtain ⟨M, hM, κ, P, v, L₀, Q, t, L, δ, hκ, hP, hQ, hδ, ⟨c, hc, hL₀⟩, β, hβ, h₁, h₂⟩ := hyp
  have cP : Curve P v L₀ := hP
  have cQ : ∀ C, Curve (Q C) (t C) (L C) := hQ

  obtain ⟨N₀, hN₀, hMN₀, hD₀⟩ := exists_field hU hB (algebraMap (𝓞 M) M) cP cP
  choose N₁ hN₁ hMN₁ hD₁ using fun C => exists_field hU hB (algebraMap (𝓞 M) M) cP (cQ C)
  choose N₂ hN₂ hMN₂ hD₂ using fun C => exists_field hU hB (algebraMap (𝓞 M) M) (cQ C) cP
  have : FiniteDimensional ℚ N₀ := hN₀
  have : ∀ C, FiniteDimensional ℚ (N₁ C) := hN₁
  have : ∀ C, FiniteDimensional ℚ (N₂ C) := hN₂
  let N : IntermediateField ℚ ℂ := N₀ ⊔ (⨆ C, N₁ C) ⊔ ⨆ C, N₂ C
  have l₀ : N₀ ≤ N := le_sup_left.trans le_sup_left
  have l₁ : ∀ C, N₁ C ≤ N := fun C => (le_iSup N₁ C).trans (le_sup_right.trans le_sup_left)
  have l₂ : ∀ C, N₂ C ≤ N := fun C => (le_iSup N₂ C).trans le_sup_right
  have hMN : M ≤ N := hMN₀.trans l₀
  have hNf : FiniteDimensional ℚ N := inferInstance
  have hNn : NumberField N := ⟨⟩

  let f : 𝓞 M →+* 𝓞 N := RingOfIntegers.mapRingHom (IntermediateField.inclusion hMN).toRingHom
  have ef : (algebraMap (𝓞 N) N).comp f =
      (IntermediateField.inclusion hMN).toRingHom.comp (algebraMap (𝓞 M) M) := by
    ext x; rfl
  have ec : ((algebraMap N ℂ).comp (algebraMap (𝓞 N) N)).comp f =
      (algebraMap M ℂ).comp (algebraMap (𝓞 M) M) := by
    ext x; rfl
  obtain ⟨P', φ, hφ⟩ := exists_isPolFibre hB f P
  obtain ⟨v', hv, -⟩ := existsUnique_isVecOver hφ.2.1.1 v
  choose Q' ψ hψ using fun C => exists_isPolFibre hB f (Q C)
  choose t' ht using fun C => (existsUnique_isVecOver (hψ C).2.1.1 (t C)).exists

  have hb : ∀ C, ∃ b : N, (b : ℂ) = β C := by
    intro C
    have hm : ∀ z ∈ (L₀ ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M))).lattice,
        β C * z ∈ (L C ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M))).lattice := by
      intro z hz
      have h := h₁ C 1 (fun b _ => by rw [_root_.one_mul]; exact RingOfIntegers.isIntegral_coe b) z hz
      rwa [_root_.map_one, _root_.mul_one] at h
    obtain ⟨_, b, hb, _⟩ := (hD₁ C (β C) hm).mono hB (l₁ C)
    exact ⟨b, hb⟩
  choose b hbv using hb
  refine ⟨N, hNn, (IntermediateField.inclusion hMN).toRingHom.comp κ, P', v', fun s => L₀ (s.comp f), Q', t',
    fun C s => L C (s.comp f), fun C => Units.map f.toMonoidHom (δ C), fun a => hκ a,
    curve_lattice_baseChange _ P v L₀ _ f P' φ v' hP hφ hv,
    fun C => curve_lattice_baseChange _ (Q C) (t C) (L C) _ f (Q' C) (ψ C) (t' C) (hQ C) (hψ C) (ht C),
    fun C s => hδ C (s.comp f), ⟨c, hc, fun z => ?_⟩, b, fun C h => hβ C ?_, ?_, ?_, ?_⟩
  · have h := hL₀ z
    rw [← ec] at h
    exact h
  · rw [← hbv C, h]
    rfl
  ·
    intro a
    have hm : ∀ z ∈ (L₀ ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M))).lattice,
        σ₀ (a : K) * z ∈ (L₀ ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M))).lattice := by
      intro z hz
      obtain ⟨a', rfl⟩ := (hL₀ z).1 hz
      refine (hL₀ _).2 ⟨a * a', ?_⟩
      rw [show ((a * a' : 𝓞 K) : K) = (a : K) * a' from rfl, _root_.map_mul]
      ring
    obtain ⟨_, e, he, hh⟩ := (hD₀ _ hm).mono hB l₀
    have hee : e = (IntermediateField.inclusion hMN).toRingHom.comp κ (a : K) :=
      Subtype.ext (he.trans (hκ a).symm)
    have hh' : HomOf ((algebraMap (𝓞 N) N).comp f) P v P v e := by
      rw [ef]; exact hh
    have h := HomOf.fibre hh' hφ hφ hv hv
    rw [hee] at h
    exact h
  ·
    intro C x hx
    obtain ⟨_, e, he, hh⟩ := (hD₁ C _ (h₁ C x hx)).mono hB (l₁ C)
    have hee : e = b C * (IntermediateField.inclusion hMN).toRingHom.comp κ x := by
      apply Subtype.ext
      rw [he, IntermediateField.coe_mul, hbv C]
      exact congrArg (β C * ·) (hκ x).symm
    have hh' : HomOf ((algebraMap (𝓞 N) N).comp f) P v (Q C) (t C) e := by
      rw [ef]; exact hh
    have h := HomOf.fibre hh' hφ (hψ C) hv (ht C)
    rw [hee] at h
    exact h
  ·
    intro C y hy
    obtain ⟨_, e, he, hh⟩ := (hD₂ C _ (h₂ C y hy)).mono hB (l₂ C)
    have hee : e = (b C)⁻¹ * (IntermediateField.inclusion hMN).toRingHom.comp κ (y : K) := by
      apply Subtype.ext
      rw [he, IntermediateField.coe_mul, IntermediateField.coe_inv, hbv C]
      exact congrArg ((β C)⁻¹ * ·) (hκ y).symm
    have hh' : HomOf ((algebraMap (𝓞 N) N).comp f) (Q C) (t C) P v e := by
      rw [ef]; exact hh
    have h := HomOf.fibre hh' (hψ C) hφ (ht C) hv
    rw [hee] at h
    exact h
end GlobalTheory.CommonField
