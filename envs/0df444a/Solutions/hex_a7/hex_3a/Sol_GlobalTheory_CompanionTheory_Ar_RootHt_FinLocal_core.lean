-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:19.349487+00:00
-- url     : https://prove2.me/submissions/b572c068-1b43-4006-adbc-93315a22d370

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_78.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBoundStatement
import Definitions.hex_8f.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializesStatement
import Definitions.hex_75.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelLocalizationAtPrimeStatement
import Definitions.hex_2c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordValuationBoundLocalStatement
import Definitions.hex_5d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZero
import Theorems.hex_71.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_mul
import Theorems.hex_4c.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_natCast
import Theorems.hex_7e.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_of_mem
import Theorems.hex_8f.hex_ce.Thm_P2M_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_inv__63579a0e7ad0
import Theorems.hex_ad.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_val_gen_ratio
import Theorems.hex_49.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Flag_step_succ
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_cf.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_exists_valAt_iff
import Theorems.hex_02.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_base
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a1.hex_29.Thm_GlobalTheory_HTLat_step_succ
import Theorems.hex_a8.hex_19.Thm_GlobalTheory_T_coord_valuation_bound_local
import Theorems.hex_76.hex_09.Thm_GlobalTheory_T_exists_graded_sandwich_coordinates
import Theorems.hex_26.hex_14.Thm_GlobalTheory_T_lie_model_localization_at_prime
import Theorems.hex_06.hex_88.Thm_GlobalTheory_T_regular_functional_specializes
import Theorems.hex_83.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_ComplexAt_algebraMap_apply_de37bb391a59
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
namespace GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
theorem _root_.solution (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (K : Type) [Fintype K] (J : K → Type)
    [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (V : Lat ξ Li) (r : ℕ) (b₀ : Fin r → Li)
    (m : ℕ) (i : Fin r) (a : K → ℤ) (e₀ : Ω)
    (hchar : CharZero Ω) (hgen : ∀ q : X, genPt ξ ⤳ q)
    (hcoord : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)) (hm : 0 < m)
    (hb₀ : LinearIndependent Ω b₀) (hS : Sandwich M V b₀ m) (hdeg : (V.gr b₀ i).IsDegOn Set.univ y a e₀)
    (L : Type) [Field L] [NumberField L] (w : (Σ k, J k) → L) (z : Sp (𝓞 L) ⟶ X)
    (hw : CoordsAt ξ y (spMap (algebraMap (𝓞 L) L) ≫ z) w) (B : HermitianBundle.{0} L)
    (MB : LieModel G z B.carrier) (F₁ : Submodule (𝓞 L) B.carrier)
    (hF₁ : IsSubFibre M (flagStep Ω b₀ (i + 1)) z MB F₁) (c₀ : (k : K) → J k) (hc₀ : ∀ k, w ⟨k, c₀ k⟩ ≠ 0)
    (φ : F₁ →ₗ[𝓞 L] L)
    (hφ : ∀ (x : F₁) (e : Li) (v : epsAt (spMap (algebraMap (𝓞 L) L) ≫ z) ⟶ G) (t : Ω) (u : L),
          e ∈ flagStep Ω b₀ (i + 1) → M.ValAt _ e v → MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) (x : B.carrier) v →
          IsCls b₀ i e t → ValAt ξ (spMap (algebraMap (𝓞 L) L) ≫ z) (t / gen y a e₀ c₀) u → φ x = u)
    (v : FinitePlace L) (𝔭 : Ideal (𝓞 L)) [𝔭.IsPrime] (A : Type) [CommRing A] [IsLocalRing A]
    [Algebra (𝓞 L) A] [IsLocalization.AtPrime A 𝔭] [Algebra A L] [IsScalarTower (𝓞 L) A L]
    (hv : ∀ d : 𝓞 L, d ∉ 𝔭 → v (algebraMap (𝓞 L) L d) = 1)
    (hA₁ : ∀ r : A, v (algebraMap A L r) ≤ 1) (hA₂ : ∀ r : A, v (algebraMap A L r) = 1 → IsUnit r) :
    (∀ x, v (φ x) ≤ (v (m : L))⁻¹ * locRatio a w c₀ v) ∧ ∃ x, v (m : L) * locRatio a w c₀ v ≤ v (φ x) := by
  have hξ := hcoord.gen
  have hm0 : (m : Ω) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hmL : (m : L) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have he₀ : e₀ ≠ 0 := hdeg.1
  set zA : Sp A ⟶ X := spMap (algebraMap (𝓞 L) A) ≫ z with hzA
  have hzL : spMap (algebraMap (𝓞 L) L) ≫ z = spMap (algebraMap A L) ≫ zA := by
    rw [hzA, ← Category.assoc, IsScalarTower.algebraMap_eq (𝓞 L) A L]
    simp only [spMap, CommRingCat.ofHom_comp, Spec.map_comp]
  obtain ⟨c, h, hcne, hmax, hin⟩ := GlobalTheory.T.coord_valuation_bound_local X Ω ξ K J y L w v A zA hgen hcoord hA₁ hA₂ (hzL ▸ hw)
  obtain ⟨b, π, κ, hfl, -, hmb, hdual, hreg, hκ0, hκ, hκi, hcls⟩ :=
    GlobalTheory.T.exists_graded_sandwich_coordinates X Ω ξ K J y G Li M V r b₀ m i a e₀ hb₀ hS hdeg ⟨centre zA, h⟩ c hin
  set f : Module.Dual Ω Li := (m : Ω) • π i with hfdef
  have hfe : ∀ e, f e = (m : Ω) * π i e := fun e => rfl
  have hf : ∀ e ∈ M.lat ⟨_, h⟩, f e ∈ regAt ξ ⟨_, h⟩ := fun e he => hreg i e he
  have hLz : centre (spMap (algebraMap (𝓞 L) L) ≫ z) ⤳ centre zA := by
    rw [hzL]; exact LieTangent.centre_specializes (algebraMap A L) zA
  have hfL : ∀ h' : genPt ξ ⤳ centre (spMap (algebraMap (𝓞 L) L) ≫ z), ∀ e ∈ M.lat ⟨_, h'⟩, f e ∈ regAt ξ ⟨_, h'⟩ :=
    fun h' => GlobalTheory.T.regular_functional_specializes X G Ω ξ Li M f ⟨_, h⟩ ⟨_, h'⟩ hξ hLz hf
  obtain ⟨g, hg1, hg2⟩ := GlobalTheory.T.lie_model_localization_at_prime X G Ω ξ Li M L 𝔭 A z B MB f h hξ hf hfL
  obtain ⟨kA, hkA⟩ := val_of_mem h hκ
  obtain ⟨kA', hkA'⟩ := val_of_mem h hκi
  have hkk : kA * kA' = 1 := by
    have h1 := val_mul hkA hkA'
    rw [mul_inv_cancel₀ hκ0] at h1
    have h2 := val_natCast (ξ := ξ) (z := zA) h 1
    rw [Nat.cast_one, Nat.cast_one] at h2
    exact LieTangent.valAt_unique hξ h1 h2
  have hvk : v (algebraMap A L kA) = 1 := by
    have h1 : v (algebraMap A L kA) * v (algebraMap A L kA') = 1 := by
      rw [← map_mul, ← map_mul, hkk, map_one, map_one]
    have h2 := hA₁ kA
    have h3 := hA₁ kA'
    nlinarith [apply_nonneg v (algebraMap A L kA), apply_nonneg v (algebraMap A L kA')]
  have hkL : ValAt ξ (spMap (algebraMap (𝓞 L) L) ≫ z) κ (algebraMap A L kA) := by
    rw [hzL]; exact LieTangent.valAt_base hξ (algebraMap A L) hkA
  have hτ := val_gen_ratio hw (hgen _) a he₀ c c₀ hcne hc₀
  set τ : L := ∏ k, (w ⟨k, c k⟩ / w ⟨k, c₀ k⟩) ^ a k with hτdef
  have gne : ∀ c' : (k : K) → J k, (∀ k, w ⟨k, c' k⟩ ≠ 0) → gen y a e₀ c' ≠ 0 := fun c' hc' =>
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ =>
      zpow_ne_zero _ (hw.2 k (c' k) (isUnit_iff_ne_zero.2 (hc' k))).1) he₀
  set C : L := (m : L)⁻¹ * algebraMap A L kA * τ with hC
  have hvalm : ValAt ξ (spMap (algebraMap (𝓞 L) L) ≫ z) (m : Ω)⁻¹ (m : L)⁻¹ := val_inv₀ (val_natCast (hgen _) m) hmL
  have key : ∀ (x' : B.carrier) (hx' : x' ∈ F₁) (e : Li) (vv : epsAt (spMap (algebraMap (𝓞 L) L) ≫ z) ⟶ G),
      e ∈ flagStep Ω b₀ (i + 1) → M.ValAt _ e vv → MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) x' vv →
      φ ⟨x', hx'⟩ = C * algebraMap A L (g x') := by
    intro x' hx' e vv hU hv' hl
    obtain ⟨h', he⟩ := (LieModel.exists_valAt_iff M _ e).1 ⟨vv, hv'⟩
    obtain ⟨u₀, hu₀⟩ := val_of_mem h' (hfL h' e he)
    have hg := hg1 x' e vv u₀ hv' hl hu₀
    obtain ⟨t, ht⟩ : ∃ t, IsCls b₀ i e t := by
      have hU' := hU
      rw [Flag.step_succ] at hU'
      obtain ⟨y', hy', z', hz', rfl⟩ := Submodule.mem_sup.1 hU'
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz'
      exact ⟨t, by simpa [IsCls] using hy'⟩
    have e1 := hcls e t hU ht
    have e2 : t / gen y a e₀ c₀ = (m : Ω)⁻¹ * f e * κ * (gen y a e₀ c / gen y a e₀ c₀) := by
      rw [hfe, ← _root_.mul_assoc, inv_mul_cancel₀ hm0, _root_.one_mul, ← e1, div_mul_div_cancel₀ (gne c hcne)]
    have e3 := hφ ⟨x', hx'⟩ e vv t _ hU hv' hl ht (e2 ▸ val_mul (val_mul (val_mul hvalm hu₀) hkL) hτ)
    rw [e3, hg, hC]
    ring
  let gL : B.carrier →ₗ[𝓞 L] L := (IsScalarTower.toAlgHom (𝓞 L) A L).toLinearMap ∘ₗ g
  have hgL : ∀ x, gL x = algebraMap A L (g x) := fun x => rfl
  let D : F₁ →ₗ[𝓞 L] L := φ - C • (gL ∘ₗ F₁.subtype)
  have hD : ∀ x : F₁, D x = φ x - C * algebraMap A L (g x) := fun x => rfl
  have hall : ∀ x : F₁, φ x = C * algebraMap A L (g x) := by
    rintro ⟨x, hx⟩
    obtain ⟨a₁, ha₁, hsp⟩ := (hF₁ x).1 hx
    have hind : ∀ y' ∈ Submodule.span (𝓞 L) {x' | ∃ e ∈ flagStep Ω b₀ (i + 1), ∃ v : epsAt (spMap (algebraMap (𝓞 L) L) ≫ z) ⟶ G,
        M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) e v ∧ MB.Lifts (algebraMap (𝓞 L) L) (𝟙 G.left) x' v},
        ∃ hy : y' ∈ F₁, D ⟨y', hy⟩ = 0 := by
      intro y' hy'
      induction hy' using Submodule.span_induction with
      | mem x' hx' =>
        obtain ⟨e, hU, vv, hv', hl⟩ := hx'
        have hm' : x' ∈ F₁ := (hF₁ x').2 ⟨1, one_ne_zero, by
          rw [one_smul]; exact Submodule.subset_span ⟨e, hU, vv, hv', hl⟩⟩
        exact ⟨hm', by rw [hD, key x' hm' e vv hU hv' hl, sub_self]⟩
      | zero => exact ⟨zero_mem _, map_zero D⟩
      | add y₁ y₂ _ _ i₁ i₂ =>
        obtain ⟨h₁, e₁⟩ := i₁
        obtain ⟨h₂, e₂⟩ := i₂
        refine ⟨add_mem h₁ h₂, ?_⟩
        have : D (⟨y₁, h₁⟩ + ⟨y₂, h₂⟩) = 0 := by rw [map_add, e₁, e₂, add_zero]
        exact this
      | smul s y _ i₁ =>
        obtain ⟨h₁, e₁⟩ := i₁
        refine ⟨F₁.smul_mem s h₁, ?_⟩
        have : D (s • ⟨y, h₁⟩) = 0 := by rw [map_smul, e₁, smul_zero]
        exact this
    obtain ⟨hy, e⟩ := hind _ hsp
    have e' : D (a₁ • ⟨x, hx⟩) = 0 := e
    rw [map_smul] at e'
    have e'' := (smul_eq_zero.1 e').resolve_left ha₁
    rw [hD] at e''
    exact sub_eq_zero.1 e''
  have hsup : ∀ k, (⨆ i, v (w ⟨k, i⟩)) = v (w ⟨k, c k⟩) := fun k => by
    haveI : Nonempty (J k) := ⟨c k⟩
    exact le_antisymm (ciSup_le (hmax k)) (le_ciSup (f := fun i => v (w ⟨k, i⟩)) (Set.finite_range _).bddAbove (c k))
  have hvC : v C = (v (m : L))⁻¹ * locRatio a w c₀ v := by
    have : v τ = locRatio a w c₀ v := by
      rw [hτdef, locRatio, map_prod]
      exact Finset.prod_congr rfl fun k _ => by rw [map_zpow₀, map_div₀, hsup]
    rw [hC, map_mul, map_mul, map_inv₀, hvk, this, _root_.mul_one]
  have hvm : v (m : L) ≠ 0 := (FinitePlace.pos_iff.2 hmL).ne'
  refine ⟨fun x => ?_, ?_⟩
  · rw [hall, map_mul, hvC]
    exact mul_le_of_le_one_right (hvC ▸ apply_nonneg v C) (hA₁ _)
  · have hU : (m : Ω) • b i ∈ flagStep Ω b₀ (i + 1) := by
      rw [← hfl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp, rfl⟩)
    have hfm : f ((m : Ω) • b i) = (m : Ω) * (m : Ω) := by
      rw [hfe, map_smul, hdual i i]; simp
    have hval : ValAt ξ zA (f ((m : Ω) • b i)) ((m : A) * (m : A)) := by
      rw [hfm]; exact val_mul (val_natCast h m) (val_natCast h m)
    obtain ⟨d, n, x, x', vv, hd, hn, hgx, hvv, hl, hnx⟩ := hg2 _ _ (hmb i) hval
    have hxF : x ∈ F₁ := (hF₁ x).2 ⟨(n : 𝓞 L), Nat.cast_ne_zero.2 hn, by
      rw [hnx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Submodule.smul_mem _ _ hU, vv, hvv, hl⟩)⟩
    refine ⟨⟨x, hxF⟩, le_of_eq ?_⟩
    have e4 : algebraMap A L (algebraMap (𝓞 L) A d * ((m : A) * (m : A))) =
        algebraMap (𝓞 L) L d * ((m : L) * (m : L)) := by
      simp [IsScalarTower.algebraMap_apply (𝓞 L) A L]
    rw [hall, map_mul, hvC, hgx, e4, map_mul, map_mul, hv d hd]
    field_simp
end GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
