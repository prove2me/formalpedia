-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:32:18.7069+00:00
-- url     : https://prove2.me/submissions/1c38b018-c857-42ee-814b-e0a3ec337999

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_99.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AppLEBasicOpenIsStandardSmooth
import Definitions.hex_60.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDualElements
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
import Definitions.hex_6d.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExpChartStandardSmooth
import Theorems.hex_d8.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_le_dual
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_ptU_over
import Theorems.hex_cb.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_ptV_over
import Theorems.hex_91.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_ptV_fst
import Theorems.hex_d8.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_le_one_left
import Theorems.hex_a3.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_val_one_left
import Theorems.hex_a3.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_snd_val_comp
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_fst_val
import Theorems.hex_45.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_exists_lift
import Theorems.hex_1b.hex_9f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_isStandardSmooth_basicOpen
import Theorems.hex_56.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_exists_chart
import Theorems.hex_29.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_lie_der_basis
import Theorems.hex_9a.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_tan_base
import Theorems.hex_e6.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_tan_der
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_valR_cst
import Theorems.hex_39.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_val_cst
import Theorems.hex_65.hex_fc.Thm_GlobalTheory_CompanionTheory_ExpChart_DualElements_exists_dual_elements
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_db.hex_63.Thm_GlobalTheory_HolHom_le_basicOpen_iff
import Theorems.hex_f0.hex_45.Thm_GlobalTheory_HolHom_le_preimage_dual_iff
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_12.hex_a7.Thm_GlobalTheory_UU_BiTriv_val_one_left
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords
open GlobalTheory.HolHom GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] (g : ℕ) (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) (φ : R →+* ℂ), Smooth G.hom →
  ∃ (V : G.left.Opens) (t : Fin g → Γ(G.left, V)) (ρ : R), IsAffineOpen V ∧ φ ρ ≠ 0 ∧ (GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.cst G.hom V).IsStandardSmooth ∧
    (∀ θ : R →+* ℂ, θ ρ ≠ 0 → ⊤ ≤ (1 : Over.mk (spMap θ) ⟶ G).left ⁻¹ᵁ V ∧ (∀ c, valAt' (1 : Over.mk (spMap θ) ⟶ G).left V (t c) = 0) ∧
      ∀ a c, TrivSqZeroExt.snd (valR (spMap (dualMap θ) ≫ (M.pt (Pi.single a 1)).left) V (t c)) = if a = c then 1 else 0) ∧
    ∀ f : Γ(G.left, V), ∃ (u : R) (k : ℕ), ∀ θ : R →+* ℂ, θ ρ ≠ 0 → valAt' (1 : Over.mk (spMap θ) ⟶ G).left V f * θ ρ ^ k = θ u := by
  intro R _ G _ g M φ hs
  obtain ⟨V₁, r, hV₁, hφr, hss, hle⟩ := GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.exists_chart R G φ hs
  let β : R →+* Localization.Away r := algebraMap R (Localization.Away r)
  obtain ⟨φ', rfl⟩ : ∃ φ' : Localization.Away r →+* ℂ, φ'.comp β = φ := exists_lift r φ hφr
  have hle' : ⊤ ≤ ptU G β ⁻¹ᵁ V₁ := hle
  letI alg : Algebra R Γ(G.left, V₁) := (cst G.hom V₁).toAlgebra
  have hv : ∀ a : Fin g, ⊤ ≤ ptV M β (Pi.single a 1) ⁻¹ᵁ V₁ := fun a => le_dual (ptV_fst M β _) hle'
  let E := evalHom (ptU G β) V₁ hle'
  let v : Fin g → (Γ(G.left, V₁) →+* DualNumber (Localization.Away r)) :=
    fun a => evalHom (ptV M β (Pi.single a 1)) V₁ (hv a)
  have hEv : ∀ f, E f = valR (ptU G β) V₁ f := fun f => (valR_eq _ _ hle' f).symm
  have hvv : ∀ a f, v a f = valR (ptV M β (Pi.single a 1)) V₁ f := fun a f => (valR_eq _ _ (hv a) f).symm
  have h1 : ∀ x : R, E (algebraMap R Γ(G.left, V₁) x) = β x :=
    fun x => valR_cst G.hom V₁ β (ptU G β) (ptU_over β) hle' x
  have h2 : ∀ a (x : R), TrivSqZeroExt.snd (v a (algebraMap R Γ(G.left, V₁) x)) = 0 := fun a x => by
    have := valR_cst G.hom V₁ ((algebraMap _ (DualNumber (Localization.Away r))).comp β)
      (ptV M β (Pi.single a 1)) (ptV_over M β _) (hv a) x
    show TrivSqZeroExt.snd (evalHom (ptV M β (Pi.single a 1)) V₁ (hv a) (cst G.hom V₁ x)) = 0
    rw [this]
    simp [TrivSqZeroExt.algebraMap_eq_inl]
  have h3 : ∀ a x, TrivSqZeroExt.fst (v a x) = E x := fun a x => by
    rw [hvv, hEv, fst_val M β _ (hv a)]
  have h4 : ∀ c : Fin g → ℂ, (∀ x, ∑ a, c a * φ' (TrivSqZeroExt.snd (v a x)) = 0) → c = 0 := by
    intro c hc
    obtain ⟨c₀, -, hu⟩ := GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.lie_der_basis R G g M (φ'.comp β) hs V₁ hV₁ (le_one_left β φ' hle') 0
      (fun _ => rfl) (fun f f' => by simp)
    have e1 := hu c fun f => by
      have := hc f
      simp only [hvv] at this
      simp only [snd_val_comp M β φ' _ (hv _)]
      exact this.symm
    have e2 := hu 0 fun f => by simp
    exact e1.trans e2.symm
  obtain ⟨ρ', t', hρ', hE, hvt⟩ := GlobalTheory.CompanionTheory.ExpChart.DualElements.exists_dual_elements R Γ(G.left, V₁) r g E v φ' h1 h2 h3 h4
  let s : Γ(G.left, V₁) := cst G.hom V₁ (r * ρ')
  have hVle : G.left.basicOpen s ≤ V₁ := G.left.basicOpen_le s
  let res : Γ(G.left, V₁) →+* Γ(G.left, G.left.basicOpen s) := (G.left.presheaf.map (homOfLE hVle).op).hom
  have hloc := hV₁.isLocalization_basicOpen s
  have hunit : IsUnit (res s) := IsLocalization.Away.algebraMap_isUnit s
  have hfac : res s = res (cst G.hom V₁ r) * res (cst G.hom V₁ ρ') := by
    show res (cst G.hom V₁ (r * ρ')) = _
    rw [map_mul, map_mul]
  obtain ⟨w, hw⟩ : ∃ w, res (cst G.hom V₁ ρ') * w = 1 :=
    (isUnit_of_mul_isUnit_right (hfac ▸ hunit)).exists_right_inv
  have key : ∀ θ' : Localization.Away r →+* ℂ, (θ'.comp β) (r * ρ') ≠ 0 →
      ⊤ ≤ (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left ⁻¹ᵁ G.left.basicOpen s ∧
      (∀ f, valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) (res f) = θ' (E f)) ∧
      (∀ a b, valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) (a * b) =
        valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) a *
          valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) b) ∧
      (∀ a (n : ℕ), valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) (a ^ n) =
        valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) a ^ n) ∧
      θ' (β ρ') * valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) w = 1 := by
    intro θ' hθ
    have hx1 := le_one_left β θ' hle'
    have hx : ⊤ ≤ (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left ⁻¹ᵁ G.left.basicOpen s :=
      (le_basicOpen_iff _ hx1 s).2 (by
        show valAt' _ V₁ (cst G.hom V₁ (r * ρ')) ≠ 0
        rw [val_cst V₁ (1 : Over.mk (spMap (θ'.comp β)) ⟶ G) hx1]
        exact hθ)
    have hval : ∀ f, valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) (res f) = θ' (E f) := by
      intro f
      have e : valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) (res f) =
          valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left V₁ f := valR_res _ hVle f hx
      rw [e, val_one_left β θ' hle', hEv]
    have hmul : ∀ a b, valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) (a * b) =
        valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) a *
          valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) b := fun a b => by
      simp only [valAt'_eq_valR, valR_eq _ _ hx, map_mul]
    refine ⟨hx, hval, hmul, fun a n => ?_, ?_⟩
    · simp only [valAt'_eq_valR, valR_eq _ _ hx, map_pow]
    · have e := congrArg (valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s)) hw
      rw [hmul, hval] at e
      have e1 : valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) 1 = 1 := by
        simp only [valAt'_eq_valR, valR_eq _ _ hx, map_one]
      rw [e1] at e
      have e2 : E (cst G.hom V₁ ρ') = β ρ' := h1 ρ'
      rwa [e2] at e
  have hsplit : ∀ θ : R →+* ℂ, θ (r * ρ') ≠ 0 → ∃ θ' : Localization.Away r →+* ℂ, θ'.comp β = θ :=
    fun θ hθ => exists_lift r θ (left_ne_zero_of_mul (by rwa [map_mul] at hθ))
  refine ⟨G.left.basicOpen s, fun c => res (t' c) * w, r * ρ', hV₁.basicOpen s, ?_,
    isStandardSmooth_basicOpen G.hom hV₁ hss s, ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hφr hρ'
  · intro θ hθ
    obtain ⟨θ', rfl⟩ := hsplit θ hθ
    obtain ⟨hx, hval, hmul, -, hwv⟩ := key θ' hθ
    refine ⟨hx, fun c => ?_, fun a c => ?_⟩
    · beta_reduce
      rw [hmul, hval, hE, map_zero, zero_mul]
    · beta_reduce
      obtain ⟨D, hD, hL⟩ := tan_der (tan_base M (θ'.comp β) (Pi.single a 1)) hx
      have hy : ⊤ ≤ (spMap (dualMap (θ'.comp β)) ≫ (M.pt (Pi.single a 1)).left) ⁻¹ᵁ G.left.basicOpen s :=
        (le_preimage_dual_iff (tan_base M (θ'.comp β) (Pi.single a 1)) _).2 hx
      have e : valR (spMap (dualMap (θ'.comp β)) ≫ (M.pt (Pi.single a 1)).left) (G.left.basicOpen s) (res (t' c)) =
          valR (spMap (dualMap (θ'.comp β)) ≫ (M.pt (Pi.single a 1)).left) V₁ (t' c) := valR_res _ hVle _ hy
      have e' : D (res (t' c)) = θ' (TrivSqZeroExt.snd (v a (t' c))) := by
        rw [hD, e, snd_val_comp M β θ' _ (hv a), hvv]
      rw [← hD, hL, hval, hE, map_zero, zero_mul, zero_add, e', hvt]
      split_ifs
      · rw [mul_comm]; exact hwv
      · simp
  · intro f
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj s f
    obtain ⟨l, u, hu⟩ := IsLocalization.Away.surj r (E a)
    refine ⟨u * ρ' ^ l, m + l, fun θ hθ => ?_⟩
    obtain ⟨θ', rfl⟩ := hsplit θ hθ
    obtain ⟨hx, hval, hmul, hpow, -⟩ := key θ' hθ
    have hs' : valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) (res s) =
        (θ'.comp β) (r * ρ') := by
      rw [hval]
      have e2 : E (cst G.hom V₁ (r * ρ')) = β (r * ρ') := h1 _
      show θ' (E (cst G.hom V₁ (r * ρ'))) = _
      rw [e2]
      rfl
    have e1 : valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s) f *
        ((θ'.comp β) (r * ρ')) ^ m = θ' (E a) := by
      rw [← hs', ← hpow, ← hmul, ← hval]
      exact congrArg (valAt' (1 : Over.mk (spMap (θ'.comp β)) ⟶ G).left (G.left.basicOpen s)) ha
    have e2 : θ' (E a) * θ' (β r) ^ l = θ' (β u) := by
      rw [← map_pow, ← map_mul]
      exact congrArg θ' hu
    have e3 : (θ'.comp β) (r * ρ') = θ' (β r) * θ' (β ρ') := by
      simp only [RingHom.comp_apply, map_mul]
    have e4 : (θ'.comp β) (u * ρ' ^ l) = θ' (β u) * θ' (β ρ') ^ l := by
      simp only [RingHom.comp_apply, map_mul, map_pow]
    rw [e4, ← e2, ← e1, e3]
    ring
end GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords
