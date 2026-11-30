-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.RootIso.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:09:34.988852+00:00
-- url     : https://prove2.me/submissions/a60a87ae-d46c-4065-b069-10c0bc683c23

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_21.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DegreeLatticeQuotientFormsStatement
import Definitions.hex_64.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagVectorBundleTransportStatement
import Definitions.hex_be.hex_80.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLinesStatement
import Definitions.hex_ea.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompare
import Theorems.hex_31.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_specializes_iso
import Theorems.hex_3e.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_coordsAt_iso
import Theorems.hex_b2.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_secNorm_iso
import Theorems.hex_4b.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_secNorm_scale
import Theorems.hex_94.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_flagStep_comp
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_exists_scale
import Theorems.hex_0e.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_gr_scale
import Theorems.hex_35.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_isDegOn_move
import Theorems.hex_4e.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_frame_move
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_41.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Flag_gr_gen_of_isFlagVBOn
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_T_degree_lattice_quotient_forms
import Theorems.hex_91.hex_5b.Thm_GlobalTheory_T_flag_vector_bundle_transport
import Theorems.hex_a4.hex_9f.Thm_GlobalTheory_T_section_norm_isomorphic_lines


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
theorem _root_.solution (e : X' ≅ X) {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω) ⟶ X'}
    (hξ : ξ' ≫ e.hom = ξ) {G : Over X} [GrpObj G] {G' : Over X'} [GrpObj G'] {Li Li' : Type} [AddCommGroup Li]
    [Module Ω Li] [AddCommGroup Li'] [Module Ω Li'] (M : LieModel G ξ Li) (M' : LieModel G' ξ' Li')
    (Lb : LB G.left) (Lb' : LB G'.left) (φ : Li ≃ₗ[Ω] Li') (V : Lat ξ Li) (V' : Lat ξ' Li') {r : ℕ}
    (b b' : Fin r → _) (j : Fin r) (n : ℤ) (hb' : LinearIndependent Ω b')
    (hfl' : V'.IsFlagVBOn Set.univ b')
    {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (y : (Σ k, ι k) → Ω) (L L' : HermLine ι)
    (e₀ e₀' : Ω) (Int : (Spec (CommRingCat.of ℂ) ⟶ X) → Prop) (Int' : (Spec (CommRingCat.of ℂ) ⟶ X') → Prop)
    (tie : CoordTie ℤ ξ fun c' : (k : K) → ι k => ∏ k, y ⟨k, c' k⟩) (hB : Birational y)
    (hV : ∀ (q : Cpt ξ') (h : genPt ξ ⤳ e.hom q.1) (v : Li), v ∈ V ⟨e.hom q.1, h⟩ ↔ φ v ∈ V' q)
    (hF : ∀ k : ℕ, (flagStep Ω b k).map (φ : Li →ₗ[Ω] Li') = flagStep Ω b' k)
    (hI : ∀ z : Spec (CommRingCat.of ℂ) ⟶ X', (Int' z ↔ Int (z ≫ e.hom)) ∧ (Int' z →
      ∀ (b : Fin r → Li) (Γ : Matrix (Fin r) (Fin r) ℂ),
        M.GramAt Lb (z ≫ e.hom) b Γ ↔ M'.GramAt Lb' z (fun i => φ (b i)) Γ))
    (hD : (Lat.tens (fun _ : Unit => V.gr b j) fun _ => n).IsDegOn Set.univ y L.a e₀)
    (hD' : (Lat.tens (fun _ : Unit => V'.gr b' j) fun _ => n).IsDegOn Set.univ y L'.a e₀')
    (hH : ∀ (z : Spec (CommRingCat.of ℂ) ⟶ X) (w : (Σ k, ι k) → ℂ), CoordsAt ξ y z w → Int z →
      ∀ t ν, M.IsGrNorm Lb V b j z t ν → SecNorm ξ y L e₀ z w (t ^ n) (ν ^ n))
    (hH' : ∀ (z : Spec (CommRingCat.of ℂ) ⟶ X') (w : (Σ k, ι k) → ℂ), CoordsAt ξ' y z w → Int' z →
      ∀ t ν, M'.IsGrNorm Lb' V' b' j z t ν → SecNorm ξ' y L' e₀' z w (t ^ n) (ν ^ n))
    (hG : ∀ z : Spec (CommRingCat.of ℂ) ⟶ X, Int z → ∃ (h : genPt ξ ⤳ centre z) (c : Fin r → Li)
      (Γ : Matrix (Fin r) (Fin r) ℂ), (∀ k, flagStep Ω c k = flagStep Ω b k) ∧ V.IsFrameAt c ⟨centre z, h⟩ ∧
        M.GramAt Lb z c Γ ∧ Γ.PosDef) :
    IsoLineOn (mCoordIdeal y) {w | ∃ z : Spec (CommRingCat.of ℂ) ⟶ X, CoordsAt ξ y z w ∧ Int z} L L' := by
  have hF' : ∀ s : ℕ, flagStep Ω b' s = flagStep Ω (fun k => φ (b k)) s := fun s => by
    rw [← hF s]
    exact (flagStep_comp (φ : Li →ₗ[Ω] Li') b s).symm
  obtain ⟨μ, hμ, hμb⟩ := exists_scale hF' hb' j
  have hmem : ∀ (q : Cpt ξ') (h : genPt ξ ⤳ e.hom q.1) (x : Ω),
      x ∈ V'.gr b' j q ↔ μ * x ∈ V.gr b j ⟨e.hom q.1, h⟩ := by
    intro q h x
    refine (gr_scale V' j hμ (hF' j) hμb q x).trans ?_
    have := (GlobalTheory.T.flag_vector_bundle_transport X X' Ω ξ ξ' e Li Li' φ V V' r b hξ hV).2 j q h
    exact Set.ext_iff.1 this (μ * x)
  have hmove := isDegOn_move e hξ hμ (fun q => Flag.gr_gen_of_isFlagVBOn hfl' (Set.mem_univ q) j) hmem n hD'
  have he0 : e₀ ≠ 0 := hD.1
  have hκ : μ ^ n ≠ 0 := zpow_ne_zero _ hμ
  set ρ : Ω := μ ^ n * e₀' / e₀ with hρ
  have hρe : ρ * e₀ = μ ^ n * e₀' := by rw [hρ]; field_simp
  have hD₂ : (Lat.tens (fun _ : Unit => V.gr b j) fun _ => n).IsDegOn Set.univ y L'.a (ρ • e₀) := by
    rw [smul_eq_mul, hρe]
    exact hmove
  have hne : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0 := by
    obtain ⟨c, hc⟩ := tie.cover ⟨genPt ξ, specializes_rfl⟩
    exact fun k => ⟨c k, fun h0 => hc.1 (Finset.prod_eq_zero (Finset.mem_univ k) h0)⟩
  obtain ⟨f, g, hfg, hval⟩ := GlobalTheory.T.degree_lattice_quotient_forms X Ω ξ K ι y Ω _ L.a L'.a e₀ ρ tie hB hne hD hD₂
  refine ⟨f, g, hfg, ?_⟩
  rintro w ⟨z, hzw, hzI⟩ u v huv hu
  obtain ⟨z', rfl⟩ : ∃ z', z = z' ≫ e.hom := ⟨z ≫ e.inv, by simp⟩
  obtain ⟨h, c, Γ, hcb, hfr, hgram, hpos⟩ := hG _ hzI
  obtain ⟨t₀, -, ht⟩ := exists_scale hcb hfr.1 j
  have hN : M.IsGrNorm Lb V b j (z' ≫ e.hom) t₀ _ := ⟨h, c, Γ, hcb, hfr, ht, hgram, hpos, rfl⟩
  have hνpos := hN.pos
  have s1 := hH _ w hzw hzI t₀ _ hN
  have hI' : Int' z' := (hI z').1.2 hzI
  subst hξ
  have h' : genPt ξ' ⤳ centre z' := specializes_iso e h
  have hfr' : V'.IsFrameAt (fun k => φ (c k)) ⟨centre z', h'⟩ :=
    frame_move e rfl φ ⟨centre z', h'⟩ h (hV ⟨centre z', h'⟩ h) hfr
  have hcls : φ (c j) - (t₀ / μ) • b' j ∈ flagStep Ω b' j := by
    have a1 : φ (c j) - t₀ • φ (b j) ∈ flagStep Ω b' j := by
      rw [← hF]
      refine ⟨c j - t₀ • b j, ht, ?_⟩
      simp
    have a2 : b' j - μ • φ (b j) ∈ flagStep Ω b' j := by
      rw [hF' j]
      exact hμb
    have : φ (c j) - (t₀ / μ) • b' j = (φ (c j) - t₀ • φ (b j)) - (t₀ / μ) • (b' j - μ • φ (b j)) := by
      simp only [smul_sub, smul_smul, div_mul_cancel₀ _ hμ]
      abel
    rw [this]
    exact sub_mem a1 (Submodule.smul_mem _ _ a2)
  have hstep : ∀ k : ℕ, flagStep Ω (fun k => φ (c k)) k = flagStep Ω b' k := fun k => by
    refine (flagStep_comp (φ : Li →ₗ[Ω] Li') c k).trans ?_
    rw [hcb k]
    exact hF k
  have hN' : M'.IsGrNorm Lb' V' b' j z' (t₀ / μ) _ :=
    ⟨h', fun k => φ (c k), Γ, hstep, hfr', hcls, ((hI z').2 hI' c Γ).1 hgram, hpos, rfl⟩
  have s2 := hH' z' w ((coordsAt_iso e ξ' z' y w).1 hzw) hI' _ _ hN'
  have s3 := secNorm_scale (secNorm_iso e s2) hκ
  have et : μ ^ n * (t₀ / μ) ^ n = t₀ ^ n := by
    rw [← mul_zpow, mul_div_cancel₀ _ hμ]
  rw [et, ← hρe] at s3
  have key := GlobalTheory.T.section_norm_isomorphic_lines X Ω _ K ι y L L' e₀ ρ (t₀ ^ n) f g u v _ w _ tie.gen hzw he0 hfg hval s1 s3
    (zpow_pos hνpos n) huv hu
  have hpt : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0 := fun k => (hzw.1 k).imp fun _ hc => hc.ne_zero
  have hA := L.pos w hpt
  have hu' : ‖evC w u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  show (0 : ℝ) = Real.log (‖evC w v‖ / ‖evC w u‖ * L'.h w / L.h w)
  have : ‖evC w v‖ / ‖evC w u‖ * L'.h w / L.h w = 1 := by
    rw [div_mul_eq_mul_div, key]
    field_simp
  rw [this, Real.log_one]
end GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
