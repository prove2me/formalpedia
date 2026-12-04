-- Prove2me | solution 1 for GlobalTheory.PlaceInt.exists_ramified_eigenLifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:24.798416+00:00
-- url     : https://prove2.me/submissions/cb7c8104-8f69-44ee-b1ea-058ad45ee580

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_79.hex_11.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamLift
import Definitions.hex_50.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamVal
import Definitions.hex_f9.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamData
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBound
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRingOfIntegersLift
import Definitions.hex_9b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRamifiedEigenLiftsOfChartDirections
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_EigRam_exists_pairs_sides
import Theorems.hex_71.hex_37.Thm_GlobalTheory_EigRam_exists_delta
import Theorems.hex_58.hex_40.Thm_GlobalTheory_EigRam_bound_of_den
import Theorems.hex_45.hex_33.Thm_GlobalTheory_EigRam_isRQ_of_nonunit
import Theorems.hex_f5.hex_6f.Thm_GlobalTheory_EigRam_isIntegral_mul_dual
import Theorems.hex_59.hex_7a.Thm_GlobalTheory_EigRam_sum_embeddings
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_12.hex_af.Thm_Formalism_L2_Pj_embK_coe
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b4.hex_09.Thm_GlobalTheory_PlaceInt_exists_ringOfIntegers_lift
import Theorems.hex_f2.hex_ea.Thm_GlobalTheory_PlaceInt_integralBiext_gauge_eig_bound
import Theorems.hex_3b.hex_cf.Thm_GlobalTheory_PlaceInt_placeIdem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_62.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_ERam_comp_D
import Theorems.hex_66.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_ERam_eigLiftRam_core
import Theorems.hex_6c.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_ERam_eqv_D
import Theorems.hex_74.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_ERam_ev_D
import Theorems.hex_62.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_TB_SCPf_nablaL_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.G.TB.SCPf.nablaL_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.EigRam ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
namespace GlobalTheory.PlaceInt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), IsGalois ℚ E → ∀ (p a m : ℕ), p.Prime → ¬ IsUnit (p : T.V) → ¬ p ∣ m → (NumberField.discr E).natAbs = p ^ a * m → (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsPrime → (p : 𝓞 E) ∈ 𝔭 → ∃ x ∈ 𝔭, H.bar x ∉ 𝔭) → ∀ e : ℕ, 0 < e → letI := io.toAlgebra; ∃ (π : Type) (_ : Fintype π) (_ : DecidableEq π) (cc : (E →+* ℂ) → π) (s : (E →+* ℂ) → Bool), (∀ τ, cc (ComplexEmbedding.conjugate τ) = cc τ ∧ s (ComplexEmbedding.conjugate τ) ≠ s τ) ∧ ∃ (φ : Lt1 Dw → Fin (chD C.ch) → T.V) (ψ : Lt1 Dw → Fin (chD C.ch) → T.Fr), (∀ ℓ i, (((-((vV T.V (p : T.Fr) : ℝ) / e * ((a : ℝ) / Module.finrank ℚ E))) : ℝ) : EReal) ≤ nval T.V e (ψ ℓ i)) ∧ (∀ ℓ ℓ' : Lt1 Dw, ℓ'.1 ≠ ComplexEmbedding.conjugate ℓ.1 → ∑ i, (algebraMap T.V T.Fr (φ ℓ' i) + ψ ℓ' i - (TB.sg1 T.Fr C.ch.h).mulVec (C.ch.uvec ℓ') i) * C.ch.uvec ℓ i = 0) ∧ TB.OppositePairVanishing T.Fr (fun ℓ : Lt1 Dw => cc ℓ.1) (fun ℓ => s ℓ.1) (fun ℓ => (C.ch.uvec ℓ, fun i => algebraMap T.V T.Fr (φ ℓ i) - (TB.sg1 T.Fr C.ch.h).mulVec (C.ch.uvec ℓ) i)) (fun ℓ => (C.ch.uvec ℓ, fun i => algebraMap T.V T.Fr (φ ℓ i) - (TB.sg1 T.Fr C.ch.h).mulVec (C.ch.uvec ℓ) i)) ∧ TB.OppositePairVanishing T.Fr (fun ℓ : Lt1 Dw => cc ℓ.1) (fun ℓ => s ℓ.1) (fun ℓ => (0, ψ ℓ)) (fun ℓ => (C.ch.uvec ℓ, fun i => algebraMap T.V T.Fr (φ ℓ i) - (TB.sg1 T.Fr C.ch.h).mulVec (C.ch.uvec ℓ) i)) ∧ TB.OppositePairVanishing T.Fr (fun ℓ : Lt1 Dw => cc ℓ.1) (fun ℓ => s ℓ.1) (fun ℓ => (C.ch.uvec ℓ, fun i => algebraMap T.V T.Fr (φ ℓ i) - (TB.sg1 T.Fr C.ch.h).mulVec (C.ch.uvec ℓ) i)) (fun ℓ => (0, ψ ℓ)) := by
  classical
  intro E _ _ _ H Dw l Xo c _ hstar T io y C hG p a m hp hpV hm hd hmove e _
  letI := io.toAlgebra
  obtain ⟨B, hB, hall⟩ := integralBiext_gauge_eig_bound E H Dw l Xo c hstar T io y C
  obtain ⟨hc, -, heig0, -⟩ := hall B hB
  have hinj : Function.Injective (algebraMap T.V T.Fr) := IsFractionRing.injective T.V T.Fr
  have hRQ : TB.IsRQ (R := T.V) T.Fr := isRQ_of_nonunit p hp.ne_zero hpV
  have huv : ∀ ℓ, C.ch.uvec ℓ = fun i => algebraMap T.V T.Fr (C.uvecT ℓ i) :=
    fun ℓ => funext (C.gen.1.2.2.2.2.2.2 ℓ)
  let ψ : (E →+* ℂ) → E →+* T.Fr := fun τ => io.comp (embF c τ)
  let χ : (E →+* ℂ) → 𝓞 E →+* T.Fr := fun τ => (ψ τ).comp (algebraMap (𝓞 E) E)
  choose σ hσ using fun τ => exists_ringOfIntegers_lift E T.V T.Fr (ψ τ)
  have hconj : ∀ (τ : E →+* ℂ) (x : 𝓞 E), χ (ComplexEmbedding.conjugate τ) x = χ τ (star x) := by
    intro τ x
    show io (embK c _ x) = io (embK c τ (star x))
    congr 1
    apply Subtype.ext
    show ((embK c _ x : c.F) : ℂ) = ((embK c τ (star x) : c.F) : ℂ)
    rw [embK_coe, embK_coe, ComplexEmbedding.conjugate_coe_eq, hstar, H.bar_eq,
      NumberField.IsCMField.complexEmbedding_complexConj]
  have hχinj : ∀ t t', t ≠ t' → ∃ a, χ t a ≠ χ t' a := by
    intro t t' hne
    by_contra hall
    push Not at hall
    apply hne
    refine IsFractionRing.ringHom_ext (A := 𝓞 E) fun x => ?_
    exact congrArg (fun z : c.F => (z : ℂ)) (io.injective (hall x))
  have hχsep : ∀ t t', t' ≠ ComplexEmbedding.conjugate t → ∃ a, χ t a ≠ χ t' (star a) := by
    intro t t' hne
    obtain ⟨a, ha⟩ := hχinj _ _ hne
    refine ⟨star a, ?_⟩
    rw [star_star, ← hconj]
    exact ha.symm
  have htr : ∀ x : E, ∑ t, ψ t x = ((Algebra.trace ℚ E x : ℚ) : T.Fr) := by
    intro x
    have h1 : ∑ t, embF c t x = ((Algebra.trace ℚ E x : ℚ) : c.F) := by
      apply (algebraMap c.F ℂ).injective
      rw [map_sum, map_ratCast, ← sum_embeddings]
      rfl
    have h2 := congrArg io h1
    rw [map_sum, map_ratCast] at h2
    exact h2
  have hNmem : (((discr E).natAbs : ℕ) : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E) := by
    have h1 := Ideal.absNorm_mem (differentIdeal ℤ (𝓞 E))
    rwa [NumberField.absNorm_differentIdeal (K := E)] at h1
  have hN0 : (discr E).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero E)
  have hNint := isIntegral_mul_dual _ hNmem
  let pl : (E →+* ℂ) → Ideal (𝓞 E) := fun τ => (maximalIdeal T.V).comap (σ τ)
  let cjP : Ideal (𝓞 E) → Ideal (𝓞 E) := fun I => I.comap (starRingEnd (𝓞 E))
  have hσc : ∀ τ x, σ (ComplexEmbedding.conjugate τ) x = σ τ (star x) := by
    intro τ x
    apply hinj
    rw [hσ, hσ]
    exact hconj τ x
  have hpl : ∀ t, pl (ComplexEmbedding.conjugate t) = cjP (pl t) := by
    intro t
    ext x
    simp only [pl, cjP, Ideal.mem_comap, hσc, starRingEnd_apply]
  have hcj : ∀ w, cjP (cjP w) = w := by
    intro w
    ext x
    simp only [cjP, Ideal.mem_comap, starRingEnd_apply, star_star]
  have hplp : ∀ t, (pl t).IsPrime := fun t => Ideal.comap_isPrime _ _
  have hpmem : ∀ t, (p : 𝓞 E) ∈ pl t := by
    intro t
    show σ t (p : 𝓞 E) ∈ maximalIdeal T.V
    rw [map_natCast]
    exact hpV
  have hpl0 : ∀ t, pl t ≠ ⊥ := by
    intro t h
    have := hpmem t
    rw [h] at this
    exact (Nat.cast_ne_zero.2 hp.ne_zero) ((Submodule.mem_bot _).1 this)
  have hne : ∀ t, cjP (pl t) ≠ pl t := by
    intro t h
    obtain ⟨x, hx, hx'⟩ := hmove _ (hplp t) (hpmem t)
    rw [← h] at hx
    rw [← hstar] at hx'
    exact hx' hx
  obtain ⟨cc, s, hpair⟩ := exists_pairs_sides pl cjP hcj hne
  have hplace : ∀ w : Ideal (𝓞 E), ∃ (n : ℕ) (b : Fin n → 𝓞 E) (a : Fin n → T.V), ∀ t,
      ERam.evD (χ t) b (fun i => algebraMap T.V T.Fr (a i)) = if pl t = w then 1 else 0 := by
    intro w
    by_cases hw : ∃ t, pl t = w
    · obtain ⟨t0, rfl⟩ := hw
      obtain ⟨n, b, a, h⟩ := placeIdem E T.V T.Fr (pl t0) (hplp t0) (hpl0 t0)
      refine ⟨n, b, a, fun t => (h (ψ t)).trans (if_congr ?_ rfl rfl)⟩
      have hmem : ∀ x : 𝓞 E, ψ t (x : E) ∈ algebraMap T.V T.Fr '' (maximalIdeal T.V : Set T.V) ↔ x ∈ pl t := by
        intro x
        rw [← hσ, hinj.mem_set_image]
        rfl
      simp only [hmem]
      exact ⟨fun h' => Ideal.ext fun x => (h' x).symm, fun h' x => by rw [h']⟩
    · refine ⟨0, Fin.elim0, Fin.elim0, fun t => ?_⟩
      rw [if_neg fun h => hw ⟨t, h⟩]
      simp [ERam.evD]
  choose nP bP aP hP using hplace
  choose δ hδ hδv using fun τ => exists_delta (σ τ) p a m hp hpV hm hd
  have hn : 0 < Module.finrank ℚ E := Module.finrank_pos
  have hp0 : (p : T.V) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hδ0 : ∀ τ, ψ τ (δ τ : E) ≠ 0 := by
    intro τ h
    rw [← hσ, map_eq_zero_iff _ hinj] at h
    have h2 := hδv τ
    rw [h, zero_pow hn.ne', zero_dvd_iff] at h2
    exact pow_ne_zero _ hp0 h2
  obtain ⟨φ, ψ', h1, h2, h3, h4, h5⟩ := ERam.eigLiftRam_core hRQ B (gaugeOf C) hc (fun ℓ : Lt1 Dw => ℓ.1) χ
    ComplexEmbedding.conjugate hχsep hχinj C.uvecT (fun ℓ a => by rw [← huv]; exact heig0 ℓ a)
    (fun _ => ERam.nI E) (fun _ => ERam.bD _ hNint) (fun t => ERam.cD (ψ t) _) (fun t => ERam.eqv_D _ _ hNint)
    (ERam.comp_D ψ (fun x => by rw [htr, eq_ratCast]) _ hN0 hNint _)
    (ERam.comp_D ψ (fun x => by rw [htr, eq_ratCast]) _ hN0 hNint _)
    pl cjP hpl nP bP aP (fun w t => by convert hP w t)
    (fun _ => ERam.nI E) (fun t => ERam.bD _ (isIntegral_mul_dual _ (hδ t))) (fun t => ERam.cD (ψ t) (δ t))
    (fun t => ERam.eqv_D _ _ _) (fun t => ERam.ev_D _ _ _ (hδ0 t)) (fun t => σ t (δ t))
    (fun t i => ⟨σ t (ERam.omF i), by
      rw [hσ, hσ, ERam.cD, mul_div_cancel₀ _ (hδ0 t)]⟩) cc s hpair
  refine ⟨Finset (E →+* ℂ), inferInstance, inferInstance, cc, s, fun τ => ?_, φ, ψ', fun ℓ i => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := hpair τ _ (hpl τ)
    exact ⟨e1.symm, e2.symm⟩
  · have := bound_of_den (k := T.Fr) _ _ hp0 _ a hn (hδv ℓ.1) _ (h1 ℓ i) e
    rwa [map_natCast] at this
  · simp only [huv]
    exact ⟨h2, h3, h4, h5⟩
end GlobalTheory.PlaceInt
