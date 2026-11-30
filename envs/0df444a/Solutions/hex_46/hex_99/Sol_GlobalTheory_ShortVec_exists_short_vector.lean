-- Prove2me | solution 1 for GlobalTheory.ShortVec.exists_short_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:18:21.006387+00:00
-- url     : https://prove2.me/submissions/5686a8f3-7539-4775-8a30-76199e2b2027

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_47.hex_d3.Def_ReciprocityTheory_SemistableReduction_SemiDegC
import Definitions.hex_ab.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankT
import Theorems.hex_82.hex_94.Thm_GlobalTheory_ShortVec_volume_ellipsoid
import Theorems.hex_59.hex_5c.Thm_GlobalTheory_ShortVec_one_lt_ratio
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5d.hex_b5.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_relIndex_ne_zero
import Theorems.hex_38.hex_50.Thm_ReciprocityTheory_GeometryOfNumbersTheory_covolume_latE
import Theorems.hex_d4.hex_f4.Thm_ReciprocityTheory_GeometryOfNumbersTheory_covolume_standardLattice
import Theorems.hex_fb.hex_3d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_ellS_props
import Theorems.hex_3f.hex_71.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFrame
import Theorems.hex_88.hex_1d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_gram_posDef
import Theorems.hex_53.hex_92.Thm_ReciprocityTheory_GeometryOfNumbersTheory_measure_div_le_ncard_inter_lattice
import Theorems.hex_28.hex_88.Thm_ReciprocityTheory_GeometryOfNumbersTheory_mem_image_of_mem_ellS
import Theorems.hex_9d.hex_6e.Thm_ReciprocityTheory_GeometryOfNumbersTheory_volume_ellS
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_17.hex_b4.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_coordLat_fg
import Theorems.hex_73.hex_f6.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_coordLat_selfDual
import Theorems.hex_be.hex_9b.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_intVec_le_coordLat
import Theorems.hex_3a.hex_89.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_spanIdx_eq_vecIdx
import Theorems.hex_6b.hex_36.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_vec_selfDual_bound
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped ComplexOrder MatrixOrder
open GlobalTheory GlobalTheory.ShortVec
open ReciprocityTheory.GeometryOfNumbersTheory
namespace GlobalTheory.ShortVec
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [StarRing E], Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ (J : Matrix (Fin 2) (Fin 2) E), Jᴴ = J → (∀ (φ : E →+* ℂ) (y : Fin 2 → E), y ≠ 0 → 0 < (φ (star y ⬝ᵥ (J *ᵥ y))).re) → ∀ Λ : Submodule (𝓞 E) (Fin 2 → E), Submodule.IsLattice E Λ → (∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, star y ⬝ᵥ (J *ᵥ x) ∈ (algebraMap (𝓞 E) E).range) → ∃ u ∈ Λ, u ≠ 0 ∧ ∀ φ : E →+* ℂ, (φ (star u ⬝ᵥ (J *ᵥ u))).re ≤ 2 * Formalism.HermitianLatticesTheory.vInv E := by
  intro E _ _ _ hCM J hJ hp Λ hΛ hdual
  classical
  have : IsTotallyComplex E := hCM.1
  have hs := hCM.2.1
  let h := fam hs J hJ hp
  have hform : ∀ σ x y, h.form σ x y = σ (star x ⬝ᵥ (J *ᵥ y)) := fun _ _ _ => rfl
  have hinv : h.IsConjInv := by
    intro σ x y
    rw [hform, hform, ComplexEmbedding.conjugate_coe_eq]
  have hfg : Λ.FG := hΛ.fg
  have hrank : latRank E Λ = 2 := by
    unfold latRank
    rw [hΛ.span_eq_top, finrank_top, Module.finrank_fin_fun]
  obtain ⟨v, hv⟩ : ∃ v : Fin 2 → (Fin 2 → E), IsFrame E Λ v := by
    have := exists_isFrame (K := E) Λ hfg
    rw [hrank] at this
    exact this
  set f := InfinitePlace.nrComplexPlaces E with hfdef
  have hfin : Module.finrank ℚ E = 2 * f := IsTotallyComplex.finrank E
  have hf : 0 < f := by
    have := Module.finrank_pos (R := ℚ) (M := E)
    omega
  have hdetpos : ∀ σ : E →+* ℂ, 0 < (h.gram σ v).det.re := fun σ => by
    have := (Complex.lt_def.1 (gram_posDef h σ hv.2.1).det_pos).1
    simpa using this
  set P := ∏ w : {w : InfinitePlace E // w.IsComplex}, (h.gram w.1.embedding v).det.re with hPdef
  have hP : 0 < P := Finset.prod_pos fun w _ => hdetpos _
  set n := (Submodule.span (𝓞 E) (Set.range v)).toAddSubgroup.relIndex Λ.toAddSubgroup with hndef
  have hn0 : n ≠ 0 := IsFrame.relIndex_ne_zero hfg hv
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  let S : ReciprocityTheory.MultiplicativeHeights.HermForm E 2 :=
    { c := starRingEnd E, c_invol := fun x => star_star x, c_emb := fun σ x => hs σ x,
      G := J, G_herm := fun a b => by
        have := congrFun (congrFun hJ b) a
        simpa [conjTranspose_apply, starRingEnd_apply] using this }
  have hSh : ∀ x y, S.h x y = star x ⬝ᵥ (J *ᵥ y) := by
    intro x y
    simp [ReciprocityTheory.MultiplicativeHeights.HermForm.h, S, dotProduct, mulVec, mul_add, mul_assoc, starRingEnd_apply]
  have hstar : ∀ z : E, z ∈ (algebraMap (𝓞 E) E).range → star z ∈ (algebraMap (𝓞 E) E).range := by
    rintro _ ⟨w, rfl⟩
    have hw : IsIntegral ℤ (w : E) := w.2
    exact ⟨⟨star (w : E), hw.map (starRingEnd E).toIntAlgHom⟩, rfl⟩
  have hsd : ReciprocityTheory.MultiplicativeHeights.IsSelfDual S Λ := by
    refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨w, hw⟩ := (hdual y).1 hy x hx
      exact ⟨w, by rw [hSh]; exact hw⟩
    · refine (hdual x).2 fun y hy => ?_
      obtain ⟨w, hw⟩ := hx y hy
      have e : star y ⬝ᵥ (J *ᵥ x) = star (S.h x y) := by
        rw [hSh, star_form hJ]
      rw [e]
      exact hstar _ (RingHom.mem_range.2 ⟨w, hw⟩)
  have hb : ReciprocityTheory.MultiplicativeHeights.IsKBasisIn Λ v := ⟨hv.1, hv.2.1, hv.2.2⟩
  have hbound := ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.vec_selfDual_bound
    (ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.coordForm S v) _
    (ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.coordLat_fg hfg hb) (ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.intVec_le_coordLat hb)
    (ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.coordLat_selfDual hb hsd)
  rw [← ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.spanIdx_eq_vecIdx hb] at hbound
  set a := (ReciprocityTheory.MultiplicativeHeights.hGram S v).det with hadef
  have hbound' : ((|Algebra.norm ℚ a| : ℚ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h0 : |Algebra.norm ℚ a| ≤ (n : ℚ) ^ 2 := hbound
    exact_mod_cast h0
  have hgram : ∀ σ : E →+* ℂ, h.gram σ v = (ReciprocityTheory.MultiplicativeHeights.hGram S v).map σ := by
    intro σ
    ext i j
    simp only [ReciprocityTheory.GeometryOfNumbersTheory.HermFam.gram, Matrix.of_apply, Matrix.map_apply, ReciprocityTheory.MultiplicativeHeights.hGram,
      hSh, hform]
  have hdetσ : ∀ σ : E →+* ℂ, (h.gram σ v).det = σ a := by
    intro σ
    rw [hgram, RingHom.map_det]
    rfl
  have hnorm : ∀ σ : E →+* ℂ, ‖σ a‖ = (h.gram σ v).det.re := by
    intro σ
    rw [← hdetσ]
    obtain ⟨h1, h2⟩ := Complex.lt_def.1 (gram_posDef h σ hv.2.1).det_pos
    have e : (h.gram σ v).det = ((h.gram σ v).det.re : ℂ) :=
      Complex.ext (by simp) (by simp at h2 ⊢; linarith)
    conv_lhs => rw [e]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hdetpos σ)]
  have hPn : P ≤ (n : ℝ) := by
    have hPa : P = ∏ w : {w : InfinitePlace E // w.IsComplex}, w.1 a := by
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← hnorm, InfinitePlace.norm_embedding_eq]
    have hP2 : P ^ 2 = ((|Algebra.norm ℚ a| : ℚ) : ℝ) := by
      rw [← InfinitePlace.prod_eq_abs_norm, hPa, ← Finset.prod_pow]
      refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun w => IsTotallyComplex.isComplex w))
        _ _ (fun w => ?_)
      show (w.1 a) ^ 2 = w.1 a ^ InfinitePlace.mult w.1
      rw [InfinitePlace.mult_isComplex w]
    nlinarith [hP, hn, hbound', hP2]

  set D := |(discr E : ℝ)| with hDdef
  have hD : 0 < D := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero E))
  have hcardpl : Fintype.card (InfinitePlace E) = f := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero,
      zero_add]
  have hf' : (f : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  have h2v : 2 * Formalism.HermitianLatticesTheory.vInv E = D ^ ((1 : ℝ) / (2 * f)) := by
    unfold Formalism.HermitianLatticesTheory.vInv Formalism.HermitianLatticesTheory.fDeg
    rw [hcardpl]
    ring
  have hvpos : 0 < 2 * Formalism.HermitianLatticesTheory.vInv E := by rw [h2v]; positivity
  set R := Real.sqrt (2 * Formalism.HermitianLatticesTheory.vInv E) with hRdef
  have hR0 : 0 < R := Real.sqrt_pos.2 hvpos
  have hR2 : R ^ 2 = 2 * Formalism.HermitianLatticesTheory.vInv E := Real.sq_sqrt hvpos.le
  have hpow : ((R ^ 2) ^ 2) ^ f = D := by
    rw [hR2, h2v, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hD.le,
      ← Real.rpow_mul hD.le]
    convert Real.rpow_one D using 2
    field_simp
    norm_num
  have : DiscreteTopology (latE hv.2.1 Λ) := discrete_latE hfg hv
  have : IsZLattice ℝ (latE hv.2.1 Λ) := isZLattice_latE hfg hv
  obtain ⟨hconv, hsymm, hbdd, hmeas⟩ := ellS_props h hv.2.1 R
  have hcount := measure_div_le_ncard_inter_lattice volume (latE hv.2.1 Λ) (ellS h v R)
    hconv hsymm hbdd hmeas
  have : IsEmpty {w : InfinitePlace E // w.IsReal} :=
    ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  have hvol : (volume (ellS h v R)).toReal = (Real.pi ^ 2 / 2) ^ f * D / P := by
    rw [volume_ellS h hv.2.1 R, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Finset.prod_congr rfl (fun w _ => volume_ellipsoid (gram_posDef h w.1.embedding hv.2.1) hR0),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      show Fintype.card {w : InfinitePlace E // w.IsComplex} = f from rfl, mul_pow, hpow]
  have hfinrk : Module.finrank ℝ (Fin 2 → mixedEmbedding.mixedSpace E) = 4 * f := by
    rw [Module.finrank_pi_fintype]
    simp only [mixedEmbedding.finrank, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hfin]
    ring
  have hcov : ZLattice.covolume (latE hv.2.1 Λ) volume = ((2 : ℝ)⁻¹ ^ f * Real.sqrt D) ^ 2 / n := by
    rw [covolume_latE hfg hv, covolume_standardLattice, mixedEmbedding.covolume_integerLattice]
  rw [hvol, hfinrk, hcov] at hcount
  have h1 : 1 < (ellS h v R ∩ (latE hv.2.1 Λ : Set _)).ncard := by
    exact_mod_cast (one_lt_ratio hf hD hP hPn).trans_le hcount
  obtain ⟨y, hyS, hy0⟩ := Set.exists_ne_of_one_lt_ncard h1 0
  obtain ⟨x, hxS, rfl⟩ := mem_image_of_mem_ellS h hinv hv hR0.le hyS
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hy0 (map_zero _)
  refine ⟨x, hxS.1, hx0, fun φ => ?_⟩
  have h3 : Real.sqrt (h.form φ x x).re ≤ R := hxS.2 φ
  rw [Real.sqrt_le_left hR0.le, hR2] at h3
  exact h3
end GlobalTheory.ShortVec
