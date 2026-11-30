-- Prove2me | solution 1 for UpperTheory.Prune.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:38:28.905962+00:00
-- url     : https://prove2.me/submissions/7d610270-0152-4265-91e9-5118bf039814

import Mathlib
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_87.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SimpLemmas
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_29.hex_38.Thm_UpperTheory_Reformulated_B_ApproximationIntegralOutsideFinset_approxF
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


section
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S.Loc
namespace UpperTheory.Prune
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)}
private theorem val_int_le (A : LocAt F E sig p) (c : 𝓞 F) : valuation A.Fp (A.ιF (algebraMap (𝓞 F) F c)) ≤ 1 := by
  have h := (A.val (algebraMap (𝓞 F) F c) 1).2 (by rw [map_one]; exact p.valuation_le_one c)
  rw [map_one] at h
  simpa using (Valuation.vle_iff_le (valuation A.Fp)).1 h
private theorem exists_small (A : LocAt F E sig p) {W : Set A.Fp} (hW : W ∈ nhds (0 : A.Fp)) :
    ∃ c : 𝓞 F, c ≠ 0 ∧ ∀ y, valuation A.Fp y ≤ valuation A.Fp (A.ιF (algebraMap (𝓞 F) F c)) → y ∈ W := by
  haveI := A.lf
  obtain ⟨γ, hγ⟩ := (IsValuativeTopology.mem_nhds_zero_iff W).1 hW
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.ne_bot
  have hlt : valuation A.Fp (A.ιF (algebraMap (𝓞 F) F π)) < 1 := by
    refine lt_of_not_ge fun h => ?_
    have h1 : A.ιF 1 ≤ᵥ A.ιF (algebraMap (𝓞 F) F π) := (Valuation.vle_iff_le (valuation A.Fp)).2 (by simpa using h)
    have h2 := (A.val _ _).1 h1
    rw [map_one] at h2
    exact absurd ((p.valuation_lt_one_iff_mem (K := F) π).2 hπ) (not_lt.2 h2)
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hlt γ
  refine ⟨π ^ n, pow_ne_zero n hπ0, fun y hy => hγ ?_⟩
  rw [map_pow, map_pow, map_pow] at hy
  exact lt_of_le_of_lt hy hn
private theorem mem_O (A : LocAt F E sig p) {β : E} (hβ : IsIntegral (𝓞 F) β) : A.ιE β ∈ A.O := by
  let φ : 𝓞 F →+* 𝒪[A.Fp] := (A.ιF.comp (algebraMap (𝓞 F) F)).codRestrict _ fun c => val_int_le A c
  refine (A.O_def _).2 (hβ.map_of_comp_eq φ A.ιE (RingHom.ext fun c => ?_))
  show algebraMap A.Fp A.Ep (A.ιF (algebraMap (𝓞 F) F c)) = A.ιE (algebraMap (𝓞 F) E c)
  rw [← A.compat, ← IsScalarTower.algebraMap_apply]
private theorem smul_mem_O (A : LocAt F E sig p) {y : A.Fp} (hy : y ∈ (valuation A.Fp).integer) {z : A.Ep} (hz : z ∈ A.O) :
    y • z ∈ A.O := (A.O_def _).2 (((A.O_def _).1 hz).smul (⟨y, hy⟩ : 𝒪[A.Fp]))
end UpperTheory.Prune
end

set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S.Loc
open UpperTheory UpperTheory.Prune
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)}
namespace UpperTheory.Prune
theorem _root_.solution (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (U : ∀ p, AddSubgroup (A p).Ep)
    (hU : ∀ p, IsOpen (U p : Set (A p).Ep)) (hf : {p | (U p : Set (A p).Ep) ≠ ((A p).O : Set (A p).Ep)}.Finite)
    (x : ∀ p, (A p).Ep) (hx : {p | x p ∉ (A p).O}.Finite) : ∃ t : E, ∀ p, (A p).ιE t - x p ∈ U p := by
  classical
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  obtain ⟨s, β, hβ⟩ := FiniteDimensional.exists_is_basis_integral (𝓞 F) F E
  have hsum : ∀ p (f : s → F), (A p).ιE (∑ i, f i • β i) = ∑ i, (A p).ιF (f i) • (A p).ιE (β i) := fun p f => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, (A p).compat, Algebra.smul_def]
  have hb : ∀ p, ∃ b : s → (A p).Fp, ∑ i, b i • (A p).ιE (β i) = x p := fun p => by
    refine (Submodule.mem_span_range_iff_exists_fun _).1 (?_ : x p ∈ _)
    have : (⊤ : Submodule (A p).Fp (A p).Ep) ≤ Submodule.span (A p).Fp (Set.range fun i => (A p).ιE (β i)) := by
      rw [← (A p).span, Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      rw [← β.sum_repr t, hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact this trivial
  choose b hb using hb
  have hc : ∀ p i, ∃ c : 𝓞 F, c ≠ 0 ∧ ∀ y, valuation (A p).Fp y ≤ valuation (A p).Fp ((A p).ιF (algebraMap (𝓞 F) F c)) →
      y • (A p).ιE (β i) ∈ U p := fun p i => by
    haveI := (A p).lf
    haveI := (A p).top
    haveI : ContinuousSMul (A p).Fp (A p).Ep := IsModuleTopology.toContinuousSMul _ _
    have hcont : Continuous fun y : (A p).Fp => y • (A p).ιE (β i) := continuous_id.smul continuous_const
    exact exists_small (A p) (W := (fun y : (A p).Fp => y • (A p).ιE (β i)) ⁻¹' (U p))
      (((hU p).preimage hcont).mem_nhds (by simp))
  choose c hc0 hc using hc
  let S := (hf.union hx).toFinset
  have hf' := fun i => UpperTheory.Reformulated.B.ApproximationIntegralOutsideFinset.approxF A S (∏ q ∈ S, c q i) (Finset.prod_ne_zero_iff.2 fun q _ => hc0 q i) fun p => b p i
  choose f hf1 hf2 using hf'
  refine ⟨∑ i, f i • β i, fun p => ?_⟩
  rw [hsum]
  by_cases hp : p ∈ S
  · rw [← hb p, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← sub_smul]
    refine hc p i _ ((hf1 i p hp).trans ?_)
    rw [← Finset.mul_prod_erase S _ hp, map_mul, map_mul, map_mul]
    exact mul_le_of_le_one_right' (val_int_le _ _)
  · have hp' : ¬ ((U p : Set (A p).Ep) ≠ ((A p).O : Set (A p).Ep) ∨ x p ∉ (A p).O) := fun h => hp (by simpa [S] using h)
    push Not at hp'
    have : ∑ i, (A p).ιF (f i) • (A p).ιE (β i) - x p ∈ (A p).O :=
      sub_mem (sum_mem fun i _ => smul_mem_O _ (hf2 i p hp) (mem_O _ (hβ i))) hp'.2
    rw [← SetLike.mem_coe, hp'.1]
    exact this
end UpperTheory.Prune
