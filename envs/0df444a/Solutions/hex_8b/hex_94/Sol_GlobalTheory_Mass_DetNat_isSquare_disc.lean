-- Prove2me | solution 1 for GlobalTheory.Mass.DetNat.isSquare_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:01:21.131567+00:00
-- url     : https://prove2.me/submissions/e8b712b3-491d-4c17-b351-34fd0f2f5e32

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDiscriminantOrderNeZeroUnimodula
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_ff.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSquareIdxNOfCovBy
import Theorems.hex_b2.hex_78.Thm_GlobalTheory_Mass_DetNat_isSquare_idxN_of_covBy
import Theorems.hex_60.hex_e3.Thm_GlobalTheory_Mass_DetNat_exists_killed
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_47.Thm_Formalism_HermitianLatticesTheory_dualBasic
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_6d.hex_1a.Thm_Formalism_HermitianLatticesTheory_dualLattice
import Theorems.hex_32.hex_89.Thm_Formalism_HermitianLatticesTheory_locDual_alg_mem
import Theorems.hex_b6.hex_f1.Thm_Formalism_HermitianLatticesTheory_locDual_h_smul_left
import Theorems.hex_c2.hex_c8.Thm_Formalism_HermitianLatticesTheory_locDual_h_smul_right
import Theorems.hex_d3.hex_ec.Thm_Formalism_HermitianLatticesTheory_locDual_one_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_45.hex_dd.Thm_GlobalTheory_Mass_DiscOrder_exists_max_of_covBy
import Theorems.hex_75.hex_10.Thm_GlobalTheory_Mass_DiscOrder_idxN_dual
import Theorems.hex_18.hex_95.Thm_GlobalTheory_Mass_DiscOrder_idxN_eq_one
import Theorems.hex_23.hex_e4.Thm_GlobalTheory_Mass_DiscOrder_idxN_mul
import Theorems.hex_c0.hex_01.Thm_GlobalTheory_Mass_DiscOrder_idxN_ne_zero
import Theorems.hex_75.hex_0a.Thm_GlobalTheory_Mass_DiscOrder_lattice_between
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
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
open scoped Classical
namespace GlobalTheory.Mass.DetNat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
private theorem star_algebraMap_mem_range' (r : 𝓞 K) :
    star (algebraMap (𝓞 K) K r) ∈ Set.range (algebraMap (𝓞 K) K) := by
  have hi : IsIntegral ℤ (star (algebraMap (𝓞 K) K r)) := by
    have := (NumberField.RingOfIntegers.isIntegral_coe r).map (starRingEnd K).toIntAlgHom
    simpa [starRingEnd_apply] using this
  exact ⟨⟨_, hi⟩, rfl⟩
end GlobalTheory.Mass.DetNat
end

set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
open scoped Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.DetNat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.Mass.DetNat
theorem _root_.solution (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) (hn : h.Nondegenerate)
    (hP : ∀ P : HeightOneSpectrum (𝓞 K), conjIdeal (K := K) P.asIdeal = P.asIdeal →
      IsSquare (Ideal.absNorm P.asIdeal)) : ∀ (n : ℕ) (M : Submodule (𝓞 K) V), Submodule.IsLattice K M →
      M ≤ dual h M → idxN (dual h M) M = n → IsSquare n := by
  have hstar : ∀ r : 𝓞 K, star (algebraMap (𝓞 K) K r) ∈ Set.range (algebraMap (𝓞 K) K) :=
    star_algebraMap_mem_range'
  obtain ⟨hanti, -, -, hint, -⟩ := Formalism.HermitianLatticesTheory.dualBasic (𝓞 K) K V h hs hstar
  have hstar1 : ∀ k : K, k ∈ (1 : Submodule (𝓞 K) K) → star k ∈ (1 : Submodule (𝓞 K) K) := by
    intro k hk
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hk
    obtain ⟨t, ht⟩ := hstar r
    exact Submodule.mem_one.2 ⟨t, ht⟩
  have hsymm : ∀ x y : V, h y x = star (h x y) := fun x y => by
    rw [← hs.eq x y, starRingEnd_apply]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hM hle hidx
  have hD : Submodule.IsLattice K (dual h M) :=
    (Formalism.HermitianLatticesTheory.dualLattice (𝓞 K) K V h hs hn hstar M hM).1
  by_cases hall : ∀ Z Z' : Submodule (𝓞 K) V, M ≤ Z → Z ⋖ Z' → Z' ≤ dual h M → IsSquare (idxN Z' Z)
  · exact isSquare_idxN_of_covBy hM n (dual h M) hD hle hidx hall
  push_neg at hall
  obtain ⟨Z, Z', hMZ, hcov, hZ'D, hnsq⟩ := hall
  have hZl : Submodule.IsLattice K Z :=
    GlobalTheory.Mass.DiscOrder.lattice_between hM hD hMZ (hcov.le.trans hZ'D)
  have hZ'l : Submodule.IsLattice K Z' :=
    GlobalTheory.Mass.DiscOrder.lattice_between hM hD (hMZ.trans hcov.le) hZ'D
  obtain ⟨P, hPmax, hPiff, hPcard⟩ := GlobalTheory.Mass.DiscOrder.exists_max_of_covBy hcov
  have hcard : idxN Z' Z = Ideal.absNorm P := by
    rw [hPcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hne0 : idxN Z' Z ≠ 0 := GlobalTheory.Mass.DiscOrder.idxN_ne_zero hZl hZ'l.fg
  have hPbot : P ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at hcard
    exact hne0 hcard
  have hconj : conjIdeal (K := K) P ≠ P := by
    intro heq
    apply hnsq
    rw [hcard]
    exact hP ⟨P, hPmax.isPrime, hPbot⟩ heq

  obtain ⟨w, hwZ', hwZ⟩ := SetLike.exists_of_lt hcov.lt
  have hy : ∀ r : 𝓞 K, r • w ∈ M → r ∈ P := by
    intro r hr
    by_contra hrP
    obtain ⟨s, p, hp, hsp⟩ := hPmax.exists_inv hrP
    apply hwZ
    have hw : w = s • (r • w) + p • w := by rw [smul_smul, ← add_smul, hsp, one_smul]
    rw [hw]
    exact Z.add_mem (Z.smul_mem s (hMZ hr)) ((hPiff p).1 hp w hwZ')
  obtain ⟨j, hjM, hjP⟩ := GlobalTheory.Mass.DetNat.exists_killed hM hPmax.ne_top w hy
  have hyD : j • w ∈ dual h M := (dual h M).smul_mem j (hZ'D hwZ')
  have hyM : ∀ m ∈ M, h m (j • w) ∈ (1 : Submodule (𝓞 K) K) :=
    (Formalism.HermitianLatticesTheory.dualBasic_mem_dual h M _).1 hyD

  have hyy : h (j • w) (j • w) ∈ (1 : Submodule (𝓞 K) K) := by
    obtain ⟨T, hT⟩ : ∃ T : Ideal (𝓞 K), ∀ r, r ∈ T ↔
        algebraMap (𝓞 K) K r * h (j • w) (j • w) ∈ (1 : Submodule (𝓞 K) K) :=
      ⟨(1 : Submodule (𝓞 K) K).comap (LinearMap.toSpanSingleton (𝓞 K) K (h (j • w) (j • w))),
        fun r => by simp [Algebra.smul_def]⟩
    have hPT : P ≤ T := by
      intro r hr
      rw [hT]
      have h1 : h (j • w) (r • j • w) ∈ (1 : Submodule (𝓞 K) K) := by
        rw [hsymm]
        exact hstar1 _ (hyM _ (hjP r hr))
      rwa [Formalism.HermitianLatticesTheory.locDual_h_smul_right] at h1
    have hcT : conjIdeal (K := K) P ≤ T := by
      unfold Formalism.HermitianLatticesTheory.conjIdeal
      rw [Ideal.span_le]
      rintro r ⟨s, hsP, hrs⟩
      rw [SetLike.mem_coe, hT, hrs, ← Formalism.HermitianLatticesTheory.locDual_h_smul_left]
      exact hyM _ (hjP s hsP)
    have hsupT : P ⊔ conjIdeal (K := K) P = ⊤ := by
      by_contra hne
      have h1 : P = P ⊔ conjIdeal (K := K) P := hPmax.eq_of_le hne le_sup_left
      have h2 : conjIdeal (K := K) P ≤ P := le_sup_right.trans h1.symm.le
      apply hconj
      refine le_antisymm h2 ?_
      intro s hs'
      obtain ⟨t, ht⟩ := hstar s
      have htc : t ∈ conjIdeal (K := K) P := Ideal.subset_span ⟨s, hs', ht⟩
      exact Ideal.subset_span ⟨t, h2 htc, by rw [ht, star_star]⟩
    have h1T : (1 : 𝓞 K) ∈ T := by
      have hT' : (⊤ : Ideal (𝓞 K)) ≤ T := by
        rw [← hsupT]
        exact sup_le hPT hcT
      exact hT' Submodule.mem_top
    have h1 := (hT 1).1 h1T
    rwa [map_one, one_mul] at h1

  set M' : Submodule (𝓞 K) V := M ⊔ Submodule.span (𝓞 K) {j • w} with hM'
  have hMM' : M ≤ M' := le_sup_left
  have hyM' : j • w ∈ M' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hM'D : M' ≤ dual h M := sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).2 hyD)
  have hM'l : Submodule.IsLattice K M' := GlobalTheory.Mass.DiscOrder.lattice_between hM hD hMM' hM'D
  have hM'int : M' ≤ dual h M' := by
    refine (hint M').1 ?_
    intro x hx z hz
    obtain ⟨m1, hm1, v1, hv1, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨m2, hm2, v2, hv2, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv1
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hv2
    have e1 : h m1 m2 ∈ (1 : Submodule (𝓞 K) K) :=
      (Formalism.HermitianLatticesTheory.dualBasic_mem_dual h M m2).1 (hle hm2) m1 hm1
    have e2 : h m1 (b • j • w) ∈ (1 : Submodule (𝓞 K) K) := by
      rw [Formalism.HermitianLatticesTheory.locDual_h_smul_right]
      exact Formalism.HermitianLatticesTheory.locDual_one_mul (Formalism.HermitianLatticesTheory.locDual_alg_mem b) (hyM m1 hm1)
    have e3 : h (a • j • w) m2 ∈ (1 : Submodule (𝓞 K) K) := by
      rw [Formalism.HermitianLatticesTheory.locDual_h_smul_left]
      refine Formalism.HermitianLatticesTheory.locDual_one_mul (hstar1 _ (Formalism.HermitianLatticesTheory.locDual_alg_mem a)) ?_
      rw [hsymm]
      exact hstar1 _ (hyM m2 hm2)
    have e4 : h (a • j • w) (b • j • w) ∈ (1 : Submodule (𝓞 K) K) := by
      rw [Formalism.HermitianLatticesTheory.locDual_h_smul_left, Formalism.HermitianLatticesTheory.locDual_h_smul_right]
      exact Formalism.HermitianLatticesTheory.locDual_one_mul (hstar1 _ (Formalism.HermitianLatticesTheory.locDual_alg_mem a))
        (Formalism.HermitianLatticesTheory.locDual_one_mul (Formalism.HermitianLatticesTheory.locDual_alg_mem b) hyy)
    simp only [map_add, LinearMap.add_apply]
    exact add_mem (add_mem e1 e3) (add_mem e2 e4)

  have hDM'le : dual h M' ≤ dual h M := hanti M M' hMM'
  have hM'DM : M ≤ dual h M' := hMM'.trans hM'int
  have hk := GlobalTheory.Mass.DiscOrder.idxN_dual h hs hn hM (idxN M' M) M' hM'l hMM' rfl
  have hm1 := GlobalTheory.Mass.DiscOrder.idxN_mul hMM' hM'int
  have hm2 := GlobalTheory.Mass.DiscOrder.idxN_mul hM'DM hDM'le
  have hn0 : n ≠ 0 := hidx ▸ GlobalTheory.Mass.DiscOrder.idxN_ne_zero hM hD.fg
  have hk0 : idxN M' M ≠ 0 := GlobalTheory.Mass.DiscOrder.idxN_ne_zero hM hM'l.fg
  have hk1 : idxN M' M ≠ 1 := fun h1 => hjM (GlobalTheory.Mass.DiscOrder.idxN_eq_one.1 h1 hyM')
  have hnn : n = idxN M' M * idxN (dual h M') M' * idxN M' M := by
    rw [← hidx, ← hm2, ← hm1, hk]
  have hd0 : idxN (dual h M') M' ≠ 0 := by
    intro h0
    apply hn0
    rw [hnn, h0, mul_zero, zero_mul]
  have hd : idxN (dual h M') M' < n := by
    have hk2 : 2 ≤ idxN M' M := by omega
    have hkk : 4 ≤ idxN M' M * idxN M' M := by nlinarith
    have hd1 : 1 ≤ idxN (dual h M') M' := Nat.one_le_iff_ne_zero.2 hd0
    calc idxN (dual h M') M' < 4 * idxN (dual h M') M' := by omega
      _ ≤ (idxN M' M * idxN M' M) * idxN (dual h M') M' := Nat.mul_le_mul_right _ hkk
      _ = n := by rw [hnn]; ring
  obtain ⟨r, hr⟩ := ih _ hd M' hM'l hM'int rfl
  exact ⟨r * idxN M' M, by rw [hnn, hr]; ring⟩
end GlobalTheory.Mass.DetNat
