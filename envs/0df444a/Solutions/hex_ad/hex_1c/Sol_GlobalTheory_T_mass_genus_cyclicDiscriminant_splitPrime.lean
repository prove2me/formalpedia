-- Prove2me | solution 1 for GlobalTheory.T.mass_genus_cyclicDiscriminant_splitPrime
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:52:00.558652+00:00
-- url     : https://prove2.me/submissions/f615a283-8bc9-46da-bb35-373a03c45f9f

import Mathlib
import Definitions.hex_31.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassGenusCyclicDiscriminantSplitPrime
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_ff.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassGenusCyclicDiscriminantSplitPrimeStatement
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_83.hex_16.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovol
import Theorems.hex_d9.hex_9d.Thm_Formalism_HermitianLatticesTheory_final_genusBasic
import Theorems.hex_cf.hex_9e.Thm_Formalism_HermitianLatticesTheory_genusBasic_gmap_mul
import Theorems.hex_2f.hex_c7.Thm_Formalism_HermitianLatticesTheory_genusBasic_hS
import Theorems.hex_b1.hex_c2.Thm_Formalism_HermitianLatticesTheory_genusBasic_lg
import Theorems.hex_4c.hex_9d.Thm_Formalism_HermitianLatticesTheory_isomAct
import Theorems.hex_4d.hex_6e.Thm_Formalism_HermitianLatticesTheory_isomAct_mem_gmap
import Theorems.hex_41.hex_8e.Thm_Formalism_HermitianLatticesTheory_locBasic_conj_eq
import Theorems.hex_f9.hex_55.Thm_Formalism_HermitianLatticesTheory_locBasic_le_locS
import Theorems.hex_17.hex_2b.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_idem
import Theorems.hex_42.hex_91.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_inf
import Theorems.hex_e3.hex_cd.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_mono
import Theorems.hex_7d.hex_06.Thm_Formalism_HermitianLatticesTheory_locBasic_mem_hcompl
import Theorems.hex_ea.hex_a3.Thm_Formalism_HermitianLatticesTheory_locBasic_mem_locS
import Theorems.hex_f6.hex_e5.Thm_Formalism_HermitianLatticesTheory_locBasic_sigma_spec
import Theorems.hex_19.hex_f1.Thm_Formalism_HermitianLatticesTheory_locDual
import Theorems.hex_d9.hex_de.Thm_Formalism_HermitianLatticesTheory_locDual_mem_dualAt
import Theorems.hex_ca.hex_99.Thm_Formalism_L2_Pj_unramBridge_holds
import Theorems.hex_c9.hex_1f.Thm_GlobalTheory_GenusSelfDual_exists_inv_one_add
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_GenusSelfDual_exists_sub_mem_locOrder
import Theorems.hex_48.hex_c8.Thm_GlobalTheory_GenusSelfDual_finite_not_isUnit_one_add_smul
import Theorems.hex_0d.hex_90.Thm_GlobalTheory_LeastExponentCompare_conj_iff
import Theorems.hex_31.hex_05.Thm_GlobalTheory_LocalIsomAt_exists_unitary_congr_pi
import Theorems.hex_ec.hex_b0.Thm_GlobalTheory_LocalIsomAt_infinite_norm_one
import Theorems.hex_49.hex_e0.Thm_GlobalTheory_Mass_CyclicDisc_over_smul
import Theorems.hex_f0.hex_7b.Thm_GlobalTheory_Mass_CyclicGenus_Cyc_localise
import Theorems.hex_a6.hex_76.Thm_GlobalTheory_Mass_CyclicGenus_Cyc_smul_mem
import Theorems.hex_62.hex_75.Thm_GlobalTheory_Mass_CyclicGenus_conj_conj
import Theorems.hex_67.hex_a1.Thm_GlobalTheory_Mass_CyclicGenus_conj_isMaximal
import Theorems.hex_7e.hex_46.Thm_GlobalTheory_Mass_CyclicGenus_conj_mono
import Theorems.hex_c5.hex_0e.Thm_GlobalTheory_Mass_CyclicGenus_conj_ne
import Theorems.hex_df.hex_3a.Thm_GlobalTheory_Mass_CyclicGenus_conj_prod
import Theorems.hex_db.hex_20.Thm_GlobalTheory_Mass_CyclicGenus_cyc_of_equiv
import Theorems.hex_e2.hex_6e.Thm_GlobalTheory_Mass_CyclicGenus_equiv_of_cyc
import Theorems.hex_06.hex_f1.Thm_GlobalTheory_Mass_CyclicGenus_exists_ann
import Theorems.hex_9d.hex_35.Thm_GlobalTheory_Mass_CyclicGenus_exists_inj
import Theorems.hex_3e.hex_7c.Thm_GlobalTheory_Mass_CyclicGenus_exists_primes
import Theorems.hex_fc.hex_e6.Thm_GlobalTheory_Mass_CyclicGenus_hcompl_conj
import Theorems.hex_49.hex_a4.Thm_GlobalTheory_Mass_CyclicGenus_mem_conj
import Theorems.hex_34.hex_9b.Thm_GlobalTheory_Mass_CyclicGenus_smul_loc
import Theorems.hex_01.hex_ea.Thm_GlobalTheory_Mass_CyclicGenus_transfer
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_Mass_Hyperplane_main
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_Mass_LocWitt_main
import Theorems.hex_ad.hex_6c.Thm_GlobalTheory_Mass_MaxGenus_abs_unimod
import Theorems.hex_fb.hex_ea.Thm_GlobalTheory_Mass_MaxGenus_extForm_apply
import Theorems.hex_e4.hex_ca.Thm_GlobalTheory_Mass_MaxGenus_extForm_nondeg
import Theorems.hex_26.hex_6c.Thm_GlobalTheory_Mass_MaxGenus_extForm_symm
import Theorems.hex_ba.hex_55.Thm_GlobalTheory_Mass_MaxGenus_hstar
import Theorems.hex_5a.hex_6e.Thm_GlobalTheory_Mass_MaxGenus_le_of_lt_one
import Theorems.hex_8a.hex_0d.Thm_GlobalTheory_Mass_MaxGenus_loc_int
import Theorems.hex_3d.hex_82.Thm_GlobalTheory_Mass_MaxGenus_mem_iff_of_gmap
import Theorems.hex_d7.hex_5d.Thm_GlobalTheory_Mass_MaxGenus_mem_loc
import Theorems.hex_30.hex_81.Thm_GlobalTheory_Mass_MaxGenus_mem_locR
import Theorems.hex_34.hex_6a.Thm_GlobalTheory_Mass_MaxGenus_norm_onto
import Theorems.hex_9c.hex_9d.Thm_GlobalTheory_Mass_MaxGenus_restrict
import Theorems.hex_89.hex_bd.Thm_GlobalTheory_Mass_MaxGenus_smul_mem_loc
import Theorems.hex_4c.hex_4c.Thm_GlobalTheory_Mass_MaxGenus_star_le
import Theorems.hex_66.hex_de.Thm_GlobalTheory_Mass_MaxGenus_star_notMem
import Theorems.hex_d9.hex_3f.Thm_GlobalTheory_Mass_MaxGenus_val_one
import Theorems.hex_0a.hex_9e.Thm_GlobalTheory_Mass_MaxGenus_val_unif
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_Mass_UnimodLoc_exists_basis
import Theorems.hex_13.hex_d8.Thm_GlobalTheory_Mass_UnimodLoc_exists_factor
import Theorems.hex_8c.hex_43.Thm_GlobalTheory_Mass_UnimodLoc_form_eq
import Theorems.hex_52.hex_41.Thm_GlobalTheory_Mass_UnimodLoc_mem_dualAt
import Theorems.hex_21.hex_5d.Thm_GlobalTheory_Mass_UnimodLoc_mem_locR_iff
import Theorems.hex_32.hex_82.Thm_GlobalTheory_Published_herm_col
import Theorems.hex_99.hex_a1.Thm_GlobalTheory_SelfDualGenus_cc_mem_semiLoc
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_SelfDualGenus_herm_eq_dotProduct
import Theorems.hex_25.hex_7b.Thm_GlobalTheory_SelfDualGenus_herm_mulVec
import Theorems.hex_8a.hex_28.Thm_GlobalTheory_SelfDualGenus_locConj_locConj
import Theorems.hex_c1.hex_23.Thm_GlobalTheory_SelfDualGenus_locConj_locEmb
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_SelfDualGenus_locEmb_mem_locOrder_iff
import Theorems.hex_e9.hex_dc.Thm_GlobalTheory_T_exists_maximal_integralHermitianLattice_orthonormal_maximal
import Theorems.hex_20.hex_c7.Thm_GlobalTheory_T_hermitianGenusMass_eq_orbitStabilizerMass
import Theorems.hex_0f.hex_02.Thm_GlobalTheory_T_hermitianLatticeDiscriminantOrder_ne_zero_unimodular
import Theorems.hex_d7.hex_2e.Thm_GlobalTheory_T_maximalHermitianLattice_badPrimes_iff_gramDet
import Theorems.hex_af.hex_e5.Thm_GlobalTheory_T_maximalHermitianLattice_local_structure_discriminant
import Theorems.hex_9e.hex_f8.Thm_GlobalTheory_T_orbitStabilizerMass_eq_weightedSum_fibres
import Theorems.hex_e7.hex_55.Thm_GlobalTheory_T_orbitWeightedStabilizerSum_mono_subadditive
import Theorems.hex_5f.hex_cb.Thm_P2M_GlobalTheory_Mass_LocWitt_symm__0e7d45bf81cc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicDisc
section
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem nondeg_of_pd (h : V →ₗ⋆[K] V →ₗ[K] K) (hp : PD h) : h.Nondegenerate := by
  obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_contra hne
    have := hp τ x hne
    rw [hx x] at this
    simp at this
  · by_contra hne
    have := hp τ x hne
    rw [hx x] at this
    simp at this
end
end GlobalTheory.Mass.CyclicDisc
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicDisc
section
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [IsScalarTower (𝓞 K) K V]
theorem pd_of_ortho (hK : IsCMUnram K) (h : V →ₗ⋆[K] V →ₗ[K] K) (I : Submodule (𝓞 K) V) (n : ℕ)
    (hI : IsOrthoLattice h I n) : PD h := by
  obtain ⟨e, -, hsp, -, he⟩ := hI
  intro τ x hx
  have hx' : x ∈ Submodule.span K (Set.range e) := by rw [hsp]; trivial
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx'
  have hc : ∃ i, c i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hx (by simp [hn])
  have e1 : h (∑ i, c i • e i) (∑ i, c i • e i) = ∑ i, star (c i) * c i := by
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, he,
      smul_eq_mul, RingHom.id_apply, starRingEnd_apply]
    simp [mul_comm]
  rw [e1, map_sum, Complex.re_sum]
  have e2 : ∀ i, (τ (star (c i) * c i)).re = Complex.normSq (τ (c i)) := fun i => by
    rw [map_mul, hK.2.1, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  simp only [e2]
  obtain ⟨i, hi⟩ := hc
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 ((map_ne_zero τ).2 hi)⟩
end
end GlobalTheory.Mass.CyclicDisc
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicDisc
section
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [NumberField K]
theorem star_mem_range (r : 𝓞 K) : star (algebraMap (𝓞 K) K r) ∈ Set.range (algebraMap (𝓞 K) K) := by
  have : IsIntegral ℤ (starRingEnd K (algebraMap (𝓞 K) K r)) :=
    map_isIntegral_int _ (RingOfIntegers.isIntegral_coe r)
  exact ⟨⟨_, this⟩, rfl⟩
end
end GlobalTheory.Mass.CyclicDisc
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicDisc
section
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [NumberField K]
theorem up_eq (h : V →ₗ⋆[K] V →ₗ[K] K) (𝔓 : Ideal (𝓞 K)) (L M : Submodule (𝓞 K) V)
    (hu : ∃! M, Over h 𝔓 L M) (hM : Over h 𝔓 L M) : up h 𝔓 L = M := by
  have : {M | Over h 𝔓 L M} = {M} := by
    ext N
    exact ⟨fun hN => hu.unique hN hM, fun hN => by rw [Set.mem_singleton_iff.1 hN]; exact hM⟩
  rw [up, this, sSup_singleton]
end
end GlobalTheory.Mass.CyclicDisc
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicDisc
section
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [NumberField K]
theorem up_smul (h : V →ₗ⋆[K] V →ₗ[K] K) (𝔓 : Ideal (𝓞 K)) (g : isom h) (L : Submodule (𝓞 K) V) :
    up h 𝔓 (g • L) = g • up h 𝔓 L := by
  have key : ∀ (g : isom h) (L : Submodule (𝓞 K) V), g • up h 𝔓 L ≤ up h 𝔓 (g • L) := by
    intro g L
    change Submodule.map _ _ ≤ _
    rw [Submodule.map_le_iff_le_comap]
    refine sSup_le fun M hM => ?_
    rw [← Submodule.map_le_iff_le_comap]
    exact le_sSup (over_smul h 𝔓 g L M hM)
  refine le_antisymm ?_ (key g L)
  have h1 := key g⁻¹ (g • L)
  rw [inv_smul_smul] at h1
  have h2 : g • g⁻¹ • up h 𝔓 (g • L) ≤ g • up h 𝔓 L := Submodule.map_mono h1
  rwa [smul_inv_smul] at h2
end
end GlobalTheory.Mass.CyclicDisc
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.SublatCount
section Abstract
variable {O N : Type} [CommRing O] [AddCommGroup N] [Module O N]
theorem encard_eq_of_bijOn {α β : Type} {s : Set α} {t : Set β} {f : α → β} (h : Set.BijOn f s t) :
    s.encard = t.encard := by
  rw [← h.image_eq, h.injOn.encard_image]
end Abstract
end GlobalTheory.SublatCount
end
section
open scoped TensorProduct LinearAlgebra.Projectivization
namespace GlobalTheory.SW.Hyper
variable {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
theorem finrank_fibre (O M k : Type) [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
    [Module.Finite O M] [Module.Projective O M] [Field k] [Algebra O k] :
    Module.finrank k (k ⊗[O] M) = Module.finrank O M := by
  have : Module.FinitePresentation O M := Module.finitePresentation_of_projective O M
  have hlc := Module.isLocallyConstant_rankAtStalk (R := O) (M := M)
  let q0 : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
  let p0 : PrimeSpectrum O := ⟨⊥, Ideal.isPrime_bot⟩
  have h1 : Module.finrank k (k ⊗[O] M) = Module.rankAtStalk (R := k) (k ⊗[O] M) q0 := by
    rw [Module.rankAtStalk_eq_finrank_of_free]; rfl
  have hp : p0.asIdeal.primeCompl ≤ nonZeroDivisors O := by
    intro x hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ Ideal.zero_mem _)
    exact mem_nonZeroDivisors_of_ne_zero hx0
  have h2 : Module.rankAtStalk (R := O) M p0 = Module.finrank O M := by
    rw [Module.rankAtStalk,
      IsLocalization.finrank_eq (Localization.AtPrime p0.asIdeal) p0.asIdeal.primeCompl hp,
      IsLocalizedModule.finrank_eq p0.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap p0.asIdeal.primeCompl M) hp]
  rw [h1, Module.rankAtStalk_baseChange, hlc.apply_eq_of_preconnectedSpace _ p0, h2]
end GlobalTheory.SW.Hyper
end
section
open scoped TensorProduct LinearAlgebra.Projectivization
namespace GlobalTheory.SW.Hyper
variable {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
theorem surj_of_ne (P : Ideal O) [hP : P.IsMaximal] (f : M →ₗ[O] O ⧸ P) (hf : f ≠ 0) :
    ∃ v, f v = 1 := by
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext fun x => by simpa using h x)
  obtain ⟨b, hb⟩ := Ideal.Quotient.exists_inv hw
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨c • w, ?_⟩
  rw [map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_comm, hb]
end GlobalTheory.SW.Hyper
end
section
open scoped TensorProduct LinearAlgebra.Projectivization
namespace GlobalTheory.SW.Hyper
variable {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
attribute [local instance] Ideal.Quotient.field
theorem count [IsDomain O] [Module.Finite O M] [Module.Projective O M] (P : Ideal O)
    [hP : P.IsMaximal] [Finite (O ⧸ P)] :
    {N : Submodule O M | ∃ f : M →ₗ[O] O ⧸ P, f ≠ 0 ∧ LinearMap.ker f = N}.Finite ∧
    {N : Submodule O M | ∃ f : M →ₗ[O] O ⧸ P, f ≠ 0 ∧ LinearMap.ker f = N}.ncard *
      (Nat.card (O ⧸ P) - 1) = Nat.card (O ⧸ P) ^ Module.finrank O M - 1 := by
  classical
  have hcard : Nat.card (M →ₗ[O] O ⧸ P) = Nat.card (O ⧸ P) ^ Module.finrank O M := by
    rw [Nat.card_congr (LinearMap.liftBaseChangeEquiv (M := M) (N := O ⧸ P) (O ⧸ P)).toEquiv,
      Module.natCard_eq_pow_finrank (K := O ⧸ P)]
    congr 1
    rw [← finrank_fibre O M (O ⧸ P)]
    exact Subspace.dual_finrank_eq
  have : Finite (M →ₗ[O] O ⧸ P) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ Nat.card_pos.ne')
  let φ : ℙ (O ⧸ P) (M →ₗ[O] O ⧸ P) → Submodule O M :=
    Projectivization.lift (fun f => LinearMap.ker f.1) (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ t (hab : a = t • b)
      have ht : t ≠ 0 := by
        rintro rfl
        apply ha
        rw [hab, zero_smul]
      ext x
      simp only [LinearMap.mem_ker, hab, LinearMap.smul_apply, smul_eq_zero, ht, false_or])
  have key : ∀ (f g : M →ₗ[O] O ⧸ P) (hf : f ≠ 0) (hg : g ≠ 0),
      LinearMap.ker f = LinearMap.ker g →
      Projectivization.mk (O ⧸ P) g hg = Projectivization.mk (O ⧸ P) f hf := by
    intro f g hf hg hfg
    obtain ⟨w, hw⟩ := surj_of_ne P f hf
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨g w, ?_⟩
    ext x
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f x)
    have hmem : x - r • w ∈ LinearMap.ker g := by
      rw [← hfg, LinearMap.mem_ker, map_sub, map_smul, hw, ← hr, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, mul_one, sub_self]
    rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at hmem
    rw [LinearMap.smul_apply, hmem, smul_eq_mul, ← hr, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, mul_comm]
  have hφ : Function.Injective φ := by
    intro x y hxy
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep y] at hxy ⊢
    exact (key _ _ _ _ hxy).symm
  have hS : {N : Submodule O M | ∃ f : M →ₗ[O] O ⧸ P, f ≠ 0 ∧ LinearMap.ker f = N}
      = Set.range φ := by
    ext N
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨Projectivization.mk _ f hf, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨x.rep, x.rep_nonzero, ?_⟩
      have h1 : φ (Projectivization.mk _ x.rep x.rep_nonzero) = LinearMap.ker x.rep := rfl
      rw [Projectivization.mk_rep] at h1
      exact h1.symm
  rw [hS]
  refine ⟨Set.finite_range φ, ?_⟩
  rw [Set.ncard_range_of_injective hφ]
  have h' := Projectivization.card' (O ⧸ P) (M →ₗ[O] O ⧸ P)
  rw [hcard] at h'
  rw [h', Nat.add_sub_cancel]
end GlobalTheory.SW.Hyper
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.SublatCount
section Abstract
variable {O N : Type} [CommRing O] [AddCommGroup N] [Module O N]
theorem encard_max [IsDomain O] [Module.Finite O N] [Module.Projective O N] (P : Ideal O)
    [hP : P.IsMaximal] [Finite (O ⧸ P)] :
    (Ker P N).encard =
      ((∑ i ∈ Finset.range (Module.finrank O N), Nat.card (O ⧸ P) ^ i : ℕ) : ℕ∞) := by
  have : Nontrivial (O ⧸ P) := Ideal.Quotient.nontrivial_iff.2 hP.ne_top
  have he : Ker P N = {L : Submodule O N | ∃ f : N →ₗ[O] O ⧸ P, f ≠ 0 ∧ LinearMap.ker f = L} := by
    ext L
    refine exists_congr fun f => and_congr_left fun _ => ⟨fun hf h0 => ?_, fun hf y => ?_⟩
    · obtain ⟨v, hv⟩ := hf 1
      rw [h0] at hv
      exact zero_ne_one hv
    · obtain ⟨v, hv⟩ := GlobalTheory.SW.Hyper.surj_of_ne P f hf
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨c • v, by rw [map_smul, hv, Algebra.smul_def, mul_one]; rfl⟩
  obtain ⟨hf, hc⟩ := GlobalTheory.SW.Hyper.count (M := N) P
  rw [he, ← hf.cast_ncard_eq]
  congr 1
  have h1 : 1 < Nat.card (O ⧸ P) := Finite.one_lt_card
  refine Nat.eq_of_mul_eq_mul_right (m := Nat.card (O ⧸ P) - 1) (by omega) ?_
  rw [hc, geom_sum_mul_of_one_le h1.le]
end Abstract
end GlobalTheory.SublatCount
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.SublatCount
section Abstract
variable {O N : Type} [CommRing O] [AddCommGroup N] [Module O N]
theorem smul_quot {I : Ideal O} {c : O} (hc : c ∈ I) (y : O ⧸ I) : c • y = 0 := by
  have : algebraMap O (O ⧸ I) c = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hc
  rw [Algebra.smul_def, this, zero_mul]
end Abstract
end GlobalTheory.SublatCount
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.SublatCount
section Abstract
variable {O N : Type} [CommRing O] [AddCommGroup N] [Module O N]
theorem smul_mem {I : Ideal O} {L : Submodule O N} (h : L ∈ Ker I N) {c : O} (hc : c ∈ I)
    (x : N) : c • x ∈ L := by
  obtain ⟨f, -, rfl⟩ := h
  rw [LinearMap.mem_ker, map_smul, smul_quot hc]
end Abstract
end GlobalTheory.SublatCount
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.SublatCount
section Abstract
variable {O N : Type} [CommRing O] [AddCommGroup N] [Module O N]
theorem encard_mul (I J : Ideal O) (h : IsCoprime I J) :
    (Ker (I * J) N).encard = (Ker I N).encard * (Ker J N).encard := by
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.1 h
  have key : ∀ {I J : Ideal O} {a b : O}, a ∈ I → b ∈ J → a + b = 1 →
      ∀ {L₁ L₂ L₁' L₂' : Submodule O N}, L₂ ∈ Ker J N → L₁' ∈ Ker I N →
      L₁ ⊓ L₂ = L₁' ⊓ L₂' → L₁ ≤ L₁' := by
    intro I J a b ha hb hab L₁ L₂ L₁' L₂' h2 h1' he x hx
    have h3 : b • x ∈ L₁ ⊓ L₂ := ⟨L₁.smul_mem b hx, smul_mem h2 hb x⟩
    rw [he] at h3
    have := L₁'.add_mem (smul_mem h1' ha x) h3.1
    rwa [← add_smul, hab, one_smul] at this
  rw [← Set.encard_prod]
  symm
  refine encard_eq_of_bijOn (f := fun p => p.1 ⊓ p.2) ⟨?_, ?_, ?_⟩
  · rintro ⟨_, _⟩ ⟨⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩⟩
    refine ⟨(crt I J h).symm.toLinearMap ∘ₗ f.prod g, (crt I J h).symm.surjective.comp ?_, ?_⟩
    · rintro ⟨x, y⟩
      obtain ⟨u, rfl⟩ := hf x
      obtain ⟨v, rfl⟩ := hg y
      refine ⟨b • u + a • v, Prod.ext ?_ ?_⟩
      · change f (b • u + a • v) = f u
        rw [map_add, map_smul, map_smul, smul_quot ha, ← smul_quot ha (f u), ← add_smul,
          add_comm, hab, one_smul]
      · change g (b • u + a • v) = g v
        rw [map_add, map_smul, map_smul, smul_quot hb, ← smul_quot hb (g v), ← add_smul,
          add_comm, hab, one_smul]
    · rw [LinearEquiv.ker_comp, LinearMap.ker_prod]
  · rintro ⟨L₁, L₂⟩ ⟨h1, h2⟩ ⟨L₁', L₂'⟩ ⟨h1', h2'⟩ he
    have he : L₁ ⊓ L₂ = L₁' ⊓ L₂' := he
    have he' : L₂ ⊓ L₁ = L₂' ⊓ L₁' := by rw [inf_comm, he, inf_comm]
    have hba : b + a = 1 := by rw [add_comm, hab]
    exact Prod.ext (le_antisymm (key ha hb hab h2 h1' he) (key ha hb hab h2' h1 he.symm))
      (le_antisymm (key hb ha hba h1 h2' he') (key hb ha hba h1' h2 he'.symm))
  · rintro _ ⟨f, hf, rfl⟩
    let g := (crt I J h).toLinearMap ∘ₗ f
    have hg : Function.Surjective g := (crt I J h).surjective.comp hf
    refine ⟨(LinearMap.ker (LinearMap.fst O _ _ ∘ₗ g), LinearMap.ker (LinearMap.snd O _ _ ∘ₗ g)),
      ⟨⟨_, Prod.fst_surjective.comp hg, rfl⟩, ⟨_, Prod.snd_surjective.comp hg, rfl⟩⟩, ?_⟩
    change LinearMap.ker _ ⊓ LinearMap.ker _ = _
    rw [← LinearMap.ker_prod, ← LinearEquiv.ker_comp (crt I J h) f]
    rfl
end Abstract
end GlobalTheory.SublatCount
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.SublatCount
section Abstract
variable {O N : Type} [CommRing O] [AddCommGroup N] [Module O N]
theorem encard_top : (Ker (⊤ : Ideal O) N).encard = 1 := by
  rw [Set.encard_eq_one]
  refine ⟨⊤, Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, fun y => ⟨0, Subsingleton.elim _ _⟩, by simp⟩, ?_⟩⟩
  intro L hL
  rw [eq_top_iff]
  intro x _
  simpa using smul_mem hL (c := 1) trivial x
end Abstract
end GlobalTheory.SublatCount
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.SublatCount
section Abstract
variable {O N : Type} [CommRing O] [AddCommGroup N] [Module O N]
theorem encard_prod [IsDomain O] [Module.Finite O N] [Module.Projective O N] (T : ℕ) (hT : T ≠ 0)
    (s : Finset (Ideal O)) (hs : ∀ P ∈ s, P.IsMaximal ∧ Nat.card (O ⧸ P) = T) :
    (Ker (∏ P ∈ s, P) N).encard =
      (((∑ i ∈ Finset.range (Module.finrank O N), T ^ i) ^ s.card : ℕ) : ℕ∞) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top, encard_top]; simp
  | insert P s hP ih =>
    obtain ⟨hm, hc⟩ := hs P (Finset.mem_insert_self _ _)
    have : Finite (O ⧸ P) := Nat.finite_of_card_ne_zero (hc ▸ hT)
    have hco : IsCoprime P (∏ Q ∈ s, Q) := IsCoprime.prod_right fun Q hQ =>
      Ideal.isCoprime_iff_sup_eq.2 (hm.coprime_of_ne (hs Q (Finset.mem_insert_of_mem hQ)).1
        fun h => hP (h ▸ hQ))
    rw [Finset.prod_insert hP, encard_mul _ _ hco, ih fun Q hQ => hs Q (Finset.mem_insert_of_mem hQ),
      encard_max, hc, Finset.card_insert_of_notMem hP, pow_succ', Nat.cast_mul]
end Abstract
end GlobalTheory.SublatCount
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.SublatCount
theorem finrank_lattice {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (M : Submodule (𝓞 K) V)
    (hM : Submodule.IsLattice K M) : Module.finrank (𝓞 K) M = Module.finrank K V := by
  have hr : Module.rank (𝓞 K) V = Module.rank K V :=
    (IsLocalization.rank_eq K (nonZeroDivisors (𝓞 K)) le_rfl).symm
  have : Module.rank (𝓞 K) M = Module.rank K V := by
    apply le_antisymm
    · rw [← hr]; exact Submodule.rank_le M
    · obtain ⟨s, hsM, hspan, hli⟩ := exists_linearIndependent K (M : Set V)
      rw [hM.span_eq_top] at hspan
      have h1 : Module.rank K V = Cardinal.mk s := by
        rw [← rank_top, ← hspan, rank_span_set hli]
      have h2 : LinearIndependent (𝓞 K) (fun x : s => (⟨x.1, hsM x.2⟩ : M)) := by
        apply LinearIndependent.of_comp M.subtype
        exact (LinearIndependent.iff_fractionRing (𝓞 K) K).mpr hli
      rw [h1]
      exact h2.cardinal_le_rank
  simp only [Module.finrank, this]
end GlobalTheory.SublatCount
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.SublatCount
section Abstract
variable {O N : Type} [CommRing O] [AddCommGroup N] [Module O N]
theorem mem_ker_iff (I : Ideal O) (L : Submodule O N) :
    L ∈ Ker I N ↔ Nonempty ((N ⧸ L) ≃ₗ[O] (O ⧸ I)) := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f.quotKerEquivOfSurjective hf⟩
  · rintro ⟨e⟩
    refine ⟨e.toLinearMap ∘ₗ L.mkQ, e.surjective.comp L.mkQ_surjective, ?_⟩
    rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
end Abstract
end GlobalTheory.SublatCount
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.SublatCount
theorem main : ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (M : Submodule (𝓞 K) V), Submodule.IsLattice K M → ∀ (T : ℕ) (s : Finset (Ideal (𝓞 K))), T.Prime → (∀ P ∈ s, P.IsMaximal ∧ Ideal.absNorm P = T) → {L : Submodule (𝓞 K) V | L ≤ M ∧ Nonempty ((↥M ⧸ L.comap M.subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ ∏ P ∈ s, P))}.encard = (((∑ i ∈ Finset.range (Module.finrank K V), T ^ i) ^ s.card : ℕ) : ℕ∞) := by
  intro K V _ _ _ _ _ _ _ M hM T s hT hs
  have : Module.IsTorsionFree (𝓞 K) V := Module.IsTorsionFree.trans_faithfulSMul (𝓞 K) K V
  have : Module.FinitePresentation (𝓞 K) M := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 K) M := Module.Flat.projective_of_finitePresentation
  rw [← finrank_lattice M hM, ← encard_prod (N := M) T hT.ne_zero s fun P hP =>
    ⟨(hs P hP).1, by rw [← (hs P hP).2, Ideal.absNorm_apply, Submodule.cardQuot_apply]⟩]
  refine encard_eq_of_bijOn (f := fun L => L.comap M.subtype) ⟨?_, ?_, ?_⟩
  · intro L hL
    exact (mem_ker_iff _ _).2 hL.2
  · intro L hL L' hL' h
    have := congrArg (Submodule.map M.subtype) h
    rwa [Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_eq_right.2 hL.1,
      inf_eq_right.2 hL'.1] at this
  · intro L hL
    have h : (L.map M.subtype).comap M.subtype = L := Submodule.comap_map_eq_of_injective M.injective_subtype L
    refine ⟨L.map M.subtype, ⟨Submodule.map_subtype_le _ _, ?_⟩, h⟩
    rw [h]
    exact (mem_ker_iff _ _).1 hL
end GlobalTheory.SublatCount
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.card_sublattices_quotient_prod_degree_one_primes : ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (M : Submodule (𝓞 K) V), Submodule.IsLattice K M → ∀ (T : ℕ) (s : Finset (Ideal (𝓞 K))), T.Prime → (∀ P ∈ s, P.IsMaximal ∧ Ideal.absNorm P = T) → {L : Submodule (𝓞 K) V | L ≤ M ∧ Nonempty ((↥M ⧸ L.comap M.subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ ∏ P ∈ s, P))}.encard = (((∑ i ∈ Finset.range (Module.finrank K V), T ^ i) ^ s.card : ℕ) : ℕ∞) := by
  first | exact @GlobalTheory.SublatCount.main | exact GlobalTheory.SublatCount.main | (intros; apply GlobalTheory.SublatCount.main <;> assumption)
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicGenus
section Lattices
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [NumberField K] [FiniteDimensional K V]
end Lattices
end GlobalTheory.Mass.CyclicGenus
end
section
open Matrix IsLocalRing
namespace GlobalTheory.UnramifiedHermitian
section Diagonal
variable {R : Type*} [CommRing R] (c : R →+* R) {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
end Diagonal
end GlobalTheory.UnramifiedHermitian
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
section Mat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
theorem exists_unitary [Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)]
    {A N A' N' : Matrix (Fin n) (Fin n) E} (hA : ∀ a b, cc (A a b) = A b a) (hA' : ∀ a b, cc (A' a b) = A' b a)
    (h1 : ∀ i j, A i j ∈ semiLoc v) (h2 : ∀ i j, N i j ∈ semiLoc v) (hAN : A * N = 1)
    (h1' : ∀ i j, A' i j ∈ semiLoc v) (h2' : ∀ i j, N' i j ∈ semiLoc v) (hAN' : A' * N' = 1)
    (T : GL (Fin n) E) (hT : A' = T.1ᵀ * A * T.1.map cc) :
    ∃ γ : Matrix (Fin n) (Fin n) E, γᵀ * A * γ.map cc = A ∧ ∀ i j, ((T⁻¹).1 * γ) i j ∈ semiLoc v := by
  obtain ⟨P, hP, hPi, hPA⟩ := exists_factor v hA h1 h2 hAN
  obtain ⟨Q, hQ, hQi, hQA⟩ := exists_factor v hA' h1' h2' hAN'
  have hd : A.det ≠ 0 := (Matrix.isUnit_det_of_right_inverse hAN).ne_zero
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℕ, 0 < p ∧ (p : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal :=
    ⟨Ideal.absNorm v.asIdeal, Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)), Ideal.absNorm_mem _⟩
  let T' : GL (Fin n) (LocAlg v) := Matrix.GeneralLinearGroup.map (locEmb v) T
  have hT' : T'.1ᵀ * A.map (locEmb v) * T'.1.map (locConj v) = Q.1ᵀ * 1 * Q.1.map (locConj v) := by
    rw [Matrix.mul_one, ← hQA, hT, Matrix.map_mul, Matrix.map_mul]
    rfl
  let u : GL (Fin n) (LocAlg v) := T' * Q⁻¹ * P
  have hu : u.1ᵀ * A.map (locEmb v) * u.1.map (locConj v) = A.map (locEmb v) := by
    have e : (T' * Q⁻¹).1ᵀ * A.map (locEmb v) * (T' * Q⁻¹).1.map (locConj v) = 1 := by
      rw [Units.val_mul, UnramifiedHermitian.congr_mul, hT', ← UnramifiedHermitian.congr_mul, Units.mul_inv]
      simp
    rw [Units.val_mul, UnramifiedHermitian.congr_mul, e, Matrix.mul_one, ← hPA]
  haveI : IsArtinianRing (LocAlg v) := IsArtinianRing.of_finite (v.adicCompletion (maximalRealSubfield E)) _
  obtain ⟨lam, hlam, hlu⟩ := (infinite_norm_one E).exists_notMem_finite
    (finite_not_isUnit_one_add_smul (locEmb v) u.1)
  obtain ⟨γ, hγ, hγX⟩ := exists_unitary_congr_pi (T := Unit) (A := fun _ => LocAlg v) (fun _ => locEmb v)
    (IsCMField.complexConj E : E →+* E) (fun _ => locConj v) (fun _ => locConj_locEmb v)
    (IsCMField.complexConj_apply_apply E) (fun _ => locConj_locConj v) A
    (Matrix.ext fun a b => hA b a) hd (fun _ => (locOrder v).toSubring) (fun _ z => locConj_mem v)
    (fun z => by
      obtain ⟨x, hx⟩ := exists_sub_mem_locOrder ({v} : Finset _)
        (fun w => (Finset.mem_singleton.1 w.2).symm ▸ z ())
      exact ⟨x, fun _ => hx ⟨v, Finset.mem_singleton_self v⟩⟩)
    (fun x => by
      obtain ⟨k, s, hk, hx⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2
        (Algebra.IsAlgebraic.isAlgebraic x)).exists_nsmul_eq (𝓞 E)
      exact ⟨k, Nat.pos_of_ne_zero hk, fun _ => by rw [← map_nsmul, hx]; exact locEmb_mem_locOrder v s⟩)
    p hp0 (fun _ => exists_inv_one_add v hp) (fun _ => u) (fun _ => T') (fun _ => hu) lam hlam
    (fun _ => not_not.1 hlu)
  refine ⟨γ, hγ, fun i j => (locEmb_mem_locOrder_iff v _).1 ?_⟩
  have h3 : (T'⁻¹).1 * (γ.map (locEmb v) * (u⁻¹).1) * T'.1 ∈ (locOrder v).toSubring.matrix := hγX ()
  have h4 := mul_mem (mul_mem h3 hQi) hP
  have e : (T'⁻¹).1 * (γ.map (locEmb v) * (u⁻¹).1) * T'.1 * (Q⁻¹).1 * P.1 = ((T⁻¹).1 * γ).map (locEmb v) := by
    have e1 : (u⁻¹).1 * (T'.1 * (Q⁻¹).1 * P.1) = 1 := Units.inv_mul u
    have e2 : (T'⁻¹).1 = (T⁻¹).1.map (locEmb v) := rfl
    rw [Matrix.map_mul, ← e2]
    calc _ = (T'⁻¹).1 * γ.map (locEmb v) * ((u⁻¹).1 * (T'.1 * (Q⁻¹).1 * P.1)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e1, Matrix.mul_one]
  rw [e] at h4
  exact h4 i j
end Mat
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
section Lat
variable {K V : Type} [Field K] [NumberField K] [IsCMField K] [StarRing K] (hst : ∀ x : K, star x = cc x)
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield K))) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
  (hPv : P.comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v.asIdeal)
include hst hP hPv
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
omit [FiniteDimensional K V]
theorem gram (h : V →ₗ⋆[K] V →ₗ[K] K) (hn : h.Nondegenerate) {n : ℕ} (b : Module.Basis (Fin n) K V)
    (L : Submodule (𝓞 K) V) (hb : ∀ x, x ∈ loc (K := K) P L ↔ ∀ i, b.repr x i ∈ semiLoc v)
    (hu : IsUnimodularAt h P L) :
    (∀ i j, h (b j) (b i) ∈ semiLoc v) ∧ ∃ N : Matrix (Fin n) (Fin n) K, (∀ i j, N i j ∈ semiLoc v) ∧
      (Matrix.of fun i j => h (b j) (b i)) * N = 1 := by
  have hm : ∀ x, x ∈ loc (K := K) P L ↔ ∀ y ∈ loc (K := K) P L, h y x ∈ semiLoc v := fun x => by
    conv_lhs => rw [← hu, mem_dualAt]
    simp only [mem_locR_iff hst v hP hPv]
  have hbi : ∀ i, b i ∈ loc (K := K) P L := fun i => (hb _).2 fun j => by
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine ⟨fun i j => (hm _).1 (hbi i) _ (hbi j), ?_⟩
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => h (b j) (b i) with hA
  have hd : A.det ≠ 0 := fun h0 => by
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc0 (b.equivFun.symm.map_eq_zero_iff.1 (hn.2 _ fun y => ?_))
    rw [form_eq hst h b, ← hA, LinearEquiv.apply_symm_apply, herm_eq_dotProduct, hc, zero_dotProduct]
  refine ⟨A⁻¹, fun i j => ?_, Matrix.mul_nonsing_inv _ hd.isUnit⟩
  have := (hb _).1 ((hm (b.equivFun.symm (Pi.single i 1 ᵥ* A⁻¹))).2 fun y hy => by
    rw [form_eq hst h b, ← hA, LinearEquiv.apply_symm_apply, herm_eq_dotProduct, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ hd.isUnit, Matrix.vecMul_one, single_dotProduct, one_mul]
    exact cc_mem_semiLoc v ((hb y).1 hy i)) j
  rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
  simpa using this
end Lat
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
section Lat
variable {K V : Type} [Field K] [NumberField K] [IsCMField K] [StarRing K] (hst : ∀ x : K, star x = cc x)
  (v : HeightOneSpectrum (𝓞 (maximalRealSubfield K))) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
  (hPv : P.comap (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = v.asIdeal)
include hst hP hPv
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem exists_isom [Algebra.Unramified (𝓞 (maximalRealSubfield K)) (𝓞 K)]
    (h : V →ₗ⋆[K] V →ₗ[K] K) (hs : h.IsSymm) (hn : h.Nondegenerate) (L L' : Submodule (𝓞 K) V)
    (hL : Submodule.IsLattice K L) (hL' : Submodule.IsLattice K L')
    (hu : IsUnimodularAt h P L) (hu' : IsUnimodularAt h P L') :
    ∃ g ∈ isom h, gmap g (loc (K := K) P L) = loc (K := K) P L' := by
  obtain ⟨b, hb⟩ := exists_basis hst v hP hPv L hL
  obtain ⟨b', hb'⟩ := exists_basis hst v hP hPv L' hL'
  obtain ⟨h1, N, h2, hN⟩ := gram hst v hP hPv h hn b L hb hu
  obtain ⟨h1', N', h2', hN'⟩ := gram hst v hP hPv h hn b' L' hb' hu'
  let T : GL (Fin (Module.finrank K V)) K :=
    ⟨b.toMatrix b', b'.toMatrix b, b.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip b⟩
  obtain ⟨γ, hγ, hγT⟩ := exists_unitary v (A := Matrix.of fun i j => h (b j) (b i))
    (A' := Matrix.of fun i j => h (b' j) (b' i)) (fun i j => (hst _).symm.trans (hs.eq _ _))
    (fun i j => (hst _).symm.trans (hs.eq _ _)) h1 h2 hN h1' h2' hN' T (by
      ext i j
      rw [← Published.herm_col, Matrix.of_apply, form_eq hst h b]
      rfl)
  have hγd : γ.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det hγ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at this
    exact (Matrix.isUnit_det_of_right_inverse hN).ne_zero this.symm
  let g : V ≃ₗ[K] V := (b.equivFun.trans
    (Matrix.toLinearEquiv' γ (Matrix.invertibleOfIsUnitDet γ hγd.isUnit))).trans b.equivFun.symm
  have hg : ∀ x, b.equivFun (g x) = γ *ᵥ b.equivFun x := fun x => b.equivFun.apply_symm_apply _
  have hgi : ∀ x y, h (g x) (g y) = h x y := fun x y => by
    rw [form_eq hst h b, form_eq hst h b y x, hg, hg, herm_mulVec, hγ]
  have hle : ∀ x ∈ loc (K := K) P L, g x ∈ loc (K := K) P L' := fun x hx => (hb' _).2 fun i => by
    have e : b'.repr (g x) i = ((b'.toMatrix b * γ) *ᵥ b.equivFun x) i := by
      rw [← Matrix.mulVec_mulVec, ← hg]
      exact (congrFun (b.toMatrix_mulVec_repr b' (g x)) i).symm
    rw [e, Matrix.mulVec, dotProduct]
    exact Subalgebra.sum_mem _ fun j _ => mul_mem (hγT i j) ((hb x).1 hx j)
  refine ⟨g, hgi, le_antisymm ?_ fun z hz => ⟨g.symm z, ?_, g.apply_symm_apply z⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hle x hx
  · rw [← hu, SetLike.mem_coe, mem_dualAt]
    intro y hy
    rw [← hgi, g.apply_symm_apply]
    rw [← hu', mem_dualAt] at hz
    exact hz _ (hle y hy)
end Lat
end GlobalTheory.Mass.UnimodLoc
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.HermitianLatticesTheory
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.GenusSelfDual GlobalTheory.LocalIsomAt
namespace GlobalTheory.Mass.UnimodLoc
theorem exists_isom_of_isUnimodularAt : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → h.Nondegenerate → ∀ (L L' : Submodule (𝓞 K) V), Submodule.IsLattice K L → Submodule.IsLattice K L' → ∀ P : Ideal (𝓞 K), P.IsMaximal → IsUnimodularAt h P L → IsUnimodularAt h P L' → ∃ g ∈ isom h, gmap g (loc (K := K) P L) = loc (K := K) P L' := by
  intro K V _ _ _ _ _ _ _ _ h hc hs hn L L' hL hL' P hP hu hu'
  obtain ⟨_, hst⟩ := (GlobalTheory.LeastExponentCompare.conj_iff K star).1 ⟨hc.2.1, by
    obtain ⟨θ, t, e1, e2⟩ := hc.2.2 P hP
    refine ⟨algebraMap (𝓞 K) K θ, fun e => e2 ?_⟩
    rw [show t = θ from RingOfIntegers.ext (e1.trans e), sub_self]
    exact zero_mem _⟩
  have hst' : ∀ x : K, star x = cc x := congrFun hst
  haveI := Formalism.L2.Pj.unramBridge_holds K fun Q hQ => by
    obtain ⟨θ, t, e1, e2⟩ := hc.2.2 Q hQ
    refine ⟨θ, ?_⟩
    have : RingOfIntegers.mapRingEquiv (IsCMField.complexConj K : K ≃+* K) θ = t :=
      RingOfIntegers.ext (e1.trans (hst' _)).symm
    rwa [this]
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField K)⟩
  exact exists_isom hst' (w.under (𝓞 (maximalRealSubfield K))) hP.isPrime rfl h hs hn L L' hL hL' hu hu'
end GlobalTheory.Mass.UnimodLoc
end
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicGenus
section Lattices
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable (h : V →ₗ⋆[K] V →ₗ[K] K) (hK : IsCMUnram K) (hs : h.IsSymm) (hn : h.Nondegenerate)
include hK hs hn
theorem backward (s : Finset (Ideal (𝓞 K))) (hm : ∀ P ∈ s, P.IsMaximal)
    (hco : IsCoprime (∏ P ∈ s, P) (conjIdeal (K := K) (∏ P ∈ s, P)))
    (L N M M' : Submodule (𝓞 K) V) (hM : Submodule.IsLattice K M) (hM' : Submodule.IsLattice K M')
    (uM : IsUnimodular h M) (uM' : IsUnimodular h M') (hLM : L ≤ M) (hNM : N ≤ M')
    (cL : Cyc M L (∏ P ∈ s, P)) (cN : Cyc M' N (∏ P ∈ s, P)) : SameGenus h L N := by
  have ld := locDual (𝓞 K) K V h hs star_algebraMap_ringOfIntegers_mem_range
  have key : ∀ P ∈ s, ∃ g ∈ isom h, gmap g (loc (K := K) P L) = loc (K := K) P N := by
    intro P hPs
    have hP := hm P hPs
    have hP' := conj_isMaximal hP
    have u' := (ld M' hM'.fg).2.1 uM' P hP
    obtain ⟨g, hg, hgM⟩ := UnimodLoc.exists_isom_of_isUnimodularAt K V h hK hs hn M M' hM hM' P hP
      ((ld M hM.fg).2.1 uM P hP) u'
    have hle : ∀ Q ∈ s, ∏ P ∈ s, P ≤ Q := fun Q hQ => Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun P => P) hQ)
    have hIP := hle P hPs
    have hIc : ¬ ∏ P ∈ s, P ≤ conjIdeal (K := K) P := fun hle =>
      hP'.ne_top (top_le_iff.1 ((Ideal.isCoprime_iff_sup_eq.1 hco).ge.trans (sup_le hle (conj_mono hIP))))
    have hne : conjIdeal (K := K) P ≠ P := fun e => hIc (hIP.trans e.ge)
    obtain ⟨t, ht, htI⟩ : ∃ t ∈ hcompl (K := K) P, t ∈ ∏ Q ∈ s.erase P, Q := by
      have c1 : IsCoprime (∏ Q ∈ s.erase P, Q) P := IsCoprime.prod_left fun Q hQ =>
        Ideal.isCoprime_iff_sup_eq.2 ((hm Q (Finset.mem_of_mem_erase hQ)).coprime_of_ne hP
          (Finset.ne_of_mem_erase hQ))
      have c2 : IsCoprime (∏ Q ∈ s.erase P, Q) (conjIdeal (K := K) P) := IsCoprime.prod_left fun Q hQ =>
        Ideal.isCoprime_iff_sup_eq.2 ((hm Q (Finset.mem_of_mem_erase hQ)).coprime_of_ne hP' fun e =>
          hIc ((hle Q (Finset.mem_of_mem_erase hQ)).trans e.le))
      obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.1 (c1.mul_right c2)
      refine ⟨a, locBasic_mem_hcompl P a (fun h => hP.ne_top ?_) (fun h => hP'.ne_top ?_), ha⟩
      · rw [Ideal.eq_top_iff_one, ← hab]; exact P.add_mem h (Ideal.mul_le_inf hb).1
      · rw [Ideal.eq_top_iff_one, ← hab]; exact Ideal.add_mem _ h (Ideal.mul_le_inf hb).2
    have hPI : ∀ r ∈ P, ∃ t ∈ hcompl (K := K) P, t * r ∈ ∏ Q ∈ s, Q := fun r hr =>
      ⟨t, ht, by rw [← Finset.prod_erase_mul s _ hPs]; exact Ideal.mul_mem_mul htI hr⟩
    have a1 := (isomAct (𝓞 K) K V h g hg M).2.1 P
    have a2 := (isomAct (𝓞 K) K V h g hg L).2.1 P
    have d1 := (cL.gmap g).localise hP (hcompl (K := K) P) (genusBasic_hS P hP) hIP hPI (a1.trans hgM)
    have d2 := cN.localise hP (hcompl (K := K) P) (genusBasic_hS P hP) hIP hPI rfl
    obtain ⟨g', hg', -, hg2⟩ := GlobalTheory.Mass.Hyperplane.main K V h hK hs hn M' hM' P hP hne u' _ _ inf_le_left inf_le_left
      (equiv_of_cyc d1) (equiv_of_cyc d2)
    refine ⟨g' * g, (isom h).mul_mem hg' hg, ?_⟩
    have l1 : loc (K := K) P (gmap g L) ≤ loc (K := K) P M' := by
      rw [← hgM, ← a1]
      exact locBasic_locS_mono _ (Submodule.map_mono hLM)
    unfold loc at hg2 l1 a2 ⊢
    rw [locBasic_locS_inf, locBasic_locS_inf, locBasic_locS_idem, locBasic_locS_idem, inf_eq_right.2 l1,
      inf_eq_right.2 (locBasic_locS_mono _ hNM)] at hg2
    rw [genusBasic_gmap_mul, ← a2, hg2]
  intro P hP
  have hP' := conj_isMaximal hP
  have mem : ∀ Q : Ideal (𝓞 K), Q.IsMaximal → ∏ P ∈ s, P ≤ Q → Q ∈ s := fun Q hQ hle => by
    obtain ⟨Q', hQ', hle'⟩ := (hQ.isPrime.prod_le).1 hle
    rwa [← (hm Q' hQ').eq_of_le hQ.ne_top hle']
  by_cases h1 : ∏ P ∈ s, P ≤ P
  · exact key P (mem P hP h1)
  by_cases h2 : ∏ P ∈ s, P ≤ conjIdeal (K := K) P
  · have := key _ (mem _ hP' h2)
    unfold loc at this ⊢
    rwa [hcompl_conj] at this
  obtain ⟨t, ht, htI⟩ : ∃ t ∈ hcompl (K := K) P, t ∈ ∏ Q ∈ s, Q := by
    obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.1 h1
    obtain ⟨b, hb, hb'⟩ := SetLike.not_le_iff_exists.1 h2
    by_cases hac : a ∈ conjIdeal (K := K) P
    · by_cases hbp : b ∈ P
      · refine ⟨a + b, locBasic_mem_hcompl P _ (fun h => ha' ?_) (fun h => hb' ?_), Ideal.add_mem _ ha hb⟩
        · simpa using P.sub_mem h hbp
        · simpa using (conjIdeal (K := K) P).sub_mem h hac
      · exact ⟨b, locBasic_mem_hcompl P _ hbp hb', hb⟩
    · exact ⟨a, locBasic_mem_hcompl P _ ha' hac, ha⟩
  have eq : ∀ {A B : Submodule (𝓞 K) V}, B ≤ A → Cyc A B (∏ P ∈ s, P) →
      loc (K := K) P B = loc (K := K) P A := fun hle hc =>
    le_antisymm (locBasic_locS_mono _ hle)
      ((locBasic_locS_mono _ fun y hy => locBasic_mem_locS.2 ⟨t, ht, hc.smul_mem htI hy⟩).trans (locBasic_locS_idem _ _).le)
  rw [eq hLM cL, eq hNM cN]
  exact UnimodLoc.exists_isom_of_isUnimodularAt K V h hK hs hn M M' hM hM' P hP
    ((ld M hM.fg).2.1 uM P hP) ((ld M' hM'.fg).2.1 uM' P hP)
end Lattices
end GlobalTheory.Mass.CyclicGenus
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicGenus
section Primes
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem exists_half (hK : IsCMUnram K) {T : ℕ} (hT : T.Prime)
    (H : ∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) :
    ∃ s : Finset (Ideal (𝓞 K)), s.card = fDeg K ∧ (∀ P ∈ s, P.IsMaximal ∧ Ideal.absNorm P = T) ∧
      IsCoprime (∏ P ∈ s, P) (conjIdeal (K := K) (∏ P ∈ s, P)) ∧
      (∏ P ∈ s, P) * conjIdeal (K := K) (∏ P ∈ s, P) = Ideal.span {(T : 𝓞 K)} := by
  obtain ⟨S, hm, hp, hc⟩ := exists_primes hT H
  let e : Ideal (𝓞 K) ↪ Cardinal := embeddingToCardinal
  let s := S.filter fun P => e P < e (conjIdeal (K := K) P)
  have hS : ∀ P ∈ S, conjIdeal (K := K) P ∈ S := fun P hP =>
    (hm _).2 ⟨conj_isMaximal ((hm P).1 hP).1, mem_conj.2 (by rw [map_natCast]; exact ((hm P).1 hP).2)⟩
  have hinj : Function.Injective (conjIdeal (K := K) (R := 𝓞 K)) :=
    Function.Involutive.injective conj_conj
  have him : s.image (conjIdeal (K := K)) = S.filter fun P => ¬ e P < e (conjIdeal (K := K) P) := by
    ext P
    simp only [s, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨Q, ⟨hQ, hlt⟩, rfl⟩
      exact ⟨hS Q hQ, by rw [conj_conj]; exact hlt.not_gt⟩
    · rintro ⟨hP, hlt⟩
      refine ⟨_, ⟨hS P hP, ?_⟩, conj_conj P⟩
      rw [conj_conj]
      have h1 := (hm P).1 hP
      exact lt_of_le_of_ne (not_lt.1 hlt) fun h => conj_ne hK hT h1.1 (H P h1.1 h1.2).1 (e.injective h)
  have hsm : ∀ P ∈ s, P.IsMaximal := fun P hP => ((hm P).1 (Finset.mem_filter.1 hP).1).1
  refine ⟨s, ?_, fun P hP => ?_, ?_, ?_⟩
  · have h1 := Finset.card_filter_add_card_filter_not (s := S) fun P => e P < e (conjIdeal (K := K) P)
    rw [← him, Finset.card_image_of_injective _ hinj, hc] at h1
    have := hK.1
    have h2 := IsTotallyComplex.finrank (K := K)
    have h3 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    have h4 := IsTotallyComplex.nrRealPlaces_eq_zero (K := K)
    change s.card + s.card = _ at h1
    unfold fDeg
    omega
  · have h1 := (hm P).1 (Finset.mem_filter.1 hP).1
    exact ⟨h1.1, (H P h1.1 h1.2).1⟩
  · rw [conj_prod]
    refine IsCoprime.prod_left fun P hP => IsCoprime.prod_right fun Q hQ => ?_
    refine Ideal.isCoprime_iff_sup_eq.2 ((hsm P hP).coprime_of_ne (conj_isMaximal (hsm Q hQ)) ?_)
    rintro rfl
    have h1 := (Finset.mem_filter.1 hP).2
    rw [conj_conj] at h1
    exact h1.not_gt (Finset.mem_filter.1 hQ).2
  · rw [conj_prod, ← hp, ← Finset.prod_filter_mul_prod_filter_not S (fun P => e P < e (conjIdeal (K := K) P)),
      ← him, Finset.prod_image (fun _ _ _ _ h => hinj h)]
end Primes
end GlobalTheory.Mass.CyclicGenus
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicGenus
section Lattices
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable (h : V →ₗ⋆[K] V →ₗ[K] K) (hK : IsCMUnram K) (hs : h.IsSymm) (hn : h.Nondegenerate)
include hK hs hn
theorem forward (T : 𝓞 K) (S : Finset (Ideal (𝓞 K))) (hS : ∀ P ∈ S, P.IsMaximal)
    (hp : ∏ P ∈ S, P = Ideal.span {T}) (L N : Submodule (𝓞 K) V) (hL : IsIntLat h L)
    (eL : (↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {T}))
    (hN : N ∈ genus h L) :
    IsIntLat h N ∧ Nonempty ((↥(dual h N) ⧸ N.comap (dual h N).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {T})) := by
  obtain ⟨h0, -, -, hg, -⟩ := DiscOrder.main K V h hK hs hn L hL
  obtain ⟨hNi, hd⟩ := hg N hN
  refine ⟨hNi, ?_⟩
  have ld := locDual (𝓞 K) K V h hs star_algebraMap_ringOfIntegers_mem_range
  have hc := cyc_of_equiv eL
  have hinf : ∀ r : 𝓞 K, (∀ P ∈ S, r ∈ P) ↔ r ∈ Ideal.span {T} := by
    intro r
    rw [← hp, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · simp
    · intro P hP Q hQ hne
      exact Ideal.isCoprime_iff_sup_eq.2 ((hS P hP).coprime_of_ne (hS Q hQ) hne)
  have tr : ∀ P : Ideal (𝓞 K), P.IsMaximal → ∀ r : 𝓞 K,
      (∀ y ∈ loc (K := K) P (dual h L), r • y ∈ loc (K := K) P L) ↔
        ∀ y ∈ loc (K := K) P (dual h N), r • y ∈ loc (K := K) P N := by
    intro P hP r
    obtain ⟨g, hg, hgL⟩ := hN.2 P hP
    refine transfer g ?_ hgL r
    obtain ⟨a1, a2, -, -, a5⟩ := isomAct (𝓞 K) K V h g hg L
    have b1 := (ld (gmap g L) (a5.2 hL.1).fg).1 P hP.isPrime
    have b2 := (ld N hN.1.fg).1 P hP.isPrime
    rw [b2.1, ← b2.2, ← hgL, ← a2 P, b1.2, ← b1.1, a1, (isomAct (𝓞 K) K V h g hg (dual h L)).2.1 P]
  obtain ⟨x, hx, hxa⟩ := exists_ann (A := dual h N) (B := N) S hS
    (fun r hr y hy => genusBasic_lg (K := K) N _ fun P hP =>
      (tr P hP r).1 (smul_loc _ fun z hz => hc.smul_mem ((hinf r).1 hr) hz) y (locBasic_le_locS _ _ hy))
    (fun P hP r hr => by
      by_contra hcon
      push Not at hcon
      obtain ⟨z, hz, -, hz2⟩ := hc
      obtain ⟨t, ht, htz⟩ := (tr P (hS P hP) r).2 (smul_loc _ hcon) z (locBasic_le_locS _ _ hz)
      rw [smul_smul, hz2, ← hinf] at htz
      exact ((hS P hP).isPrime.mem_or_mem (htz P hP)).elim (genusBasic_hS P (hS P hP) t ht) hr)
  obtain ⟨f, hf, -⟩ := exists_inj x hx (I := Ideal.span {T}) fun r => (hxa r).trans (hinf r)
  have c1 : Nat.card (↥(dual h N) ⧸ N.comap (dual h N).subtype) = Nat.card (𝓞 K ⧸ Ideal.span {T}) := by
    rw [← Nat.card_congr eL.toEquiv]
    exact hd
  have : Finite (↥(dual h N) ⧸ N.comap (dual h N).subtype) := Nat.finite_of_card_ne_zero (by
    change discN h N ≠ 0
    rwa [hd])
  exact ⟨(LinearEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨hf, c1.symm⟩)).symm⟩
end Lattices
end GlobalTheory.Mass.CyclicGenus
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicGenus
theorem main : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → h.Nondegenerate → ∀ T : ℕ, T.Prime → (∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) → (∃ s : Finset (Ideal (𝓞 K)), s.card = fDeg K ∧ (∀ P ∈ s, P.IsMaximal ∧ Ideal.absNorm P = T) ∧ IsCoprime (∏ P ∈ s, P) (conjIdeal (K := K) (∏ P ∈ s, P)) ∧ (∏ P ∈ s, P) * conjIdeal (K := K) (∏ P ∈ s, P) = Ideal.span {(T : 𝓞 K)}) ∧ ∀ L N : Submodule (𝓞 K) V, IsIntLat h L → Nonempty ((↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)})) → (N ∈ genus h L ↔ IsIntLat h N ∧ Nonempty ((↥(dual h N) ⧸ N.comap (dual h N).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)}))) := by
  intro K V _ _ _ _ _ _ _ _ h hK hs hn T hT H
  refine ⟨exists_half hK hT H, fun L N hL ⟨eL⟩ => ⟨fun hN => ?_, fun ⟨hN, eN⟩ => ⟨hN.1, ?_⟩⟩⟩
  · obtain ⟨S, hm, hp, -⟩ := exists_primes hT H
    exact forward h hK hs hn _ S (fun P hP => ((hm P).1 hP).1) hp L N hL eL hN
  · obtain ⟨s, -, hm, hco, hp⟩ := exists_half hK hT H
    have h0 : ∏ P ∈ s, P ≠ ⊥ := by
      intro e
      rw [e, Ideal.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at hp
      exact hT.ne_zero (by exact_mod_cast hp)
    have one := (GlobalTheory.Mass.SplitOver.main K V h hK hs hn _ h0 hco).1
    rw [hp] at one
    obtain ⟨M, ⟨hM, uM, hLM, ⟨cL⟩⟩, -⟩ := one L hL ⟨eL⟩
    obtain ⟨M', ⟨hM', uM', hNM, ⟨cN⟩⟩, -⟩ := one N hN eN
    exact backward h hK hs hn s (fun P hP => (hm P hP).1) hco L N M M' hM hM' uM uM' hLM hNM
      (cyc_of_equiv cL) (cyc_of_equiv cN)
end GlobalTheory.Mass.CyclicGenus
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.cyclicDiscriminant_lattices_form_one_genus : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → h.Nondegenerate → ∀ T : ℕ, T.Prime → (∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) → (∃ s : Finset (Ideal (𝓞 K)), s.card = fDeg K ∧ (∀ P ∈ s, P.IsMaximal ∧ Ideal.absNorm P = T) ∧ IsCoprime (∏ P ∈ s, P) (conjIdeal (K := K) (∏ P ∈ s, P)) ∧ (∏ P ∈ s, P) * conjIdeal (K := K) (∏ P ∈ s, P) = Ideal.span {(T : 𝓞 K)}) ∧ ∀ L N : Submodule (𝓞 K) V, IsIntLat h L → Nonempty ((↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)})) → (N ∈ genus h L ↔ IsIntLat h N ∧ Nonempty ((↥(dual h N) ⧸ N.comap (dual h N).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)}))) := by
  first | exact @GlobalTheory.Mass.CyclicGenus.main | exact GlobalTheory.Mass.CyclicGenus.main | (intros; apply GlobalTheory.Mass.CyclicGenus.main <;> assumption)
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_unimodular_overlattice_cyclic_split_discriminant : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → h.Nondegenerate → ∀ (𝔓 : Ideal (𝓞 K)), 𝔓 ≠ ⊥ → IsCoprime 𝔓 (conjIdeal (K := K) 𝔓) → (∀ L : Submodule (𝓞 K) V, IsIntLat h L → Nonempty ((↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ 𝔓 * conjIdeal (K := K) 𝔓)) → ∃! M : Submodule (𝓞 K) V, Submodule.IsLattice K M ∧ IsUnimodular h M ∧ L ≤ M ∧ Nonempty ((↥M ⧸ L.comap M.subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ 𝔓))) ∧ ∀ M L : Submodule (𝓞 K) V, Submodule.IsLattice K M → IsUnimodular h M → L ≤ M → Nonempty ((↥M ⧸ L.comap M.subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ 𝔓)) → IsIntLat h L ∧ Nonempty ((↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ 𝔓 * conjIdeal (K := K) 𝔓)) := by
  first | exact @GlobalTheory.Mass.SplitOver.main | exact GlobalTheory.Mass.SplitOver.main | (intros; apply GlobalTheory.Mass.SplitOver.main <;> assumption)
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory IsDedekindDomain
open scoped ENNReal Classical
namespace GlobalTheory.Mass.MaxGenus
section Local
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem exists_norm (hK : IsCMUnram K) {p : HeightOneSpectrum (𝓞 K)}
    (hc : conjIdeal (K := K) p.asIdeal = p.asIdeal) {u : K} (hu : p.valuation K u ≤ 1)
    (us : star u = u) : ∃ c : K, p.valuation K c ≤ 1 ∧ p.valuation K (star c * c - u) < 1 := by
  have inj : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  let σ := locBasic_sigma inj hstar
  have hσ : ∀ r, algebraMap (𝓞 K) K (σ r) = star (algebraMap (𝓞 K) K r) := locBasic_sigma_spec inj hstar
  have hle : p.asIdeal ≤ p.asIdeal.comap σ := by
    rw [← locBasic_conj_eq inj hstar, hc]
  have := p.isMaximal
  letI : Field (𝓞 K ⧸ p.asIdeal) := Ideal.Quotient.field _
  haveI : Finite (𝓞 K ⧸ p.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ p.ne_bot
  let τ := Ideal.quotientMap p.asIdeal σ hle
  have hτ : ∀ r, τ (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (σ r) := fun r => rfl
  have σσ : ∀ r, σ (σ r) = r := fun r => inj (by rw [hσ, hσ, star_star])
  obtain ⟨θ, t, et, hθ⟩ := hK.2.2 _ p.isMaximal
  obtain ⟨n, d, e⟩ := p.exists_primeCompl_mul_eq_of_integer u hu
  have fix : σ (n * σ d) = n * σ d := inj (by
    rw [hσ, map_mul, hσ, ← e, star_mul', star_mul', star_star, us]; ring)
  obtain ⟨c, ec⟩ := norm_onto τ (fun a => by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [hτ, hτ, σσ]) (θ := Ideal.Quotient.mk _ θ) (u := Ideal.Quotient.mk _ (n * σ d))
    (by
      rw [hτ, ← map_sub, Ne, Ideal.Quotient.eq_zero_iff_mem, show σ θ = t from inj (by rw [hσ, et])]
      exact hθ) (by rw [hτ, fix])
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [hτ, ← map_mul, Ideal.Quotient.eq] at ec
  have d1 := val_one (K := K) d.2
  have d2 := val_one (K := K) (star_notMem hc (hσ d) d.2)
  have d0 : algebraMap (𝓞 K) K d ≠ 0 := fun z => by simp [z] at d1
  have d0' : star (algebraMap (𝓞 K) K d) ≠ 0 := star_ne_zero.2 d0
  refine ⟨algebraMap (𝓞 K) K c / algebraMap (𝓞 K) K d, ?_, ?_⟩
  · rw [map_div₀, d1, div_one]; exact p.valuation_le_one c
  · have : star (algebraMap (𝓞 K) K c / algebraMap (𝓞 K) K d) * (algebraMap (𝓞 K) K c / algebraMap (𝓞 K) K d) - u
        = algebraMap (𝓞 K) K (σ c * c - n * σ d) / (algebraMap (𝓞 K) K (σ d) * algebraMap (𝓞 K) K d) := by
      rw [map_sub, map_mul, map_mul, hσ, hσ, ← e, star_div₀]
      field_simp
    rw [this, map_div₀, map_mul, d1, d2, mul_one, div_one]
    exact (p.valuation_lt_one_iff_mem _).2 ec
end Local
end GlobalTheory.Mass.MaxGenus
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory IsDedekindDomain
open scoped ENNReal Classical
namespace GlobalTheory.Mass.MaxGenus
section Local
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem exists_ext [FiniteDimensional K V] {h : V →ₗ⋆[K] V →ₗ[K] K} (hK : IsCMUnram K) (hs : h.IsSymm)
    (hn : h.Nondegenerate) {M : Submodule (𝓞 K) V} (hM : IsMaxLat h M) {p : HeightOneSpectrum (𝓞 K)}
    (hb : p.asIdeal ∈ badP h M) {π : K} (πs : star π = π)
    (πv : p.valuation K π = WithZero.exp (-1 : ℤ)) :
    ∃ L : Submodule (𝓞 K) (V × K), Submodule.IsLattice K L ∧ IsUnimodularAt (extForm h π) p.asIdeal L ∧
      (0, 1) ∈ loc (K := K) p.asIdeal L ∧
      (∃ w ∈ loc (K := K) p.asIdeal L, extForm h π w (0, 1) = 1) ∧
      ∀ v, (v, 0) ∈ loc (K := K) p.asIdeal L ↔ v ∈ loc (K := K) p.asIdeal M := by
  obtain ⟨hc, -, -, x, xM, ⟨a, ea, a1, a2⟩, hd⟩ := (GlobalTheory.T.maximalHermitianLattice_local_structure_discriminant K V h hK hs hn M hM).2.2.2 _ hb
  have av : p.valuation K (h x x) = WithZero.exp (-1 : ℤ) := ea ▸ val_unif a1 a2
  have a0 : h x x ≠ 0 := fun z => WithZero.exp_ne_zero (by rw [← av, z, map_zero])
  have π0 : π ≠ 0 := fun z => WithZero.exp_ne_zero (by rw [← πv, z, map_zero])
  have e0 : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) ≠ 0 := WithZero.exp_ne_zero
  obtain ⟨l1, l2⟩ := loc_int hs hM.1 p.isPrime
  have xL : x ∈ loc (K := K) p.asIdeal M := locBasic_le_locS _ _ xM
  have md : ∀ y, y ∈ loc (K := K) p.asIdeal (dual h M) ↔
      ∀ m ∈ loc (K := K) p.asIdeal M, p.valuation K (h m y) ≤ 1 := fun y => by
    rw [← l1, locDual_mem_dualAt]
    simp only [mem_locR hc]
  have uv : p.valuation K (-π / h x x) = 1 := by
    rw [map_div₀, Valuation.map_neg, πv, av, div_self e0]
  obtain ⟨c, cA, cN⟩ := exists_norm hK hc uv.le (by rw [star_div₀, star_neg, πs, LocWitt.symm' hs])
  have Nv : p.valuation K (star c * c) = 1 := by
    rw [← uv]
    exact Valuation.map_eq_of_sub_lt _ (uv ▸ cN)
  have c0 : c ≠ 0 := fun z => by simp [z] at Nv
  have hm : ∀ m ∈ loc (K := K) p.asIdeal M, p.valuation K (h m x / π) ≤ 1 := by
    obtain ⟨y, y1, y2⟩ : ∃ y ∈ loc (K := K) p.asIdeal (dual h M), y ∉ loc (K := K) p.asIdeal M := by
      by_contra! hh
      exact hb.2 (l1.trans (le_antisymm hh l2))
    obtain ⟨r, rA, hr⟩ := hd y y1
    rw [mem_locR hc] at rA
    have r1 : p.valuation K r = 1 := by
      refine le_antisymm rA (not_lt.1 fun lt => y2 ?_)
      have := smul_mem_loc hc M (r * (h x x)⁻¹) (by
        rw [map_mul, map_inv₀, av, mul_inv_le_iff₀ (zero_lt_iff.2 e0), one_mul]
        exact le_of_lt_one lt) x xL
      simpa using Submodule.add_mem _ hr this
    intro m hm
    have b := (p.valuation K).map_sub_le ((md y).1 y1 m hm) ((md _).1 (l2 hr) m hm)
    have : h m y - h m (y - (r * (h x x)⁻¹) • x) = r * (h m x / h x x) := by
      simp only [map_sub, map_smul, smul_eq_mul]; ring
    rw [this, map_mul, r1, one_mul, map_div₀, av] at b
    rwa [map_div₀, πv]
  have hG : p.valuation K ((star c * c * h x x + π) / π ^ 2) ≤ 1 := by
    have : (star c * c * h x x + π) / π ^ 2 = (star c * c - -π / h x x) * h x x / (π * π) := by
      field_simp; ring
    rw [this, map_div₀, map_mul, map_mul, av, πv, mul_div_mul_right _ _ e0,
      div_le_one₀ (zero_lt_iff.2 e0)]
    exact le_of_lt_one cN
  have πA : p.valuation K π ≤ 1 := by
    rw [πv, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have key := abs_unimod (h := h) hs (Λ := (loc (K := K) p.asIdeal M).toAddSubgroup)
    (A := (p.valuation K).integer) (star_le hc) (smul_mem_loc hc M)
    (fun v hv w hw => (md w).1 (l2 hw) v hv) (π := π) (c := c) (x := x) πA π0 πs xL a0 cA c0
    (by change p.valuation K _ ≤ 1; rw [map_inv₀, Nv, inv_one])
    (by change p.valuation K _ ≤ 1; rw [map_div₀, πv, av, div_self e0]) hm hG
    (fun y hy => by
      obtain ⟨r, rA, hr⟩ := hd y ((md y).2 hy)
      exact ⟨r, (mem_locR hc r).1 rA, hr⟩)
  let w : V × K := ((π⁻¹ * c) • x, π⁻¹)
  let L : Submodule (𝓞 K) (V × K) := M.map (LinearMap.inl (𝓞 K) V K) ⊔ Submodule.span (𝓞 K) {w}
  have dec : ∀ z : V × K, z = (z.1 - (z.2 * c) • x, 0) + (π * z.2) • w := fun z => by
    refine Prod.ext ?_ ?_
    · simp only [w, Prod.fst_add, Prod.smul_fst, smul_smul]
      rw [show π * z.2 * (π⁻¹ * c) = z.2 * c by field_simp]; simp
    · simp only [w, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; simp
  have mL : ∀ z : V × K, z ∈ L ↔ π * z.2 ∈ (1 : Submodule (𝓞 K) K) ∧ z.1 - (z.2 * c) • x ∈ M := by
    intro z
    constructor
    · intro hz
      obtain ⟨_, ⟨m, hm, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [← algebraMap_smul K r w]
      refine ⟨Submodule.mem_one.2 ⟨r, ?_⟩, ?_⟩
      · simp only [w, Prod.snd_add, Prod.smul_snd, smul_eq_mul, LinearMap.inl_apply]; field_simp; simp
      · simpa [w, smul_smul, mul_assoc] using hm
    · rintro ⟨h1, h2⟩
      obtain ⟨r, er⟩ := Submodule.mem_one.1 h1
      rw [dec z, ← er, algebraMap_smul]
      exact Submodule.add_mem_sup ⟨_, h2, rfl⟩ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
  have mL' : ∀ z : V × K, z ∈ loc (K := K) p.asIdeal L ↔
      p.valuation K (π * z.2) ≤ 1 ∧ z.1 - (z.2 * c) • x ∈ loc (K := K) p.asIdeal M := by
    intro z
    have e1 : ∀ s : 𝓞 K, π * (s • z).2 = s • (π * z.2) := fun s => by simp
    have e2 : ∀ s : 𝓞 K, (s • z).1 - ((s • z).2 * c) • x = s • (z.1 - (z.2 * c) • x) := fun s => by
      simp [smul_sub]
    rw [← mem_locR hc, locR, mem_loc hc, mem_loc hc, mem_loc hc]
    simp only [mL, e1, e2]
    constructor
    · rintro ⟨s, hs, h1, h2⟩
      exact ⟨⟨s, hs, h1⟩, s, hs, h2⟩
    · rintro ⟨⟨s, hs, h1⟩, s', hs', h2⟩
      refine ⟨s * s', fun b => (p.isPrime.mem_or_mem b).elim hs hs', ?_, ?_⟩
      · rw [mul_comm s, mul_smul]; exact Submodule.smul_mem _ _ h1
      · rw [mul_smul]; exact Submodule.smul_mem _ _ h2
  refine ⟨L, ⟨(hM.1.1.fg.map _).sup (Submodule.fg_span_singleton w), ?_⟩, ?_, ?_, ⟨w, ?_, ?_⟩, ?_⟩
  · rw [eq_top_iff]
    intro z _
    rw [dec z]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))))
    have : z.1 - (z.2 * c) • x ∈ Submodule.span K (M : Set V) := by
      rw [hM.1.1.span_eq_top]; trivial
    have := Submodule.mem_map_of_mem (f := LinearMap.inl K V K) this
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨m, hm, rfl⟩
    exact Submodule.mem_sup_left ⟨m, hm, rfl⟩
  · ext z
    rw [locDual_mem_dualAt]
    simp only [mL', mem_locR hc]
    exact key z
  · rw [mL']
    refine ⟨by simpa using πA, ?_⟩
    simpa using smul_mem_loc hc M c cA x xL
  · exact locBasic_le_locS _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  · simp [extForm_apply, w, πs, π0]
  · intro v
    rw [mL']; simp
end Local
end GlobalTheory.Mass.MaxGenus
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_isometry_of_unimodular_lattices_at_place : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → h.Nondegenerate → ∀ (L L' : Submodule (𝓞 K) V), Submodule.IsLattice K L → Submodule.IsLattice K L' → ∀ P : Ideal (𝓞 K), P.IsMaximal → IsUnimodularAt h P L → IsUnimodularAt h P L' → ∃ g ∈ isom h, gmap g (loc (K := K) P L) = loc (K := K) P L' := by
  first | exact @GlobalTheory.Mass.UnimodLoc.exists_isom_of_isUnimodularAt | exact GlobalTheory.Mass.UnimodLoc.exists_isom_of_isUnimodularAt | (intros; apply GlobalTheory.Mass.UnimodLoc.exists_isom_of_isUnimodularAt <;> assumption)
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory IsDedekindDomain
open scoped ENNReal Classical
namespace GlobalTheory.Mass.MaxGenus
section Local
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem sameGenus [FiniteDimensional K V] {h : V →ₗ⋆[K] V →ₗ[K] K} (hK : IsCMUnram K) (hs : h.IsSymm)
    (hn : h.Nondegenerate) {M N : Submodule (𝓞 K) V} (hM : IsMaxLat h M) (hN : IsMaxLat h N) :
    SameGenus h M N := by
  intro P hP
  have par : P ∈ badP h M ↔ P ∈ badP h N :=
    (GlobalTheory.T.maximalHermitianLattice_badPrimes_iff_gramDet K V h hK hs hn M hM _ (Module.finBasis K V) P hP).trans
      (GlobalTheory.T.maximalHermitianLattice_badPrimes_iff_gramDet K V h hK hs hn N hN _ (Module.finBasis K V) P hP).symm
  by_cases hb : P ∈ badP h M
  swap
  · exact GlobalTheory.T.exists_isometry_of_unimodular_lattices_at_place K V h hK hs hn M N hM.1.1 hN.1.1 P hP (by_contra fun a => hb ⟨hP, a⟩)
      (by_contra fun a => hb (par.2 ⟨hP, a⟩))
  let p : HeightOneSpectrum (𝓞 K) := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP
    (RingOfIntegers.not_isField K)⟩
  obtain ⟨hc, -, -, x, -, ⟨a, ea, a1, a2⟩, -⟩ := (GlobalTheory.T.maximalHermitianLattice_local_structure_discriminant K V h hK hs hn M hM).2.2.2 _ hb
  have πv : p.valuation K (h x x) = WithZero.exp (-1 : ℤ) := ea ▸ val_unif (p := p) a1 a2
  have π0 : h x x ≠ 0 := fun z => WithZero.exp_ne_zero (by rw [← πv, z, map_zero])
  have πs := LocWitt.symm' hs x x
  obtain ⟨L, L1, L2, L3, ⟨w, L4, L5⟩, L6⟩ := exists_ext hK hs hn hM (p := p) hb πs πv
  obtain ⟨L', N1, N2, N3, N4, N6⟩ := exists_ext hK hs hn hN (p := p) (par.1 hb) πs πv
  have s' := extForm_symm hs πs
  have n' := extForm_nondeg hn π0
  obtain ⟨g, g1, g2⟩ := GlobalTheory.T.exists_isometry_of_unimodular_lattices_at_place K (V × K) _ hK s' n' L L' L1 N1 P hP L2 N2
  rw [mem_iff_of_gmap] at g2
  obtain ⟨k, k1, k2, k3⟩ := LocWitt.main K (V × K) _ hK s' n' L' N1 P hP hc N2 (g (0, 1))
    ((g2 _).2 L3) (0, 1) N3 (g1 _ _) ⟨g w, (g2 _).2 L4, (g1 _ _).trans L5⟩ N4
  rw [mem_iff_of_gmap] at k2
  obtain ⟨f, f1, f2⟩ := restrict π0 ((isom _).mul_mem k1 g1) k3
  refine ⟨f, f1, mem_iff_of_gmap.2 fun v => ?_⟩
  exact ((N6 _).symm.trans (by rw [← f2]; exact (k2 _).trans (g2 _))).trans (L6 v)
end Local
end GlobalTheory.Mass.MaxGenus
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory IsDedekindDomain
open scoped ENNReal Classical
namespace GlobalTheory.Mass.MaxGenus
theorem main : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → PD h → ∀ M N : Submodule (𝓞 K) V, IsMaxLat h M → (N ∈ genus h M ↔ IsMaxLat h N) := by
  intro K V _ _ _ _ _ _ _ _ h hK hs hpd M N hM
  have hn : h.Nondegenerate := by
    obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    have : ∀ x, h x x = 0 → x = 0 := fun x e => by
      by_contra a
      have := hpd τ x a
      simp [e] at this
    exact ⟨fun x hx => this x (hx x), fun x hx => this x (hx x)⟩
  refine ⟨fun hN => ?_, fun hN => ⟨hN.1.1, sameGenus hK hs hn hM hN⟩⟩
  have dM := (GlobalTheory.T.hermitianLatticeDiscriminantOrder_ne_zero_unimodular K V h hK hs hn M hM.1).2.2.2.1
  obtain ⟨N1, N2⟩ := dM N hN
  obtain ⟨N', m', le⟩ := (GlobalTheory.T.exists_maximal_integralHermitianLattice_orthonormal_maximal K V h hK hs hn).1 N N1
  have N3 := (dM N' ⟨m'.1.1, sameGenus hK hs hn hM m'⟩).2
  have dN := GlobalTheory.T.hermitianLatticeDiscriminantOrder_ne_zero_unimodular K V h hK hs hn N N1
  have e := (dN.2.2.1 N' m'.1 le).2
  rw [N3, ← N2] at e
  have i1 : idxN N' N = 1 := by
    have := mul_left_cancel₀ dN.1 ((mul_one _).trans e)
    exact (Nat.pow_eq_one.1 this.symm).resolve_right (by norm_num)
  have : N' ≤ N := fun x hx => AddSubgroup.relIndex_eq_one.1 i1 hx
  rw [le_antisymm le this]
  exact m'
end GlobalTheory.Mass.MaxGenus
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.mem_genus_iff_maximalIntegralHermitianLattice : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → PD h → ∀ M N : Submodule (𝓞 K) V, IsMaxLat h M → (N ∈ genus h M ↔ IsMaxLat h N) := by
  first | exact @GlobalTheory.Mass.MaxGenus.main | exact GlobalTheory.Mass.MaxGenus.main | (intros; apply GlobalTheory.Mass.MaxGenus.main <;> assumption)
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.CyclicDisc
theorem main : MaxMass → ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → PD h → 1 ≤ Module.finrank K V → ∀ (V' : Type) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V'] (h' : V' →ₗ⋆[K] V' →ₗ[K] K), h'.IsSymm → ∀ I : Submodule (𝓞 K) V', IsOrthoLattice h' I (Module.finrank K V) → ∀ T : ℕ, T.Prime → (∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) → ∀ L : Submodule (𝓞 K) V, IsIntLat h L → Nonempty ((↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)})) → mass h L = mass h' I * (((T : ℝ) ^ Module.finrank K V - 1) / ((T : ℝ) - 1)) ^ fDeg K := by
  intro hMM K V _ _ _ _ _ _ _ _ h hK hs hp hn V' _ _ _ _ _ h' hs' I hI T hT hsp L hL hLq
  have hnd := nondeg_of_pd h hp
  have hp' := pd_of_ortho hK h' I _ hI
  have hnd' := nondeg_of_pd h' hp'
  obtain ⟨⟨s, hcard, hsP, hcop, hprod⟩, hgen⟩ := GlobalTheory.T.cyclicDiscriminant_lattices_form_one_genus K V h hK hs hnd T hT hsp
  have hT0 : (T : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hT.ne_zero
  have hP0 : (∏ P ∈ s, P) ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at hprod
    exact hT0 hprod
  obtain ⟨o1, o2⟩ := GlobalTheory.T.exists_unimodular_overlattice_cyclic_split_discriminant K V h hK hs hnd _ hP0 hcop
  rw [hprod] at o1 o2
  have hex : ∀ N ∈ genus h L, ∃! M, Over h (∏ P ∈ s, P) N M := fun N hN =>
    o1 N ((hgen L N hL hLq).1 hN).1 ((hgen L N hL hLq).1 hN).2
  obtain ⟨M0, hM0, -⟩ := o1 L hL hLq
  obtain ⟨-, m2, -⟩ := GlobalTheory.T.exists_maximal_integralHermitianLattice_orthonormal_maximal K V h hK hs hnd
  obtain ⟨-, m2', m3'⟩ := GlobalTheory.T.exists_maximal_integralHermitianLattice_orthonormal_maximal K V' h' hK hs' hnd'
  obtain ⟨c, hc⟩ := hMM K hK _ hn
  obtain ⟨iL, iU, iR⟩ := m3' I _ hI
  have e0 : mass h M0 = mass h' I := by
    rw [hc V h hs hp rfl M0 (m2 M0 hM0.1 hM0.2.1).1, (m2 M0 hM0.1 hM0.2.1).2.2,
      hc V' h' hs' hp' iR I (m2' I iL iU).1, (m2' I iL iU).2.2]
  obtain ⟨b1, b2, b3, b4, -⟩ := GlobalTheory.T.hermitianGenusMass_eq_orbitStabilizerMass K V h hK hs hp L hL.1
  obtain ⟨a1, a2, a3, -, -⟩ := GlobalTheory.T.hermitianGenusMass_eq_orbitStabilizerMass K V h hK hs hp M0 hM0.1
  have hmaps : Set.MapsTo (up h (∏ P ∈ s, P)) (genus h L) (genus h M0) := by
    intro N hN
    obtain ⟨M, hM, -⟩ := hex N hN
    rw [up_eq h _ N M (hex N hN) hM]
    exact (GlobalTheory.T.mem_genus_iff_maximalIntegralHermitianLattice K V h hK hs hp M0 M (m2 M0 hM0.1 hM0.2.1).1).2 (m2 M hM.1 hM.2.1).1
  have hfib := GlobalTheory.T.orbitStabilizerMass_eq_weightedSum_fibres (isom h) _ _ (genus h L) (genus h M0) (up h (∏ P ∈ s, P))
    (up_smul h _) b3 a3 hmaps (fun y hy => b4 y hy.1)
  set B : ℕ := (∑ i ∈ Finset.range (Module.finrank K V), T ^ i) ^ s.card with hB
  have hconst : ∀ M ∈ genus h M0,
      ((((genus h L) ∩ (up h (∏ P ∈ s, P)) ⁻¹' {M}).encard : ℕ∞) : ℝ≥0∞) = (B : ℝ≥0∞) := by
    intro M hM
    have hU : IsUnimodular h M :=
      (((final_genusBasic (𝓞 K) K V h hs star_mem_range).2.2 M0 M hM0.1.fg hM.1.fg hM.2).1).1 hM0.2.1
    have hset : (genus h L) ∩ (up h (∏ P ∈ s, P)) ⁻¹' {M} = {N : Submodule (𝓞 K) V | N ≤ M ∧
        Nonempty ((↥M ⧸ N.comap M.subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ ∏ P ∈ s, P))} := by
      ext N
      constructor
      · rintro ⟨hN, hNM⟩
        obtain ⟨M1, hM1, -⟩ := hex N hN
        have : M1 = M := (up_eq h _ N M1 (hex N hN) hM1).symm.trans hNM
        subst this
        exact hM1.2.2
      · rintro ⟨h1, h2⟩
        have hN : N ∈ genus h L := (hgen L N hL hLq).2 (o2 M N hM.1 hU h1 h2)
        exact ⟨hN, up_eq h _ N M (hex N hN) ⟨hM.1, hU, h1, h2⟩⟩
    rw [hset, GlobalTheory.T.card_sublattices_quotient_prod_degree_one_primes K V M hM.1 T s hT hsP]
    exact ENat.toENNReal_coe _
  obtain ⟨p1, p2, -⟩ := GlobalTheory.T.orbitWeightedStabilizerSum_mono_subadditive (isom h) (Submodule (𝓞 K) V)
  have hsum : orbMass (isom h) (genus h L) = (B : ℝ≥0∞) * orbMass (isom h) (genus h M0) := by
    rw [hfib, ← p2]
    exact le_antisymm (p1 _ _ _ _ subset_rfl fun x hx => (hconst x hx).le)
      (p1 _ _ _ _ subset_rfl fun x hx => (hconst x hx).ge)
  rw [← b1, ← a1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_eq_ofReal_iff b2.le (by positivity)] at hsum
  have hT1 : (T : ℝ) ≠ 1 := by exact_mod_cast hT.one_lt.ne'
  rw [hsum, e0, hB, hcard, mul_comm, ← geom_sum_eq hT1]
  push_cast
  rfl
end GlobalTheory.Mass.CyclicDisc
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
theorem solution : MaxMass → ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → PD h → 1 ≤ Module.finrank K V → ∀ (V' : Type) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V'] (h' : V' →ₗ⋆[K] V' →ₗ[K] K), h'.IsSymm → ∀ I : Submodule (𝓞 K) V', IsOrthoLattice h' I (Module.finrank K V) → ∀ T : ℕ, T.Prime → (∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2) → ∀ L : Submodule (𝓞 K) V, IsIntLat h L → Nonempty ((↥(dual h L) ⧸ L.comap (dual h L).subtype) ≃ₗ[𝓞 K] (𝓞 K ⧸ Ideal.span {(T : 𝓞 K)})) → mass h L = mass h' I * (((T : ℝ) ^ Module.finrank K V - 1) / ((T : ℝ) - 1)) ^ fDeg K := by
  first | exact @GlobalTheory.Mass.CyclicDisc.main | exact GlobalTheory.Mass.CyclicDisc.main | (intros; apply GlobalTheory.Mass.CyclicDisc.main <;> assumption)
