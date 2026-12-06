-- Prove2me | solution 1 for GlobalTheory.T.exists_subspaceReps_sum_orbitMass_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:07:11.450575+00:00
-- url     : https://prove2.me/submissions/b03dffe5-7dda-4c4a-a827-41d9185da267

import Mathlib
import Definitions.hex_ef.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassLatticesOrbitsSubspacesSharpExponent
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_dd.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassLatticesOrbitsSubspacesSharpExponentStatement
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Theorems.hex_41.hex_8e.Thm_Formalism_HermitianLatticesTheory_locBasic_conj_eq
import Theorems.hex_f9.hex_55.Thm_Formalism_HermitianLatticesTheory_locBasic_le_locS
import Theorems.hex_f6.hex_e5.Thm_Formalism_HermitianLatticesTheory_locBasic_sigma_spec
import Theorems.hex_d9.hex_de.Thm_Formalism_HermitianLatticesTheory_locDual_mem_dualAt
import Theorems.hex_ca.hex_99.Thm_Formalism_L2_Pj_unramBridge_holds
import Theorems.hex_c9.hex_1f.Thm_GlobalTheory_GenusSelfDual_exists_inv_one_add
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_GenusSelfDual_exists_sub_mem_locOrder
import Theorems.hex_48.hex_c8.Thm_GlobalTheory_GenusSelfDual_finite_not_isUnit_one_add_smul
import Theorems.hex_0d.hex_90.Thm_GlobalTheory_LeastExponentCompare_conj_iff
import Theorems.hex_31.hex_05.Thm_GlobalTheory_LocalIsomAt_exists_unitary_congr_pi
import Theorems.hex_ec.hex_b0.Thm_GlobalTheory_LocalIsomAt_infinite_norm_one
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_91.hex_ce.Thm_GlobalTheory_Mass_FewOrbits_nondeg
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
import Theorems.hex_9d.hex_dc.Thm_GlobalTheory_Mass_SpaceMass_PD_of_ortho
import Theorems.hex_8f.hex_77.Thm_GlobalTheory_Mass_SpaceMass_mem_genus_self
import Theorems.hex_44.hex_09.Thm_GlobalTheory_Mass_SpaceMass_nondeg_of_PD
import Theorems.hex_04.hex_3b.Thm_GlobalTheory_Mass_TotalMass_count_sets
import Theorems.hex_f5.hex_2c.Thm_GlobalTheory_Mass_TotalMass_real_eq
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_Mass_UnimodLoc_exists_basis
import Theorems.hex_13.hex_d8.Thm_GlobalTheory_Mass_UnimodLoc_exists_factor
import Theorems.hex_8c.hex_43.Thm_GlobalTheory_Mass_UnimodLoc_form_eq
import Theorems.hex_52.hex_41.Thm_GlobalTheory_Mass_UnimodLoc_mem_dualAt
import Theorems.hex_21.hex_5d.Thm_GlobalTheory_Mass_UnimodLoc_mem_locR_iff
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_MaxLatStruct_main
import Theorems.hex_32.hex_82.Thm_GlobalTheory_Published_herm_col
import Theorems.hex_99.hex_a1.Thm_GlobalTheory_SelfDualGenus_cc_mem_semiLoc
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_SelfDualGenus_herm_eq_dotProduct
import Theorems.hex_25.hex_7b.Thm_GlobalTheory_SelfDualGenus_herm_mulVec
import Theorems.hex_8a.hex_28.Thm_GlobalTheory_SelfDualGenus_locConj_locConj
import Theorems.hex_c1.hex_23.Thm_GlobalTheory_SelfDualGenus_locConj_locEmb
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_SelfDualGenus_locEmb_mem_locOrder_iff
import Theorems.hex_67.hex_3b.Thm_GlobalTheory_T_definite_hermitian_isometric_of_same_bad_primes
import Theorems.hex_66.hex_20.Thm_GlobalTheory_T_encard_sublattices_of_index_le
import Theorems.hex_e9.hex_dc.Thm_GlobalTheory_T_exists_maximal_integralHermitianLattice_orthonormal_maximal
import Theorems.hex_20.hex_c7.Thm_GlobalTheory_T_hermitianGenusMass_eq_orbitStabilizerMass
import Theorems.hex_0f.hex_02.Thm_GlobalTheory_T_hermitianLatticeDiscriminantOrder_ne_zero_unimodular
import Theorems.hex_d7.hex_2e.Thm_GlobalTheory_T_maximalHermitianLattice_badPrimes_iff_gramDet
import Theorems.hex_af.hex_e5.Thm_GlobalTheory_T_maximalHermitianLattice_local_structure_discriminant
import Theorems.hex_e7.hex_a8.Thm_GlobalTheory_T_maximalLatticeLocalFactorProduct_pos_and_le
import Theorems.hex_9e.hex_f8.Thm_GlobalTheory_T_orbitStabilizerMass_eq_weightedSum_fibres
import Theorems.hex_e7.hex_55.Thm_GlobalTheory_T_orbitWeightedStabilizerSum_mono_subadditive
import Theorems.hex_e0.hex_1f.Thm_GlobalTheory_T_witt_extension_totally_definite_hermitian
import Theorems.hex_5f.hex_cb.Thm_P2M_GlobalTheory_Mass_LocWitt_symm__0e7d45bf81cc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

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
noncomputable section
namespace GlobalTheory.Mass.TotalMass
theorem space_mass (hMM : MaxMass) (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K)
    (hK : IsCMUnram K) (hs : h.IsSymm) (hp : PD h) (hj : 1 ≤ Module.finrank K V)
    (V' : Type) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] [Module (𝓞 K) V']
    [IsScalarTower (𝓞 K) K V'] (h' : V' →ₗ⋆[K] V' →ₗ[K] K) (hs' : h'.IsSymm) (I : Submodule (𝓞 K) V')
    (hI : IsOrthoLattice h' I (Module.finrank K V)) (M₀ : Submodule (𝓞 K) V) (hM₀ : IsMaxLat h M₀)
    (n i : ℕ) (hi0 : i ≠ 0) (hnn : n = discN h M₀ * i ^ 2) :
    orbMass (isom h) (latsDisc (R := 𝓞 K) h n) ≤
      ENNReal.ofReal ((i : ℝ) ^ ((Module.finrank K V : ℝ) + Real.logb 2 (Module.finrank ℚ K)) *
        (mass h' I * (discN h M₀ : ℝ) ^ ((Module.finrank K V : ℝ) / 2))) := by
  have hnd := SpaceMass.nondeg_of_PD h hp
  have hp' := SpaceMass.PD_of_ortho h' hK I _ hI
  have hnd' := SpaceMass.nondeg_of_PD h' hp'
  obtain ⟨hex, -, -⟩ := GlobalTheory.T.exists_maximal_integralHermitianLattice_orthonormal_maximal K V h hK hs hnd
  obtain ⟨c, hc⟩ := hMM K hK _ hj
  obtain ⟨-, hu', ho'⟩ := GlobalTheory.T.exists_maximal_integralHermitianLattice_orthonormal_maximal K V' h' hK hs' hnd'
  obtain ⟨hIl, hIu, hIr⟩ := ho' I _ hI
  obtain ⟨hImax, -, hIlam⟩ := hu' I hIl hIu
  have hcI : mass h' I = c := by rw [hc V' h' hs' hp' hIr I hImax, hIlam, mul_one]
  have hcpos : 0 < c := hcI ▸ (GlobalTheory.T.hermitianGenusMass_eq_orbitStabilizerMass K V' h' hK hs' hp' I hIl).2.1
  have hdisc := GlobalTheory.T.hermitianLatticeDiscriminantOrder_ne_zero_unimodular K V h hK hs hnd
  obtain ⟨hmass, hmpos, hYst, hfin, -⟩ := GlobalTheory.T.hermitianGenusMass_eq_orbitStabilizerMass K V h hK hs hp M₀ hM₀.1.1
  have hn'0 := (hdisc M₀ hM₀.1).1
  set n' := discN h M₀ with hn'
  have hm₀ : mass h M₀ ≤ c * (n' : ℝ) ^ ((Module.finrank K V : ℝ) / 2) := by
    rw [hc V h hs hp rfl M₀ hM₀]
    exact mul_le_mul_of_nonneg_left (GlobalTheory.T.maximalLatticeLocalFactorProduct_pos_and_le K V h hK hs hnd hj M₀ hM₀).2 hcpos.le
  have hDst : Stable (isom h) (latsDisc (R := 𝓞 K) h n) := by
    intro g M hM
    have h1 := (GlobalTheory.T.hermitianGenusMass_eq_orbitStabilizerMass K V h hK hs hp M hM.1.1).2.2.1 g M (SpaceMass.mem_genus_self h M hM.1.1)
    have h2 := (hdisc M hM.1).2.2.2.1 _ h1
    exact ⟨h2.1, h2.2.trans hM.2⟩
  let X : Set (Submodule (𝓞 K) V × Submodule (𝓞 K) V) :=
    {p | p.1 ∈ latsDisc (R := 𝓞 K) h n ∧ p.2 ∈ genus h M₀ ∧ p.1 ≤ p.2}
  have hXst : Stable (isom h) X := by
    rintro g p ⟨h1, h2, h3⟩
    exact ⟨hDst g _ h1, hYst g _ h2, Submodule.map_mono h3⟩
  have f1 := GlobalTheory.T.orbitStabilizerMass_eq_weightedSum_fibres (isom h) _ _ X (latsDisc (R := 𝓞 K) h n) Prod.fst (fun _ _ => rfl) hXst hDst
    (fun p hp => hp.1) (fun y hy => hfin y hy.1.1)
  have f2 := GlobalTheory.T.orbitStabilizerMass_eq_weightedSum_fibres (isom h) _ _ X (genus h M₀) Prod.snd (fun _ _ => rfl) hXst hYst
    (fun p hp => hp.2.1) (fun y hy => hfin y hy.1)
  obtain ⟨mono, hconst, -⟩ := GlobalTheory.T.orbitWeightedStabilizerSum_mono_subadditive (isom h) (Submodule (𝓞 K) V)
  have s1 : orbMass (isom h) (latsDisc (R := 𝓞 K) h n) ≤ orbMass (isom h) X := by
    rw [f1]
    refine mono _ _ _ _ subset_rfl fun M hM => ?_
    obtain ⟨M', hM', hle⟩ := hex M hM.1
    have hne : (X ∩ Prod.fst ⁻¹' {M}).Nonempty :=
      ⟨(M, M'), ⟨hM, (GlobalTheory.T.mem_genus_iff_maximalIntegralHermitianLattice K V h hK hs hp M₀ M' hM₀).2 hM', hle⟩, rfl⟩
    have := Set.one_le_encard_iff_nonempty.2 hne
    exact_mod_cast this
  have s2 : orbMass (isom h) X ≤ ENNReal.ofReal ((i : ℝ) ^ ((Module.finrank K V : ℝ) +
      Real.logb 2 (Module.finrank ℚ K))) * orbMass (isom h) (genus h M₀) := by
    rw [f2, ← hconst]
    refine mono _ _ _ _ subset_rfl fun M' hM' => ?_
    refine le_trans ?_ (GlobalTheory.T.encard_sublattices_of_index_le K V h hK hs hnd M' hM'.1 i (Nat.one_le_iff_ne_zero.2 hi0))
    have hM'' := (hdisc M₀ hM₀.1).2.2.2.1 M' hM'
    have : (X ∩ Prod.snd ⁻¹' {M'}).encard ≤
        {N : Submodule (𝓞 K) V | N ≤ M' ∧ idxN M' N = i}.encard := by
      refine Set.encard_le_encard_of_injOn (f := Prod.fst) ?_ ?_
      · rintro ⟨N, N'⟩ ⟨⟨h1, -, h3⟩, h4⟩
        obtain rfl : N' = M' := h4
        refine ⟨h3, ?_⟩
        have h5 := ((hdisc N h1.1).2.2.1 N' hM''.1 h3).2
        rw [h1.2, hM''.2, hnn] at h5
        have h6 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn'0) h5
        exact ((Nat.pow_left_injective (by norm_num)) h6).symm
      · rintro ⟨N, N'⟩ ⟨-, h4⟩ ⟨P, P'⟩ ⟨-, h5⟩ h6
        obtain rfl : N' = M' := h4
        obtain rfl : P' = N' := h5
        obtain rfl : N = P := h6
        rfl
    exact_mod_cast this
  refine s1.trans (s2.trans ?_)
  rw [← hmass, ← ENNReal.ofReal_mul (by positivity), hcI]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm₀ (by positivity))
end GlobalTheory.Mass.TotalMass
end
end
section
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
noncomputable section
namespace GlobalTheory.Mass.TotalMass
theorem main : MaxMass → ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → PD h → (∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] (k : W →ₗ⋆[K] W →ₗ[K] K), k.IsSymm → PD k → (∃ L : Submodule (𝓞 K) W, Submodule.IsLattice K L ∧ IsUnimodular k L) → ∃ I : Submodule (𝓞 K) W, IsOrthoLattice k I (Module.finrank K W)) → ∀ j : ℕ, 1 ≤ j → ∀ (V₁ : Type) [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁] (h₁ : V₁ →ₗ⋆[K] V₁ →ₗ[K] K) (I₁ : Submodule (𝓞 K) V₁), h₁.IsSymm → IsOrthoLattice h₁ I₁ j → ∀ de : ℕ, 1 ≤ de → ∃ s : Finset (Submodule K V), (∀ U ∈ s, Module.finrank K U = j) ∧ (∀ U : Submodule K V, Module.finrank K U = j → (latsDisc (R := 𝓞 K) (hRes h U) (de ^ 2)).Nonempty → ∃ U₀ ∈ s, ∃ g : isom h, g • U₀ = U) ∧ ∑ U ∈ s, orbMass (isom (hRes h U)) (latsDisc (R := 𝓞 K) (hRes h U) (de ^ 2)) ≤ ENNReal.ofReal (mass h₁ I₁ * (de : ℝ) ^ j * (de : ℝ) ^ (2 + Real.logb 2 (fDeg K))) := by
  intro hMM K V _ _ _ _ _ _ _ _ h hK hs hp hL j hj V₁ _ _ _ _ _ h₁ I₁ hs₁ hI₁ de hde
  obtain ⟨witt, res⟩ := GlobalTheory.T.witt_extension_totally_definite_hermitian K V h hK hs hp
  choose! T hT1 hT2 using count_sets K
  have hc : 0 < mass h₁ I₁ := by
    have hp' := SpaceMass.PD_of_ortho h₁ hK I₁ _ hI₁
    obtain ⟨-, -, ho'⟩ := GlobalTheory.T.exists_maximal_integralHermitianLattice_orthonormal_maximal K V₁ h₁ hK hs₁ (SpaceMass.nondeg_of_PD h₁ hp')
    exact (GlobalTheory.T.hermitianGenusMass_eq_orbitStabilizerMass K V₁ h₁ hK hs₁ hp' I₁ (ho' I₁ _ hI₁).1).2.1
  set L : ℝ := Real.logb 2 (Module.finrank ℚ K) with hLdef
  have hLf : L = 1 + Real.logb 2 (fDeg K) := by
    have := hK.1
    have e : Module.finrank ℚ K = 2 * fDeg K := by
      rw [IsTotallyComplex.finrank, fDeg, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
    have hf : (fDeg K : ℝ) ≠ 0 := by
      have := Module.finrank_pos (R := ℚ) (M := K)
      have : fDeg K ≠ 0 := by omega
      exact_mod_cast this
    rw [hLdef, e]
    push_cast
    rw [Real.logb_mul (by norm_num) hf, Real.logb_self_eq_one (by norm_num)]
  let Q : ℕ × Finset (Ideal (𝓞 K)) → Submodule K V → Prop := fun p U => Module.finrank K U = j ∧
    ∃ M : Submodule (𝓞 K) U, IsMaxLat (hRes h U) M ∧ badP (hRes h U) M = p.2 ∧
      discN (hRes h U) M = p.1 ^ 2 ∧ p.1 ∣ de
  let f : ℕ × Finset (Ideal (𝓞 K)) → Submodule K V := fun I => if hI : ∃ U, Q I U then hI.choose else ⊥
  have hf : ∀ I, (∃ U, Q I U) → Q I (f I) := fun I hI => by
    simp only [f, dif_pos hI]
    exact hI.choose_spec
  let A : Finset (ℕ × Finset (Ideal (𝓞 K))) :=
    ((Finset.Icc 1 de).sigma T).map ⟨fun x => (x.1, x.2), by
      rintro ⟨a, b⟩ ⟨c, d⟩ e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl⟩
  refine ⟨(A.filter fun I => ∃ U, Q I U).image f, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hU
    exact (hf I (Finset.mem_filter.1 hI).2).1
  · rintro U hU ⟨N, hN, hNn⟩
    obtain ⟨-, hsU, hpU, -⟩ := res U
    have hnU := FewOrbits.nondeg _ hpU
    obtain ⟨M, hM, hNM⟩ := (GlobalTheory.T.exists_maximal_integralHermitianLattice_orthonormal_maximal K U (hRes h U) hK hsU hnU).1 N hN
    obtain ⟨hbf, hdisc, -, hloc⟩ := GlobalTheory.MaxLatStruct.main K U (hRes h U) hK hsU hnU M hM
    obtain ⟨hi0, hd⟩ := (GlobalTheory.Mass.DiscOrder.main K U (hRes h U) hK hsU hnU N hN).2.2.1 M hM.1 hNM
    set S := hbf.toFinset with hS
    set d := ∏ P ∈ S, qIn P with hdd
    have hgood : ∀ P ∈ S, P.IsMaximal ∧ 2 ≤ qIn P ∧ Ideal.absNorm P = qIn P ^ 2 := fun P hP =>
      have hP' := hbf.mem_toFinset.1 hP
      ⟨hP'.1, (hloc P hP').2.1, (hloc P hP').2.2.1⟩
    have hnorm : discN (hRes h U) M = d ^ 2 := by
      rw [hdisc, finprod_mem_eq_finite_toFinset_prod _ hbf, hdd, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun P hP => (hgood P hP).2.2
    have hdvd : d ∣ de := by
      rw [hNn, hnorm] at hd
      exact (Nat.pow_dvd_pow_iff two_ne_zero).1 (Dvd.intro _ hd.symm)
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hde
    have hQ : ∃ U, Q (d, S) U := ⟨U, hU, M, hM, by simp [hS], hnorm, hdvd⟩
    have hIS : (d, S) ∈ A.filter fun I => ∃ U, Q I U := by
      refine Finset.mem_filter.2 ⟨Finset.mem_map.2 ⟨⟨d, S⟩, Finset.mem_sigma.2
        ⟨Finset.mem_Icc.2 ⟨hd1, Nat.le_of_dvd hde hdvd⟩, hT2 d hd1 S hgood rfl⟩, rfl⟩, hQ⟩
    obtain ⟨hU0, M0, hM0, hI0, -⟩ := hf _ hQ
    refine ⟨f (d, S), Finset.mem_image_of_mem f hIS, ?_⟩
    generalize f (d, S) = U0 at hU0 M0 hM0 hI0
    obtain ⟨-, hsU0, hpU0, -⟩ := res U0
    have hbad : badP (hRes h U0) M0 = badP (hRes h U) M := by
      rw [hI0]; simp [hS]
    obtain ⟨e, he⟩ := GlobalTheory.T.definite_hermitian_isometric_of_same_bad_primes K U0 (hRes h U0) hK hsU0 hpU0 hL U (hRes h U) hsU hpU
      (hU0.trans hU.symm) M0 M hM0 hM hbad
    obtain ⟨g, hg, hge⟩ := witt U0 U e he
    refine ⟨⟨g, hg⟩, ?_⟩
    change gmap g U0 = U
    ext x
    simp only [gmap, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := hge ⟨y, hy⟩
      simp only at this
      change g y ∈ U
      rw [this]
      exact (e _).2
    · intro hx
      refine ⟨(e.symm ⟨x, hx⟩ : U0), (e.symm ⟨x, hx⟩).2, ?_⟩
      change g _ = x
      rw [hge]
      simp
  · set B : ℝ := mass h₁ I₁ * (de : ℝ) ^ j * (de : ℝ) ^ L with hB
    have hB0 : 0 ≤ B := by positivity
    have key : ∀ p ∈ A.filter fun I => ∃ U, Q I U,
        orbMass (isom (hRes h (f p))) (latsDisc (R := 𝓞 K) (hRes h (f p)) (de ^ 2)) ≤
          ENNReal.ofReal (B / (p.1 : ℝ) ^ L) := by
      intro p hp'
      obtain ⟨hU0, M0, hM0, -, hd, i, hi⟩ := hf _ (Finset.mem_filter.1 hp').2
      generalize f p = U0 at hU0 M0 hM0 hd
      obtain ⟨-, hsU0, hpU0, -⟩ := res U0
      have hi0 : i ≠ 0 := by rintro rfl; omega
      have hd0 : p.1 ≠ 0 := by intro h0; rw [h0] at hi; omega
      have := space_mass hMM K U0 (hRes h U0) hK hsU0 hpU0 (hU0 ▸ hj) V₁ h₁ hs₁ I₁ (hU0 ▸ hI₁) M0 hM0
        (de ^ 2) i hi0 (by rw [hd, hi]; ring)
      rw [hd, hU0, real_eq _ _ _ _ _ hd0 hi0, ← hi] at this
      exact this
    calc _ ≤ ∑ p ∈ A.filter fun I => ∃ U, Q I U,
          orbMass (isom (hRes h (f p))) (latsDisc (R := 𝓞 K) (hRes h (f p)) (de ^ 2)) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => zero_le)
      _ ≤ ∑ p ∈ A.filter fun I => ∃ U, Q I U, ENNReal.ofReal (B / (p.1 : ℝ) ^ L) := Finset.sum_le_sum key
      _ ≤ ∑ p ∈ A, ENNReal.ofReal (B / (p.1 : ℝ) ^ L) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ENNReal.ofReal (∑ p ∈ A, B / (p.1 : ℝ) ^ L) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_map, Finset.sum_sigma]
          calc _ ≤ ∑ _d ∈ Finset.Icc 1 de, B := by
                refine Finset.sum_le_sum fun d hd => ?_
                have hd1 := (Finset.mem_Icc.1 hd).1
                have hpos : (0 : ℝ) < (d : ℝ) ^ L := by
                  have : (0 : ℝ) < d := by exact_mod_cast hd1
                  positivity
                change ∑ _S ∈ T d, B / (d : ℝ) ^ L ≤ B
                rw [Finset.sum_const, nsmul_eq_mul]
                calc _ ≤ (d : ℝ) ^ L * (B / (d : ℝ) ^ L) :=
                      mul_le_mul_of_nonneg_right (hT1 d hd1) (by positivity)
                  _ = B := by field_simp
            _ = _ := by
                have : (0 : ℝ) < de := by exact_mod_cast hde
                rw [show 2 + Real.logb 2 (fDeg K) = 1 + L by rw [hLf]; ring, Real.rpow_add this,
                  Real.rpow_one, hB]
                simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
                ring
end GlobalTheory.Mass.TotalMass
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
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
theorem solution : MaxMass → ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K), IsCMUnram K → h.IsSymm → PD h → (∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] (k : W →ₗ⋆[K] W →ₗ[K] K), k.IsSymm → PD k → (∃ L : Submodule (𝓞 K) W, Submodule.IsLattice K L ∧ IsUnimodular k L) → ∃ I : Submodule (𝓞 K) W, IsOrthoLattice k I (Module.finrank K W)) → ∀ j : ℕ, 1 ≤ j → ∀ (V₁ : Type) [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁] (h₁ : V₁ →ₗ⋆[K] V₁ →ₗ[K] K) (I₁ : Submodule (𝓞 K) V₁), h₁.IsSymm → IsOrthoLattice h₁ I₁ j → ∀ de : ℕ, 1 ≤ de → ∃ s : Finset (Submodule K V), (∀ U ∈ s, Module.finrank K U = j) ∧ (∀ U : Submodule K V, Module.finrank K U = j → (latsDisc (R := 𝓞 K) (hRes h U) (de ^ 2)).Nonempty → ∃ U₀ ∈ s, ∃ g : isom h, g • U₀ = U) ∧ ∑ U ∈ s, orbMass (isom (hRes h U)) (latsDisc (R := 𝓞 K) (hRes h U) (de ^ 2)) ≤ ENNReal.ofReal (mass h₁ I₁ * (de : ℝ) ^ j * (de : ℝ) ^ (2 + Real.logb 2 (fDeg K))) := by
  first | exact @GlobalTheory.Mass.TotalMass.main | exact GlobalTheory.Mass.TotalMass.main | (intros; apply GlobalTheory.Mass.TotalMass.main <;> assumption)
