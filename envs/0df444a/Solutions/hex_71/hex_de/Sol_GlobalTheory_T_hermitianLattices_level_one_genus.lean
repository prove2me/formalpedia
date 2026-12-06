-- Prove2me | solution 1 for GlobalTheory.T.hermitianLattices_level_one_genus
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:00:45.32937+00:00
-- url     : https://prove2.me/submissions/53f1c2a4-0305-4271-b06b-05667b72e075

import Mathlib
import Definitions.hex_4d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticesLevelOneGenus
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticesLevelOneGenusStatement
import Theorems.hex_99.hex_80.Thm_Formalism_MainNotions_Gaps_LG_fm_card_residue
import Theorems.hex_1a.hex_78.Thm_Formalism_MainNotions_Gaps_LG_sc_core
import Theorems.hex_ba.hex_48.Thm_Formalism_UG_P_tjcosets_hmax
import Theorems.hex_e2.hex_8e.Thm_Formalism_UG_P_tjcosets_mem_max
import Theorems.hex_9a.hex_6a.Thm_Formalism_UG_P_tjcosets_ne_zero
import Theorems.hex_7b.hex_73.Thm_GlobalTheory_DualFrames_exists_mulVec
import Theorems.hex_3a.hex_14.Thm_GlobalTheory_DualFrames_hform_eq_dot
import Theorems.hex_0d.hex_e5.Thm_GlobalTheory_St_G_CyclicQuot_coprime_sub
import Theorems.hex_12.hex_09.Thm_GlobalTheory_St_G_CyclicQuot_match_of_coprime
import Theorems.hex_57.hex_4b.Thm_GlobalTheory_St_G_IdxLower_nsmul_mem_loc
import Theorems.hex_56.hex_07.Thm_GlobalTheory_St_G_IdxLower_nsmul_mem_of_dual
import Theorems.hex_66.hex_f8.Thm_GlobalTheory_St_G_LevelConj_bidual
import Theorems.hex_b6.hex_57.Thm_GlobalTheory_St_G_LevelConj_cmp_fg
import Theorems.hex_6d.hex_eb.Thm_GlobalTheory_St_G_LevelConj_cmp_nsmul
import Theorems.hex_2a.hex_8e.Thm_GlobalTheory_St_G_LevelConj_cmp_span
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_St_G_LevelConj_covBy_of_cyclic
import Theorems.hex_ca.hex_57.Thm_GlobalTheory_St_G_LevelConj_fst_hR
import Theorems.hex_59.hex_01.Thm_GlobalTheory_St_G_LevelConj_int_iff
import Theorems.hex_c0.hex_1b.Thm_GlobalTheory_St_G_LevelConj_mem_loc_iff
import Theorems.hex_fd.hex_b2.Thm_GlobalTheory_St_G_LevelConj_mem_one_iff
import Theorems.hex_71.hex_c9.Thm_GlobalTheory_St_G_LevelConj_pairing_nondegenerate
import Theorems.hex_36.hex_27.Thm_GlobalTheory_St_G_LevelConj_snd_hR
import Theorems.hex_b2.hex_a5.Thm_GlobalTheory_St_G_SplitPrime_exists_int
import Theorems.hex_9f.hex_24.Thm_GlobalTheory_St_G_SplitPrime_exists_two
import Theorems.hex_f3.hex_11.Thm_GlobalTheory_St_G_SplitPrime_ram_inertia_tower
import Theorems.hex_1c.hex_15.Thm_GlobalTheory_St_G_split_components
import Theorems.hex_09.hex_8d.Thm_GlobalTheory_St_G_tidx_arith
import Theorems.hex_4d.hex_47.Thm_GlobalTheory_T_adelicLattice_carry_iff_forall_place
import Theorems.hex_ee.hex_11.Thm_GlobalTheory_T_dual_lattice_local_characterization
import Theorems.hex_b9.hex_89.Thm_GlobalTheory_T_exists_GL_conj_lattice_pairs_covBy_dvr
import Theorems.hex_ea.hex_dc.Thm_GlobalTheory_T_exists_adelic_unitary_of_finite_support
import Theorems.hex_b2.hex_f1.Thm_GlobalTheory_T_exists_localUnitary_of_selfDual_at_place
import Theorems.hex_ba.hex_3d.Thm_GlobalTheory_T_isLocallySelfDual_of_hermitianLatticeOfLevel
import Theorems.hex_bd.hex_22.Thm_GlobalTheory_T_localSpanOfLatticeAtPlace_eq_for_almost_all_places
import Theorems.hex_28.hex_60.Thm_GlobalTheory_T_prod_local_relIndex_dvd_hermitian_dual
import Theorems.hex_96.hex_73.Thm_GlobalTheory_T_split_place_dual_quotient_components_iff
import Theorems.hex_b9.hex_dd.Thm_GlobalTheory_T_split_place_lattice_components
import Theorems.hex_a9.hex_0f.Thm_P2M_GlobalTheory_St_G_LevelConj_mem_cmp__0d945b242b33
import Theorems.hex_61.hex_8f.Thm_P2M_GlobalTheory_St_G_LevelConj_mem_cmp__7c193e0fe7ce
import Theorems.hex_fa.hex_e8.Thm_split_integral_local
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.LevelConj
section Split
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
  (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
variable {sp} {cm : CMData F E} {J : Matrix (Fin n) (Fin n) E}
  (hJ : IsHerm (cm.sig : E →+* E) J) (hdet : J.det ≠ 0)
  (hsig : ∀ x, sp (sigR cm.sig (v.adicCompletion F) x) = swapR _ (sp x))
  (hdiag : ∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a))
include hJ hdet hsig hdiag
theorem mem_cmp₂_iff {L : Submodule (𝓞 E) (Fin n → E)} (hL : IsLat L)
    (u : Fin n → v.adicCompletion F) :
    u ∈ cmp (p₂ sp) L ↔
      ∀ w ∈ cmp (p₁ sp) (dualL cm.sig J L), pairing sp J u w ∈ v.adicCompletionIntegers F := by
  have hD := (GlobalTheory.T.dual_lattice_local_characterization F E cm n J hJ hdet L hL).2.1 v
  constructor
  · intro hu w hw
    obtain ⟨z, hz, rfl⟩ := (mem_cmp₂ hdiag _ _).1 hu
    obtain ⟨x, hx, rfl⟩ := (mem_cmp₁ hdiag _ _).1 hw
    rw [← fst_hR hsig]
    exact ((int_iff hdiag _).1 ((hD x).1 hx z hz)).1
  · intro hu
    refine bidual _ (pairing_nondegenerate sp hdet) _
      (cmp_fg (fun t ht => ((int_iff hdiag t).1 ht).2) hL) (cmp_span hL) u fun w hw => ?_
    rw [mem_one_iff]
    refine hu w ((mem_cmp₁ hdiag _ _).2 ⟨fun b => sp.symm (w b, 0), ?_, ?_⟩)
    · refine (hD _).2 fun z hz => (int_iff hdiag _).2 ⟨?_, ?_⟩
      · rw [fst_hR hsig, ← mem_one_iff]
        have := hw _ ((mem_cmp₂ hdiag _ _).2 ⟨z, hz, rfl⟩)
        simpa [p₁] using this
      · rw [snd_hR hJ hsig]
        have : (fun b => p₂ sp (sp.symm (w b, 0))) = 0 := by funext b; simp [p₂]
        rw [this, map_zero, LinearMap.zero_apply]
        exact zero_mem _
    · funext b; simp [p₁]
end Split
end GlobalTheory.St.G.LevelConj
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.St.G.SplitPrime
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem liesOver_span_of_natCast_mem_flag_measures {K : Type} [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (Q : Ideal (𝓞 K)) [hQ : Q.IsPrime] (h : (p : 𝓞 K) ∈ Q) : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hmax := span_natPrime_isMaximal p hp
  constructor
  refine hmax.eq_of_le (Ideal.comap_ne_top _ hQ.ne_top) ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  show algebraMap ℤ (𝓞 K) (p : ℤ) ∈ Q
  simpa using h
end GlobalTheory.St.G.SplitPrime
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem ncard_places_dvd_eq_ncard_primesOver (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard =
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rw [← Set.ncard_image_of_injective _ (fun a b h => HeightOneSpectrum.ext h)]
  congr 1
  ext Q
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.isPrime, liesOver_span_of_natCast_mem_flag_measures p hp v.asIdeal hv⟩
  · rintro ⟨hQ, hl⟩
    have hne : Q ≠ ⊥ := by
      rintro rfl
      have h1 := hl.over
      rw [Ideal.under_bot] at h1
      exact (by simpa [Ideal.span_singleton_eq_bot] using hpz.ne_zero : Ideal.span {(p : ℤ)} ≠ ⊥) h1
    refine ⟨⟨Q, hQ, hne⟩, ?_, rfl⟩
    have h2 : ((p : ℤ)) ∈ Q.under ℤ := hl.over ▸ Ideal.subset_span rfl
    simpa [Ideal.mem_comap] using h2
end GlobalTheory.St.G.SplitPrime
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem sum_ramificationIdx_mul_inertiaDeg_primesOver (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    haveI := span_natPrime_isMaximal p hp
    ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
      Module.finrank ℚ K := by
  have := span_natPrime_isMaximal p hp
  rw [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]
end GlobalTheory.St.G.SplitPrime
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem ncard_base (p : ℕ) (hp : p.Prime) (hs : SplitsIn E p) :
    {v : HeightOneSpectrum (𝓞 F) | (p : 𝓞 F) ∈ v.asIdeal}.ncard = Module.finrank ℚ F := by
  have := span_natPrime_isMaximal p hp
  rw [ncard_places_dvd_eq_ncard_primesOver F p hp, ← sum_ramificationIdx_mul_inertiaDeg_primesOver F p hp, Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Fintype.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have hq1 : q.1.IsPrime := q.2.1
  have hq2 : q.1.LiesOver (Ideal.span {(p : ℤ)}) := q.2.2
  have hpne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have hqmax : q.1.IsMaximal := hq1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hpne q.1)
  have hpq : (p : 𝓞 F) ∈ q.1 := by
    have h1 : ((p : ℤ)) ∈ q.1.under ℤ := hq2.over ▸ Ideal.subset_span rfl
    simpa [Ideal.mem_comap] using h1
  obtain ⟨w, hwm, hw⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) q.1
  have hwp : w.IsPrime := hwm.isPrime
  obtain ⟨⟨he, hf⟩, -⟩ := ram_inertia_tower (E := E) p hp hs q.1 hpq w
  rw [he, hf]
end GlobalTheory.St.G.SplitPrime
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem nonempty_splitCore (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x = x → ∃ a, algebraMap F E a = x) (h2 : Module.finrank F E = 2)
    (v : HeightOneSpectrum (𝓞 F)) (w w' : v.asIdeal.primesOver (𝓞 E)) (hne : w ≠ w') :
    Nonempty (SplitCore σ v) := by
  have hw1 : w.1.IsPrime := w.2.1
  have hl : w.1.LiesOver v.asIdeal := w.2.2
  have hw1' : w'.1.IsPrime := w'.2.1
  have hl' : w'.1.LiesOver v.asIdeal := w'.2.2
  have hwmax : w.1.IsMaximal := hw1.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot w.1)
  have hnle : ¬ w.1 ≤ w'.1 := fun hle => hne (Subtype.ext (hwmax.eq_of_le hw1'.ne_top hle))
  obtain ⟨a, haw, haw'⟩ := SetLike.not_le_iff_exists.mp hnle
  have hsa : IsIntegral ℤ (σ (a : E)) := (RingOfIntegers.isIntegral_coe a).map (σ.restrictScalars ℤ)
  let sa : 𝓞 E := ⟨σ a, hsa⟩
  have hsa' : (sa : E) = σ a := rfl
  have hfixed : ∀ y : 𝓞 E, σ (y : E) = y → ∃ b : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) b = y :=
    fun y hy => exists_int y (hfix _ hy)
  obtain ⟨t, ht⟩ := hfixed (a + sa) (by simp [hsa', hσ, add_comm])
  obtain ⟨N, hN⟩ := hfixed (a * sa) (by simp [hsa', hσ, mul_comm])
  have hmem : ∀ (P : Ideal (𝓞 E)), P.LiesOver v.asIdeal → ∀ b : 𝓞 F,
      b ∈ v.asIdeal → algebraMap (𝓞 F) (𝓞 E) b ∈ P := by
    intro P hP b hb
    have h1 : b ∈ P.under (𝓞 F) := hP.over ▸ hb
    exact h1
  have hmem' : ∀ b : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) b ∈ w.1 → b ∈ v.asIdeal := by
    intro b hb
    have h1 : b ∈ w.1.under (𝓞 F) := hb
    exact hl.over ▸ h1
  have hNv : N ∈ v.asIdeal := hmem' N (by rw [hN]; exact w.1.mul_mem_right _ haw)
  refine sc_core σ hσ hfix h2 v a t N ?_ ?_ hNv ?_
  · show ((algebraMap (𝓞 F) (𝓞 E) t : 𝓞 E) : E) = _
    rw [ht]
    rfl
  · show ((algebraMap (𝓞 F) (𝓞 E) N : 𝓞 E) : E) = _
    rw [hN]
    rfl
  · intro htv
    have h1 : a + sa ∈ w'.1 := ht ▸ hmem w'.1 hl' t htv
    have h2' : a * sa ∈ w'.1 := hN ▸ hmem w'.1 hl' N hNv
    rcases hw1'.mem_or_mem h2' with h | h
    · exact haw' h
    · exact haw' (by simpa using w'.1.sub_mem h1 h)
end GlobalTheory.St.G.SplitPrime
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem maximalIdeal_adicCompletionIntegers_eq_span_of_valued (K : Type) [Field K] [NumberField K] (p : ℕ) (v : HeightOneSpectrum (𝓞 K))
    (hval : Valued.v ((p : ℕ) : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) = Ideal.span {(p : v.adicCompletionIntegers K)} := by
  have hu : IsUnifV K v ((p : ℕ) : v.adicCompletion K) := hval
  have hne := Formalism.UG.P.tjcosets_ne_zero v _ hu
  have hpc : ((p : v.adicCompletionIntegers K) : v.adicCompletion K) = ((p : ℕ) : v.adicCompletion K) := by
    simp
  have hpm : (p : v.adicCompletionIntegers K) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    refine (Formalism.UG.P.tjcosets_mem_max v _).mpr ?_
    rw [hpc, hval, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  ext x
  constructor
  · intro hx
    have h0 : IsLocalRing.residue _ x = 0 := (IsLocalRing.residue_eq_zero_iff x).mpr hx
    have hm := (Formalism.UG.P.tjcosets_hmax v _ hu x).mpr h0
    refine Ideal.mem_span_singleton'.mpr ⟨⟨_, hm⟩, ?_⟩
    apply Subtype.ext
    show (((p : ℕ) : v.adicCompletion K)⁻¹ * (x : v.adicCompletion K)) *
      ((p : v.adicCompletionIntegers K) : v.adicCompletion K) = x
    rw [hpc]
    field_simp
  · intro hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact Ideal.mul_mem_left _ a hpm
end GlobalTheory.St.G.SplitPrime
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem natCast_not_mem_sq_of_ramificationIdx_eq_one (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∈ v.asIdeal) (he : v.asIdeal.ramificationIdx ℤ = 1) :
    (p : 𝓞 K) ∉ v.asIdeal ^ 2 := by
  intro h2
  have := liesOver_span_of_natCast_mem_flag_measures p hp v.asIdeal hv
  have hpne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (R := ℤ) (p := Ideal.span {(p : ℤ)}) (q := v.asIdeal) hpne] at he
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) ≤ v.asIdeal ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    simpa using h2
  unfold Ideal.ramificationIdx' at he
  by_cases hb : BddAbove {n | Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) ≤ v.asIdeal ^ n}
  · have h3 := le_csSup hb (show 2 ∈ {n | Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) ≤ v.asIdeal ^ n} from hmap)
    omega
  · rw [Nat.sSup_of_not_bddAbove hb] at he
    exact zero_ne_one he
end GlobalTheory.St.G.SplitPrime
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem eq_one_of_pos_of_sum_eq_card {ι : Type} [Fintype ι] (f : ι → ℕ) (hpos : ∀ i, 0 < f i)
    (hs : ∑ i, f i = Fintype.card ι) (i : ι) : f i = 1 := by
  by_contra h
  have hlt : ∑ j, 1 < ∑ j, f j :=
    Finset.sum_lt_sum (fun j _ => hpos j) ⟨i, Finset.mem_univ _, by have := hpos i; omega⟩
  simp [hs] at hlt
end GlobalTheory.St.G.SplitPrime
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem ramificationIdx_inertiaDeg_eq_one_of_ncard_eq_finrank (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (hs : {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard = Module.finrank ℚ K)
    (Q : Ideal (𝓞 K)) [hQ : Q.IsPrime] (h : (p : 𝓞 K) ∈ Q) :
    Q.ramificationIdx ℤ = 1 ∧ Q.inertiaDeg ℤ = 1 := by
  have := span_natPrime_isMaximal p hp
  have := liesOver_span_of_natCast_mem_flag_measures p hp Q h
  have key := eq_one_of_pos_of_sum_eq_card (fun q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ)
    (fun q => by
      have := q.2.1
      exact Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _))
    (by rw [sum_ramificationIdx_mul_inertiaDeg_primesOver K p hp, ← hs, ncard_places_dvd_eq_ncard_primesOver K p hp, Set.ncard_eq_toFinset_card', Set.toFinset_card]) ⟨Q, hQ, inferInstance⟩
  exact mul_eq_one.mp key
end GlobalTheory.St.G.SplitPrime
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem val_lemma_7 (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∈ v.asIdeal) (hnot : (p : 𝓞 K) ∉ v.asIdeal ^ 2) :
    Valued.v ((p : ℕ) : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
  have hc : ((p : ℕ) : v.adicCompletion K) = (((p : ℕ) : K) : v.adicCompletion K) := by
    first
      | exact (map_natCast (algebraMap K (v.adicCompletion K)) p).symm
      | norm_cast
      | rfl
  rw [hc, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ← map_natCast (algebraMap (𝓞 K) K) p,
    HeightOneSpectrum.valuation_of_algebraMap]
  have h0 : v.intValuation (p : 𝓞 K) ≠ 0 := v.intValuation_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have h1 := (v.intValuation_le_pow_iff_mem (p : 𝓞 K) 1).mpr (by simpa using hv)
  have h2 : ¬ v.intValuation (p : 𝓞 K) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) :=
    fun h => hnot ((v.intValuation_le_pow_iff_mem _ 2).mp h)
  rw [← WithZero.exp_log h0] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  congr 1
  push_cast at h1 h2
  omega
end GlobalTheory.St.G.SplitPrime
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem split_place : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (p : ℕ), p.Prime → SplitsIn E p → ({v : HeightOneSpectrum (𝓞 F) | (p : 𝓞 F) ∈ v.asIdeal}.ncard = Module.finrank ℚ F) ∧ ∀ (v : HeightOneSpectrum (𝓞 F)), (p : 𝓞 F) ∈ v.asIdeal → Nat.card (kv F v) = p ∧ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) = Ideal.span {(p : v.adicCompletionIntegers F)} ∧ ∃ sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F, (∀ x, sp (sigR cm.sig (v.adicCompletion F) x) = swapR _ (sp x)) ∧ ∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a) := by
  intro F E _ _ _ _ _ _ cm p hp hs
  have hσ : ∀ x, cm.sig (cm.sig x) = x := fun x => star_star x
  have hfix : ∀ x, cm.sig x = x → ∃ a, algebraMap F E a = x := fun x hx => (cm.fixed x).mp hx
  have hF := ncard_base (F := F) (E := E) p hp hs
  refine ⟨hF, fun v hv => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨-, hf⟩ := ramificationIdx_inertiaDeg_eq_one_of_ncard_eq_finrank F p hp hF v.asIdeal hv
    have := span_natPrime_isMaximal p hp
    have := v.isMaximal
    have hlo := liesOver_span_of_natCast_mem_flag_measures p hp v.asIdeal hv
    rw [Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}) v.asIdeal] at hf
    letI := Ideal.Quotient.field (Ideal.span {(p : ℤ)})
    have : Module.Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 F ⧸ v.asIdeal) := Module.finite_of_finrank_eq_succ hf
    let e := LinearEquiv.ofFinrankEq (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 F ⧸ v.asIdeal)
      (by rw [Module.finrank_self, hf])
    unfold kv
    rw [fm_card_residue v, ← Nat.card_congr e.toEquiv,
      Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  · obtain ⟨he, -⟩ := ramificationIdx_inertiaDeg_eq_one_of_ncard_eq_finrank F p hp hF v.asIdeal hv
    exact maximalIdeal_adicCompletionIntegers_eq_span_of_valued F p v (val_lemma_7 F p hp v hv (natCast_not_mem_sq_of_ramificationIdx_eq_one F p hp v hv he))
  · obtain ⟨w, w', hne⟩ := exists_two (F := F) (E := E) cm.deg2 p hp hs v hv
    obtain ⟨s⟩ := nonempty_splitCore cm.sig hσ hfix cm.deg2 v w w' hne
    exact ⟨s.φ, s.sig, s.alg⟩
end GlobalTheory.St.G.SplitPrime
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.St.G.CyclicQuot
theorem cyclic_of_components {A K ι : Type} [CommRing A] [CommRing K] (sp : A ≃+* K × K) (O : Subring A)
    (e : A) (he : e ∈ O) (hsp : sp e = (1, 0)) (M D : Submodule O (ι → A)) (T : ℕ) (hT : T.Prime)
    (hTD : ∀ y ∈ D, (T : ℤ) • y ∈ M)
    (y₁ : ι → A) (hy₁ : y₁ ∈ D) (h₁ : ¬ ∃ z ∈ M, ∀ b, (sp (z b)).1 = (sp (y₁ b)).1)
    (y₂ : ι → A) (hy₂ : y₂ ∈ D) (h₂ : ¬ ∃ z ∈ M, ∀ b, (sp (z b)).2 = (sp (y₂ b)).2)
    (hidx : M.toAddSubgroup.relIndex D.toAddSubgroup = T ^ 2) :
    ∃ d ∈ D, ∀ x ∈ D, ∃ a ∈ O, x - a • d ∈ M := by
  classical
  let eO : O := ⟨e, he⟩
  let d : ι → A := eO • y₁ + (1 - eO) • y₂
  have hd : d ∈ D := D.add_mem (D.smul_mem _ hy₁) (D.smul_mem _ hy₂)
  have hdb : ∀ b, sp (d b) = ((sp (y₁ b)).1, (sp (y₂ b)).2) := by
    intro b
    have : d b = e * y₁ b + (1 - e) * y₂ b := rfl
    rw [this, map_add, map_mul, map_mul, map_sub, map_one, hsp]
    ext <;> simp
  let a : Fin T × Fin T → O := fun ij => ((ij.1 : ℕ) : O) * eO + ((ij.2 : ℕ) : O) * (1 - eO)
  have ha : ∀ ij, sp (a ij : A) = (((ij.1 : ℕ) : K), ((ij.2 : ℕ) : K)) := by
    intro ij
    have : (a ij : A) = ((ij.1 : ℕ) : A) * e + ((ij.2 : ℕ) : A) * (1 - e) := by
      simp [a, eO]
    rw [this, map_add, map_mul, map_mul, map_sub, map_one, hsp, map_natCast, map_natCast]
    ext <;> simp
  let φ : Fin T × Fin T → D.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf D.toAddSubgroup :=
    fun ij => QuotientAddGroup.mk ⟨a ij • d, D.smul_mem _ hd⟩
  have hcard : Nat.card (D.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf D.toAddSubgroup) = T ^ 2 := hidx
  have hfin : Finite (D.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf D.toAddSubgroup) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hT.ne_zero)
  have hinj : Function.Injective φ := by
    intro s t hst
    have hm : -(a s • d) + a t • d ∈ M := QuotientAddGroup.eq.mp hst
    have hc : ∀ b, sp ((-(a s • d) + a t • d) b) =
        ((((t.1 : ℕ) : K) - ((s.1 : ℕ) : K)) * (sp (y₁ b)).1,
          (((t.2 : ℕ) : K) - ((s.2 : ℕ) : K)) * (sp (y₂ b)).2) := by
      intro b
      have : (-(a s • d) + a t • d) b = -((a s : A) * d b) + (a t : A) * d b := rfl
      rw [this, map_add, map_neg, map_mul, map_mul, ha, ha, hdb]
      ext <;> simp <;> ring
    by_contra hne
    by_cases h1 : t.1 = s.1
    · have h2 : t.2 ≠ s.2 := fun h2 => hne (Prod.ext h1.symm h2.symm)
      refine h₂ (match_of_coprime ((RingHom.snd K K).comp sp.toRingHom) M.toAddSubgroup T _
        (coprime_sub hT _ _ h2) y₂ _ (hTD _ hy₂) hm fun b => ?_)
      have := congrArg Prod.snd (hc b)
      push_cast
      exact this
    · refine h₁ (match_of_coprime ((RingHom.fst K K).comp sp.toRingHom) M.toAddSubgroup T _
        (coprime_sub hT _ _ h1) y₁ _ (hTD _ hy₁) hm fun b => ?_)
      have := congrArg Prod.fst (hc b)
      push_cast
      exact this
  have hbij : Function.Bijective φ := hinj.bijective_of_nat_card_le (by rw [hcard]; simp [sq])
  refine ⟨d, hd, fun x hx => ?_⟩
  obtain ⟨s, hs⟩ := hbij.2 (QuotientAddGroup.mk ⟨x, hx⟩)
  have hm : -(a s • d) + x ∈ M := QuotientAddGroup.eq.mp hs
  refine ⟨a s, (a s).2, ?_⟩
  rw [sub_eq_neg_add]
  exact hm
end GlobalTheory.St.G.CyclicQuot
end
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.St.G.CyclicQuot
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem exists_idem [StarRing E] (cm : CMData F E) (v : HeightOneSpectrum (𝓞 F))
    (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
    (h1 : ∀ x, sp (sigR cm.sig (v.adicCompletion F) x) = swapR _ (sp x))
    (h2 : ∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a)) :
    ∃ e ∈ intV E v, sp e = (1, 0) := by
  have hH : IsHerm (cm.sig : E →+* E) (1 : Matrix (Fin 1) (Fin 1) E) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    simp [cT]
  let L : Submodule (𝓞 E) (Fin 1 → E) := Submodule.span (𝓞 E) {fun _ => 1}
  have hL : ∀ x ∈ L, ∀ b, x b ∈ intOE E := by
    intro x hx b
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨c, by simp [Algebra.smul_def]⟩
  have hloc : ∀ y ∈ loc v L, ∀ b, y b ∈ intV E v := by
    intro y hy b
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      exact Subring.subset_closure (Or.inl ⟨⟨x b, hL x hx b⟩, rfl⟩)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact mul_mem c.2 hx
  have hone : (fun _ => 1 : Fin 1 → E ⊗[F] v.adicCompletion F) ∈ loc v L :=
    Submodule.subset_span ⟨fun _ => 1, Submodule.subset_span rfl, by funext i; simp⟩
  have hmem := ((GlobalTheory.T.split_place_lattice_components F E cm 1 1 hH (by simp) v sp h1 h2).1 L (fun _ => sp.symm (1, 0))).mpr
    ⟨⟨_, hone, fun b => by simp⟩, ⟨0, zero_mem _, fun b => by simp⟩⟩
  exact ⟨sp.symm (1, 0), hloc _ hmem 0, by simp⟩
end GlobalTheory.St.G.CyclicQuot
end
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.St.G.CyclicQuot
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem smul_mem_loc {n : ℕ} (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (T : ℕ)
    (L : Submodule (𝓞 E) (Fin n → E)) (h : ∀ y ∈ dualSet (σ : E →+* E) J L, (T : E) • y ∈ L)
    (v : HeightOneSpectrum (𝓞 F)) : ∀ y ∈ loc v (dualL σ J L), (T : ℤ) • y ∈ loc v L := by
  have h0 : ∀ x ∈ dualL σ J L, (T : ℤ) • x ∈ L := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      have := h x hx
      rwa [Nat.cast_smul_eq_nsmul, ← natCast_zsmul] at this
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact L.smul_mem c hx
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    refine Submodule.subset_span ⟨_, h0 x hx, ?_⟩
    funext i
    simp only [Pi.smul_apply, map_zsmul]
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx
end GlobalTheory.St.G.CyclicQuot
end
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.St.G.CyclicQuot
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem local_dual_cyclic : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), T.Prime → SplitsIn E T → Module.finrank ℚ E = 2 * f → TLat cm.sig J T f L → ∀ (v : HeightOneSpectrum (𝓞 F)), (T : 𝓞 F) ∈ v.asIdeal → ∀ (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F), (∀ x, sp (sigR cm.sig (v.adicCompletion F) x) = swapR _ (sp x)) → (∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a)) → ((∀ y ∈ loc v (dualL cm.sig J L), ∃ z ∈ loc v L, ∀ b, (sp (z b)).1 = (sp (y b)).1) ↔ (∀ y ∈ loc v (dualL cm.sig J L), ∃ z ∈ loc v L, ∀ b, (sp (z b)).2 = (sp (y b)).2)) → (loc v L).toAddSubgroup.relIndex (loc v (dualL cm.sig J L)).toAddSubgroup = T ^ 2 → ∃ d ∈ loc v (dualL cm.sig J L), ∀ x ∈ loc v (dualL cm.sig J L), ∃ a ∈ intV E v, x - a • d ∈ loc v L := by
  intro F E _ _ _ _ _ _ cm n J hJ hdet T f L hT _ _ hL v hv sp h1 h2 hiff hidx
  obtain ⟨e, he, hsp⟩ := exists_idem cm v sp h1 h2
  obtain ⟨x, hx, hxn⟩ := hL.2.2.2.2 v hv
  have crit := (GlobalTheory.T.split_place_lattice_components F E cm n J hJ hdet v sp h1 h2).1 L x
  have n1 : ¬ ∀ y ∈ loc v (dualL cm.sig J L), ∃ z ∈ loc v L, ∀ b, (sp (z b)).1 = (sp (y b)).1 :=
    fun h => hxn (crit.mpr ⟨h x hx, hiff.mp h x hx⟩)
  have n2 : ¬ ∀ y ∈ loc v (dualL cm.sig J L), ∃ z ∈ loc v L, ∀ b, (sp (z b)).2 = (sp (y b)).2 :=
    fun h => n1 (hiff.mpr h)
  obtain ⟨y₁, hy₁⟩ := not_forall.mp n1
  obtain ⟨y₂, hy₂⟩ := not_forall.mp n2
  obtain ⟨hy₁, h₁⟩ := Classical.not_imp.mp hy₁
  obtain ⟨hy₂, h₂⟩ := Classical.not_imp.mp hy₂
  exact cyclic_of_components sp (intV E v) e he hsp _ _ T hT
    (smul_mem_loc cm.sig J T L hL.2.2.1 v) y₁ hy₁ h₁ y₂ hy₂ h₂ hidx
end GlobalTheory.St.G.CyclicQuot
end
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.local_hermitian_dual_quotient_cyclic_split_place : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), T.Prime → SplitsIn E T → Module.finrank ℚ E = 2 * f → TLat cm.sig J T f L → ∀ (v : HeightOneSpectrum (𝓞 F)), (T : 𝓞 F) ∈ v.asIdeal → ∀ (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F), (∀ x, sp (sigR cm.sig (v.adicCompletion F) x) = swapR _ (sp x)) → (∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a)) → ((∀ y ∈ loc v (dualL cm.sig J L), ∃ z ∈ loc v L, ∀ b, (sp (z b)).1 = (sp (y b)).1) ↔ (∀ y ∈ loc v (dualL cm.sig J L), ∃ z ∈ loc v L, ∀ b, (sp (z b)).2 = (sp (y b)).2)) → (loc v L).toAddSubgroup.relIndex (loc v (dualL cm.sig J L)).toAddSubgroup = T ^ 2 → ∃ d ∈ loc v (dualL cm.sig J L), ∀ x ∈ loc v (dualL cm.sig J L), ∃ a ∈ intV E v, x - a • d ∈ loc v L := by
  first | exact @GlobalTheory.St.G.CyclicQuot.local_dual_cyclic | exact GlobalTheory.St.G.CyclicQuot.local_dual_cyclic | (intros; apply GlobalTheory.St.G.CyclicQuot.local_dual_cyclic <;> assumption)
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.IdxLower
theorem prime_le_relIndex {G : Type*} [AddCommGroup G] (H K : AddSubgroup G) (T : ℕ) (hT : T.Prime)
    (h0 : H.relIndex K ≠ 0) (hk : ∃ k ∈ K, k ∉ H) (hkill : ∀ k ∈ K, T • k ∈ H) :
    T ≤ H.relIndex K := by
  classical
  obtain ⟨k, hkK, hkH⟩ := hk
  have hq0 : (((⟨k, hkK⟩ : K) : K ⧸ H.addSubgroupOf K)) ≠ 0 := by
    intro h
    apply hkH
    have := (QuotientAddGroup.eq_zero_iff _).1 h
    simpa [AddSubgroup.mem_addSubgroupOf] using this
  have hqT : T • (((⟨k, hkK⟩ : K) : K ⧸ H.addSubgroupOf K)) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    simpa using hkill k hkK
  have hord : addOrderOf (((⟨k, hkK⟩ : K) : K ⧸ H.addSubgroupOf K)) = T := by
    rcases hT.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero hqT) with h | h
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h) hq0
    · exact h
  have hdvd : T ∣ H.relIndex K := by
    rw [← hord, AddSubgroup.relIndex, AddSubgroup.index_eq_card]
    exact addOrderOf_dvd_natCard _
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
end GlobalTheory.St.G.IdxLower
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.IdxLower
theorem sq_le_relIndex {G : Type*} [AddCommGroup G] (A B C : AddSubgroup G) (T : ℕ) (hT : T.Prime)
    (h0 : A.relIndex B ≠ 0) (hAC : A ⊓ B ≤ C) (hCB : C ≤ B) (h1 : ∃ k ∈ B, k ∉ C)
    (h2 : ∃ k ∈ C, k ∉ A) (hkill : ∀ k ∈ B, T • k ∈ A) :
    T ^ 2 ≤ A.relIndex B := by
  have hmid : (A ⊓ B).relIndex C = A.relIndex C := by
    rw [← AddSubgroup.inf_relIndex_right (A ⊓ B) C, ← AddSubgroup.inf_relIndex_right A C,
      inf_assoc, inf_eq_right.2 hCB]
  have hAB : A.relIndex B = A.relIndex C * C.relIndex B := by
    rw [← AddSubgroup.inf_relIndex_right A B, ← AddSubgroup.relIndex_mul_relIndex _ _ _ hAC hCB, hmid]
  have hAC0 : A.relIndex C ≠ 0 := by
    intro h; apply h0; rw [hAB, h, zero_mul]
  have hCB0 : C.relIndex B ≠ 0 := by
    intro h; apply h0; rw [hAB, h, mul_zero]
  have hle1 : T ≤ A.relIndex C := prime_le_relIndex A C T hT hAC0 h2 (fun k hk => hkill k (hCB hk))
  have hle2 : T ≤ C.relIndex B := prime_le_relIndex C B T hT hCB0 h1
    (fun k hk => hAC (AddSubgroup.mem_inf.2 ⟨hkill k hk, B.nsmul_mem hk T⟩))
  rw [hAB, sq]
  exact Nat.mul_le_mul hle1 hle2
end GlobalTheory.St.G.IdxLower
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.IdxLower
theorem sq_le_local_index : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), T.Prime → SplitsIn E T → Module.finrank ℚ E = 2 * f → TLat cm.sig J T f L → ∀ (v : HeightOneSpectrum (𝓞 F)), (T : 𝓞 F) ∈ v.asIdeal → ∀ (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F), (∀ x, sp (sigR cm.sig (v.adicCompletion F) x) = swapR _ (sp x)) → (∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a)) → ((∀ y ∈ loc v (dualL cm.sig J L), ∃ z ∈ loc v L, ∀ b, (sp (z b)).1 = (sp (y b)).1) ↔ (∀ y ∈ loc v (dualL cm.sig J L), ∃ z ∈ loc v L, ∀ b, (sp (z b)).2 = (sp (y b)).2)) → (loc v L).toAddSubgroup.relIndex (loc v (dualL cm.sig J L)).toAddSubgroup ≠ 0 → T ^ 2 ≤ (loc v L).toAddSubgroup.relIndex (loc v (dualL cm.sig J L)).toAddSubgroup := by
  intro F E _ _ _ _ _ _ cm n J hJ hdet T f L hT hsplit hrank hTL v hv sp hsp h1 hiff h0
  classical
  obtain ⟨_, _, hkillT, _, hnt⟩ := hTL
  have hkill : ∀ k ∈ (loc v (dualL cm.sig J L)).toAddSubgroup, T • k ∈ (loc v L).toAddSubgroup :=
    fun k hk => nsmul_mem_loc v L (dualL cm.sig J L) T (nsmul_mem_of_dual cm.sig J L T hkillT) k hk
  obtain ⟨x, hxB, hxA⟩ := hnt v hv
  have hsc := split_components F E cm n J hJ hdet v sp hsp h1
  have hnot1 : ¬ (∀ y ∈ loc v (dualL cm.sig J L), ∃ z ∈ loc v L, ∀ b, (sp (z b)).1 = (sp (y b)).1) := by
    intro hP1
    exact hxA ((hsc.1 L x).2 ⟨hP1 x hxB, hiff.1 hP1 x hxB⟩)
  have hnot2 : ¬ (∀ y ∈ loc v (dualL cm.sig J L), ∃ z ∈ loc v L, ∀ b, (sp (z b)).2 = (sp (y b)).2) :=
    fun hP2 => hnot1 (hiff.2 hP2)
  push Not at hnot1 hnot2
  obtain ⟨y1, hy1B, hy1⟩ := hnot1
  obtain ⟨y2, hy2B, hy2⟩ := hnot2
  have heV : sp.symm (0, 1) ∈ intV E v := by
    have hI := (split_integral_local F E v sp h1 (sp.symm (0, 1))).2
    rw [RingEquiv.apply_symm_apply] at hI
    exact hI ⟨zero_mem _, one_mem _⟩
  have hcomp : ∀ b, sp (((⟨sp.symm (0, 1), heV⟩ : intV E v) • y2) b) = (0, (sp (y2 b)).2) := by
    intro b
    show sp (sp.symm (0, 1) * y2 b) = _
    rw [map_mul, RingEquiv.apply_symm_apply]
    ext <;> simp
  let C : AddSubgroup (Fin n → E ⊗[F] v.adicCompletion F) :=
    { carrier := {y | y ∈ loc v (dualL cm.sig J L) ∧ ∃ z ∈ loc v L, ∀ b, (sp (z b)).1 = (sp (y b)).1}
      add_mem' := by
        intro a c ha hc
        obtain ⟨ha, za, hza, hza'⟩ := ha
        obtain ⟨hc, zc, hzc, hzc'⟩ := hc
        refine ⟨Submodule.add_mem _ ha hc, za + zc, Submodule.add_mem _ hza hzc, fun b => ?_⟩
        simp only [Pi.add_apply, map_add, Prod.fst_add, hza', hzc']
      zero_mem' := by
        refine ⟨Submodule.zero_mem _, 0, Submodule.zero_mem _, fun b => rfl⟩
      neg_mem' := by
        intro a ha
        obtain ⟨ha, za, hza, hza'⟩ := ha
        refine ⟨Submodule.neg_mem _ ha, -za, Submodule.neg_mem _ hza, fun b => ?_⟩
        simp only [Pi.neg_apply, map_neg, Prod.fst_neg, hza'] }
  have hAC : (loc v L).toAddSubgroup ⊓ (loc v (dualL cm.sig J L)).toAddSubgroup ≤ C := by
    intro y hy
    obtain ⟨hyA, hyB⟩ := AddSubgroup.mem_inf.1 hy
    exact ⟨hyB, y, hyA, fun b => rfl⟩
  have hCB : C ≤ (loc v (dualL cm.sig J L)).toAddSubgroup := fun y hy => hy.1
  have hBC : ∃ k ∈ (loc v (dualL cm.sig J L)).toAddSubgroup, k ∉ C := by
    refine ⟨y1, hy1B, fun hC => ?_⟩
    obtain ⟨z, hz, hz'⟩ := hC.2
    obtain ⟨b, hb⟩ := hy1 z hz
    exact hb (hz' b)
  have hCA : ∃ k ∈ C, k ∉ (loc v L).toAddSubgroup := by
    refine ⟨(⟨sp.symm (0, 1), heV⟩ : intV E v) • y2,
      ⟨Submodule.smul_mem _ _ hy2B, 0, Submodule.zero_mem _, fun b => ?_⟩, fun hA => ?_⟩
    · rw [hcomp b]; simp
    · obtain ⟨b, hb⟩ := hy2 _ hA
      apply hb
      rw [hcomp b]
  exact sq_le_relIndex _ _ C T hT h0 hAC hCB hBC hCA hkill
end GlobalTheory.St.G.IdxLower
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.prime_sq_le_local_hermitian_dual_index : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), T.Prime → SplitsIn E T → Module.finrank ℚ E = 2 * f → TLat cm.sig J T f L → ∀ (v : HeightOneSpectrum (𝓞 F)), (T : 𝓞 F) ∈ v.asIdeal → ∀ (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F), (∀ x, sp (sigR cm.sig (v.adicCompletion F) x) = swapR _ (sp x)) → (∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a)) → ((∀ y ∈ loc v (dualL cm.sig J L), ∃ z ∈ loc v L, ∀ b, (sp (z b)).1 = (sp (y b)).1) ↔ (∀ y ∈ loc v (dualL cm.sig J L), ∃ z ∈ loc v L, ∀ b, (sp (z b)).2 = (sp (y b)).2)) → (loc v L).toAddSubgroup.relIndex (loc v (dualL cm.sig J L)).toAddSubgroup ≠ 0 → T ^ 2 ≤ (loc v L).toAddSubgroup.relIndex (loc v (dualL cm.sig J L)).toAddSubgroup := by
  first | exact @GlobalTheory.St.G.IdxLower.sq_le_local_index | exact GlobalTheory.St.G.IdxLower.sq_le_local_index | (intros; apply GlobalTheory.St.G.IdxLower.sq_le_local_index <;> assumption)
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G
theorem tLat_local_index : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), T.Prime → SplitsIn E T → Module.finrank ℚ E = 2 * f → TLat cm.sig J T f L → ∀ (v : HeightOneSpectrum (𝓞 F)), (T : 𝓞 F) ∈ v.asIdeal → (loc v L).toAddSubgroup.relIndex (loc v (dualL cm.sig J L)).toAddSubgroup = T ^ 2 ∧ ∃ d ∈ loc v (dualL cm.sig J L), ∀ x ∈ loc v (dualL cm.sig J L), ∃ a ∈ intV E v, x - a • d ∈ loc v L := by
  intro F E _ _ _ _ _ _ cm n J hJ hdet T f L hT hs hdeg hL v hv
  obtain ⟨hncard, hloc⟩ := GlobalTheory.St.G.SplitPrime.split_place F E cm T hT hs

  have hF : Module.finrank ℚ F = f := by
    have h := Module.finrank_mul_finrank ℚ F E
    rw [cm.deg2, hdeg] at h
    omega
  have hfin : {w : HeightOneSpectrum (𝓞 F) | (T : 𝓞 F) ∈ w.asIdeal}.Finite :=
    Set.finite_of_ncard_pos (by rw [hncard]; exact Module.finrank_pos)
  have hcard : hfin.toFinset.card = f := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, hncard, hF]

  have hlow : ∀ w ∈ hfin.toFinset,
      (loc w L).toAddSubgroup.relIndex (loc w (dualL cm.sig J L)).toAddSubgroup ≠ 0 →
      T ^ 2 ≤ (loc w L).toAddSubgroup.relIndex (loc w (dualL cm.sig J L)).toAddSubgroup := by
    intro w hw h0
    have hw' : (T : 𝓞 F) ∈ w.asIdeal := (Set.Finite.mem_toFinset hfin).mp hw
    obtain ⟨_, _, sp, hsp1, hsp2⟩ := hloc w hw'
    exact GlobalTheory.T.prime_sq_le_local_hermitian_dual_index F E cm n J hJ hdet T f L hT hs hdeg hL w hw' sp hsp1 hsp2
      (GlobalTheory.T.split_place_dual_quotient_components_iff F E cm n J hJ hdet T f L hT hs hdeg hL w hw' sp hsp1 hsp2) h0

  have hdvd := GlobalTheory.T.prod_local_relIndex_dvd_hermitian_dual F E cm n J hJ hdet T f L hT hs hdeg hL hfin.toFinset
    (fun w hw => (Set.Finite.mem_toFinset hfin).mp hw)
  rw [hL.2.2.2.1] at hdvd
  have heq := tidx_arith hfin.toFinset
    (fun w => (loc w L).toAddSubgroup.relIndex (loc w (dualL cm.sig J L)).toAddSubgroup)
    T f hT hcard hdvd hlow v ((Set.Finite.mem_toFinset hfin).mpr hv)
  refine ⟨heq, ?_⟩
  obtain ⟨_, _, sp, hsp1, hsp2⟩ := hloc v hv
  exact GlobalTheory.T.local_hermitian_dual_quotient_cyclic_split_place F E cm n J hJ hdet T f L hT hs hdeg hL v hv sp hsp1 hsp2
    (GlobalTheory.T.split_place_dual_quotient_components_iff F E cm n J hJ hdet T f L hT hs hdeg hL v hv sp hsp1 hsp2) heq
end GlobalTheory.St.G
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.hermitianLattice_level_local_dual_quotient_length_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (L : Submodule (𝓞 E) (Fin n → E)), T.Prime → SplitsIn E T → Module.finrank ℚ E = 2 * f → TLat cm.sig J T f L → ∀ (v : HeightOneSpectrum (𝓞 F)), (T : 𝓞 F) ∈ v.asIdeal → (loc v L).toAddSubgroup.relIndex (loc v (dualL cm.sig J L)).toAddSubgroup = T ^ 2 ∧ ∃ d ∈ loc v (dualL cm.sig J L), ∀ x ∈ loc v (dualL cm.sig J L), ∃ a ∈ intV E v, x - a • d ∈ loc v L := by
  first | exact @GlobalTheory.St.G.tLat_local_index | exact GlobalTheory.St.G.tLat_local_index | (intros; apply GlobalTheory.St.G.tLat_local_index <;> assumption)
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.LevelConj
section Split
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
  (sp : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
variable {sp} {cm : CMData F E} {J : Matrix (Fin n) (Fin n) E}
  (hJ : IsHerm (cm.sig : E →+* E) J) (hdet : J.det ≠ 0)
  (hsig : ∀ x, sp (sigR cm.sig (v.adicCompletion F) x) = swapR _ (sp x))
  (hdiag : ∀ a : v.adicCompletion F, sp ((1 : E) ⊗ₜ[F] a) = (a, a))
include hJ hdet hsig hdiag
theorem cmp₁_covBy {T f : ℕ} {L : Submodule (𝓞 E) (Fin n → E)} (hT : T.Prime) (hs : SplitsIn E T)
    (hf : Module.finrank ℚ E = 2 * f) (hL : TLat cm.sig J T f L) (hv : (T : 𝓞 F) ∈ v.asIdeal) :
    cmp (p₁ sp) L ⋖ cmp (p₁ sp) (dualL cm.sig J L) := by
  have hD := (GlobalTheory.T.dual_lattice_local_characterization F E cm n J hJ hdet L hL.1).2.1 v
  obtain ⟨-, d, hd, hcyc⟩ := GlobalTheory.T.hermitianLattice_level_local_dual_quotient_length_one F E cm n J hJ hdet T f L hT hs hf hL v hv
  have hmax := ((SplitPrime.split_place F E cm T hT hs).2 v hv).2.1
  have hd' := (mem_cmp₁ hdiag _ _).2 ⟨d, hd, rfl⟩
  refine covBy_of_cyclic ?_ ?_ _ ?_ hd' ?_
  · exact Submodule.span_mono (Set.image_mono fun x hx => Submodule.subset_span (hL.2.1 x hx))
  · intro hAB
    obtain ⟨x, hx, hxL⟩ := hL.2.2.2.2 v hv
    refine hxL ((mem_loc_iff hJ hdet hsig hdiag L x).2
      ⟨hAB ▸ (mem_cmp₁ hdiag _ _).2 ⟨x, hx, rfl⟩, (mem_cmp₂_iff hJ hdet hsig hdiag hL.1 _).2 ?_⟩)
    rw [← hAB]
    intro w hw
    obtain ⟨z, hz, rfl⟩ := (mem_cmp₁ hdiag _ _).1 hw
    rw [← snd_hR hJ hsig]
    exact ((int_iff hdiag _).1 ((hD x).1 hx z hz)).2
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := (mem_cmp₁ hdiag _ _).1 hw
    obtain ⟨a, ha, hxa⟩ := hcyc x hx
    refine ⟨⟨_, ((int_iff hdiag _).1 ha).1⟩, (mem_cmp₁ hdiag _ _).2 ⟨_, hxa, ?_⟩⟩
    funext b
    change p₁ sp (x b - a * d b) = p₁ sp (x b) - p₁ sp a * p₁ sp (d b)
    rw [map_sub, map_mul]
  · intro a ha
    rw [hmax, Ideal.mem_span_singleton'] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [mul_smul, Nat.cast_smul_eq_nsmul]
    refine Submodule.smul_mem _ _ (cmp_nsmul T ?_ _ hd')
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => rw [← Nat.cast_smul_eq_nsmul E]; exact hL.2.2.1 x hx
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
end Split
end GlobalTheory.St.G.LevelConj
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G
open LevelConj
theorem exists_unitary_of_TLat :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (L M : Submodule (𝓞 E) (Fin n → E)), T.Prime → SplitsIn E T → Module.finrank ℚ E = 2 * f → TLat cm.sig J T f L → TLat cm.sig J T f M → ∀ (v : HeightOneSpectrum (𝓞 F)), (T : 𝓞 F) ∈ v.asIdeal → ∃ h ∈ UPts cm.sig J (v.adicCompletion F), ∀ x, x ∈ loc v L ↔ h.1 *ᵥ x ∈ loc v M := by
  intro F E _ _ _ _ _ _ cm n J hJ hdet T f L M hT hs hf hL hM v hv
  obtain ⟨sp, hsig, hdiag⟩ := ((SplitPrime.split_place F E cm T hT hs).2 v hv).2.2
  have hint : ∀ t ∈ intV E v, p₁ sp t ∈ v.adicCompletionIntegers F :=
    fun t ht => ((int_iff hdiag t).1 ht).1
  obtain ⟨g, hA, hB⟩ := GlobalTheory.T.exists_GL_conj_lattice_pairs_covBy_dvr (v.adicCompletionIntegers F) (v.adicCompletion F) n _ _ _ _
    (cmp_fg hint (GlobalTheory.T.dual_lattice_local_characterization F E cm n J hJ hdet L hL.1).1)
    (cmp_fg hint (GlobalTheory.T.dual_lattice_local_characterization F E cm n J hJ hdet M hM.1).1) (cmp_span hL.1) (cmp_span hM.1)
    (cmp₁_covBy hJ hdet hsig hdiag hT hs hf hL hv) (cmp₁_covBy hJ hdet hsig hdiag hT hs hf hM hv)
  obtain ⟨⟨h, hh⟩, hg, -⟩ := (split_components F E cm n J hJ hdet v sp hsig hdiag).2.1 g
  have hg' : ∀ x, (fun b => p₁ sp ((h.1 *ᵥ x) b)) = g.1 *ᵥ fun b => p₁ sp (x b) := by
    intro x
    funext b
    rw [← hg]
    exact RingHom.map_mulVec (p₁ sp) h.1 x b
  have hinv : ∀ x y, hR cm.sig J (v.adicCompletion F) (h.1 *ᵥ x) (h.1 *ᵥ y) =
      hR cm.sig J (v.adicCompletion F) x y := by
    intro x y
    have h0 : cT (sigR cm.sig (v.adicCompletion F)) h.1 * J.map (inclE (F := F) (v.adicCompletion F)) * h.1 =
      J.map (inclE (F := F) (v.adicCompletion F)) := hh
    have h1 : sigR cm.sig (v.adicCompletion F) ∘ (h.1 *ᵥ x) =
        (h.1.map (sigR cm.sig (v.adicCompletion F))) *ᵥ (sigR cm.sig (v.adicCompletion F) ∘ x) := by
      funext i
      exact RingHom.map_mulVec _ h.1 x i
    rw [hR, hR, GlobalTheory.DualFrames.hform_eq_dot, GlobalTheory.DualFrames.hform_eq_dot, h1, ← vecMul_transpose,
      ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (fun N => _ ⬝ᵥ N *ᵥ y) h0
  have hp : ∀ x w, pairing sp J (fun b => p₂ sp ((h.1 *ᵥ x) b)) (g.1 *ᵥ w) =
      pairing sp J (fun b => p₂ sp (x b)) w := by
    intro x w
    have hw : w = fun b => p₁ sp (sp.symm (w b, 0)) := by funext b; simp [p₁]
    rw [hw, ← hg', ← fst_hR hsig, ← fst_hR hsig, hinv]
  refine ⟨h, hh, fun x => ?_⟩
  rw [mem_loc_iff hJ hdet hsig hdiag, mem_loc_iff hJ hdet hsig hdiag, hg', ← hA,
    mem_cmp₂_iff hJ hdet hsig hdiag hL.1, mem_cmp₂_iff hJ hdet hsig hdiag hM.1]
  refine and_congr Iff.rfl ⟨fun H w' hw' => ?_, fun H w hw => ?_⟩
  · obtain ⟨w, rfl⟩ := GlobalTheory.DualFrames.exists_mulVec g w'
    rw [hp]
    exact H w ((hB w).2 hw')
  · rw [← hp]
    exact H _ ((hB w).1 hw)
end GlobalTheory.St.G
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_localUnitary_lattices_of_level : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (L M : Submodule (𝓞 E) (Fin n → E)), T.Prime → SplitsIn E T → Module.finrank ℚ E = 2 * f → TLat cm.sig J T f L → TLat cm.sig J T f M → ∀ (v : HeightOneSpectrum (𝓞 F)), (T : 𝓞 F) ∈ v.asIdeal → ∃ h ∈ UPts cm.sig J (v.adicCompletion F), ∀ x, x ∈ loc v L ↔ h.1 *ᵥ x ∈ loc v M := by
  first | exact @GlobalTheory.St.G.exists_unitary_of_TLat | exact GlobalTheory.St.G.exists_unitary_of_TLat | (intros; apply GlobalTheory.St.G.exists_unitary_of_TLat <;> assumption)
end
section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G
theorem tlat_one_genus : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (L M : Submodule (𝓞 E) (Fin n → E)), T.Prime → SplitsIn E T → Module.finrank ℚ E = 2 * f → TLat cm.sig J T f L → TLat cm.sig J T f M → ∃ h : UPts cm.sig J (Ad F), ∀ x, (h⁻¹).1.1 *ᵥ x ∈ hat F L ↔ x ∈ hat F M := by
  intro F E _ _ _ _ _ _ cm n J hJ hdet T f L M hT hS hf hL hM
  classical
  have hLat : IsLat L := hL.1
  have hMat : IsLat M := hM.1

  have hloc : ∀ v : HeightOneSpectrum (𝓞 F), ∃ g ∈ UPts cm.sig J (v.adicCompletion F),
      ∀ x, x ∈ loc v L ↔ g.1 *ᵥ x ∈ loc v M := by
    intro v
    by_cases hv : (T : 𝓞 F) ∈ v.asIdeal
    · exact GlobalTheory.T.exists_localUnitary_lattices_of_level F E cm n J hJ hdet T f L M hT hS hf hL hM v hv
    · exact GlobalTheory.T.exists_localUnitary_of_selfDual_at_place F E cm n J hJ hdet L M hLat hMat v
        (GlobalTheory.T.isLocallySelfDual_of_hermitianLatticeOfLevel F E cm n J hJ hdet T f L hL v hv)
        (GlobalTheory.T.isLocallySelfDual_of_hermitianLatticeOfLevel F E cm n J hJ hdet T f M hM v hv)
  choose g hgU hg using hloc

  let k : ∀ v : HeightOneSpectrum (𝓞 F), GL (Fin n) (E ⊗[F] v.adicCompletion F) :=
    fun v => if loc v L = loc v M then 1 else g v
  have hkU : ∀ v, k v ∈ UPts cm.sig J (v.adicCompletion F) := by
    intro v
    by_cases hv : loc v L = loc v M
    · simp only [k, if_pos hv]; exact one_mem _
    · simp only [k, if_neg hv]; exact hgU v
  have hfin : {v | k v ≠ 1}.Finite := by
    refine (GlobalTheory.T.localSpanOfLatticeAtPlace_eq_for_almost_all_places F E n L M hLat hMat).subset ?_
    intro v hv heq
    exact hv (by simp only [k, if_pos heq])
  obtain ⟨y, hyU, hy⟩ := GlobalTheory.T.exists_adelic_unitary_of_finite_support F E n cm.sig J k hkU hfin
  have hglob : ∀ x, x ∈ hat F L ↔ y.1 *ᵥ x ∈ hat F M := by
    rw [GlobalTheory.T.adelicLattice_carry_iff_forall_place F E n L M hLat hMat y]
    intro v x
    rw [hy v]
    by_cases hv : loc v L = loc v M
    · simp only [k, if_pos hv, Units.val_one, Matrix.one_mulVec, hv]
    · simp only [k, if_neg hv]; exact hg v x
  refine ⟨⟨y, hyU⟩, fun x => ?_⟩
  rw [hglob, Matrix.mulVec_mulVec]
  have hinv : ((⟨y, hyU⟩ : UPts cm.sig J (Ad F))⁻¹).1 = y⁻¹ := rfl
  rw [hinv, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
end GlobalTheory.St.G
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHerm (cm.sig : E →+* E) J → J.det ≠ 0 → ∀ (T f : ℕ) (L M : Submodule (𝓞 E) (Fin n → E)), T.Prime → SplitsIn E T → Module.finrank ℚ E = 2 * f → TLat cm.sig J T f L → TLat cm.sig J T f M → ∃ h : UPts cm.sig J (Ad F), ∀ x, (h⁻¹).1.1 *ᵥ x ∈ hat F L ↔ x ∈ hat F M := by
  first | exact @GlobalTheory.St.G.tlat_one_genus | exact GlobalTheory.St.G.tlat_one_genus | (intros; apply GlobalTheory.St.G.tlat_one_genus <;> assumption)
