-- Prove2me | solution 1 for GlobalTheory.Cyc.ClassBound.class_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:55:17.634981+00:00
-- url     : https://prove2.me/submissions/634c67c5-c3d6-44b5-864c-c47e349318a7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHypStatement
import Definitions.hex_a9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotientStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfSubmodule
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Cocycle
import Definitions.hex_c5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCocTmulOne
import Definitions.hex_92.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContractEquivariant
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExpStarZeroNear
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryBcrisOfDualExponentialZeroStatement
import Definitions.hex_3b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemHfDOfRestriction
import Definitions.hex_9a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLayerIff
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_63.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionClassBound
import Theorems.hex_73.hex_90.Thm_GlobalTheory_ConnCoc_conn
import Theorems.hex_25.hex_e2.Thm_GlobalTheory_Cyc_ClassBound_exists_coords
import Theorems.hex_c0.hex_7c.Thm_GlobalTheory_Cyc_ClassBound_lift_equivariant
import Theorems.hex_7a.hex_ac.Thm_GlobalTheory_Cyc_ClassBound_mem_HfD_of_coords
import Theorems.hex_67.hex_5c.Thm_GlobalTheory_Cyc_ClassBound_padicInt_hom_witt_ext_pt
import Theorems.hex_1c.hex_a7.Thm_GlobalTheory_Cyc_ClassBound_pow_smul_eq_mk
import Theorems.hex_af.hex_72.Thm_GlobalTheory_Cyc_ExpScalar_expStar_mul_sub
import Theorems.hex_2f.hex_c3.Thm_GlobalTheory_Cyc_ExpScalar_exponent_le
import Theorems.hex_5f.hex_a9.Thm_GlobalTheory_Cyc_LatBasis_exists_basis
import Theorems.hex_52.hex_71.Thm_GlobalTheory_Cyc_TwistLift_lift_cocycle
import Theorems.hex_af.hex_50.Thm_GlobalTheory_PushCob_push_coboundary
import Theorems.hex_e2.hex_a6.Thm_GlobalTheory_RingIface_zB_eq_aB_zA
import Theorems.hex_8a.hex_25.Thm_GlobalTheory_T_coboundary_bcris_of_dualExponential_zero
import Theorems.hex_cf.hex_db.Thm_GlobalTheory_T_dualExponential_existsUnique_cyclotomicLevel
import Theorems.hex_f9.hex_25.Thm_GlobalTheory_T_dualExponential_image_contains_lattice
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_T_norm_dualExponential_le_of_ainf_valued
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_T_ses_lattice_trivial_quotient
import Theorems.hex_f4.hex_9e.Thm_GlobalTheory_T_torsion_bound_of_weight_hyp
import Theorems.hex_9a.hex_17.Thm_GlobalTheory_TensorOneCoc_isCoc_tmul_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 800000

section
noncomputable section
namespace GlobalTheory.Cyc.ExpScalar
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
theorem exists_expStar_zero_near : ∀ (D : Formalism.BasicNotions.D7), adm2 D → ArchimedeanSignatureMatching D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ), Lev l s → ∀ (e : ℕ) (z : GQ l → ℚ_[l]), CocOn (Gj K s) (fun σ y => (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * y) Set.univ z → (∃ b ∈ ((D.loc l).PD (botExt l)).Fil 0, ∀ σ ∈ Gj K s, ∃ a : Ainf l, algebraMap ℚ_[l] (D.loc l).R.BdR (z σ) - (algebraMap ℚ_[l] (D.loc l).R.BdR (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * (D.loc l).actQdR σ b - b) - (D.loc l).ιB ((D.locA l).ιA a) ∈ ((D.loc l).PD (botExt l)).Fil ((e : ℤ) + 1)) → ∃ z' : GQ l → ℚ_[l], ExpStar D.loc (Gj K s) e z' 0 ∧ ∀ σ ∈ Gj K s, ‖z' σ - (l : ℚ_[l]) ^ ((e + 2) * s + padicValNat l e + e / (l - 1) + 1) * z σ‖ ≤ 1 := by
  intro D _ _ l _ K s hs e z hz hb
  obtain ⟨α, hα, hE⟩ := (GlobalTheory.T.dualExponential_existsUnique_cyclotomicLevel D l K s hs e).1 z hz
  have hN := GlobalTheory.T.norm_dualExponential_le_of_ainf_valued D l K s hs e z α hα hE hb
  have hx := exponent_le (l := l) s e
  set a : ℕ := (e + 2) * s + padicValNat l e + e / (l - 1) + 1 with ha
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hl0 : (l : Om l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hnl : ‖(l : Om l)‖ = (l : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[l] (Om l)), norm_algebraMap', Padic.norm_p]
  have hmem : (l : Om l) ^ ((a : ℤ) - betaE l s e) * α ∈ Ks K s :=
    mul_mem (zpow_mem (natCast_mem _ _) _) hα
  have hnorm : ‖(l : Om l) ^ ((a : ℤ) - betaE l s e) * α‖ ≤ 1 := by
    have h1 := hN.trans (Real.rpow_le_rpow_of_exponent_le hl.le hx)
    rw [Real.rpow_intCast] at h1
    rw [norm_mul, norm_zpow, hnl, inv_zpow, inv_mul_le_iff₀ (zpow_pos (by linarith) _), mul_one]
    exact h1
  obtain ⟨z1, hz1, hE1⟩ := GlobalTheory.T.dualExponential_image_contains_lattice D l K s hs e _ hmem hnorm
  refine ⟨fun σ => (l : ℚ_[l]) ^ a * z σ - z1 σ, ?_, fun σ hσ => ?_⟩
  · have := expStar_mul_sub D.loc (Gj K s) e ((l : ℚ_[l]) ^ a) hE hE1
    convert this using 1
    rw [← mul_assoc, ← zpow_add₀ hl0, add_sub_cancel, zpow_natCast, map_pow, map_natCast, sub_self]
  · simpa using hz1 σ hσ
end GlobalTheory.Cyc.ExpScalar
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
namespace GlobalTheory.Cyc.ClassBound
open TensorProduct
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
theorem scalar_step (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h4 : ArchimedeanSignatureMatching D) (K : FinExt l) (s : ℕ)
    (hs : Lev l s) (e r N : ℕ) (c : GQ l → ℚ_[l]) (hb : ∀ σ ∈ Gj K s, ‖c σ‖ ≤ (l : ℝ) ^ r)
    (hc : ∀ σ ∈ Gj K s, ∀ τ ∈ Gj K s, ‖c (σ * τ) - c σ -
      (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * c τ‖ ≤ 1)
    (hl : ∀ σ ∈ Gj K s, ∀ᶠ τ in nhdsWithin σ (Gj K s), ‖c τ - c σ‖ ≤ 1)
    (hr : ∃ b ∈ ((D.loc l).PD (botExt l)).Fil 0, ∀ σ ∈ Gj K s, ∃ a : Ainf l,
      algebraMap ℚ_[l] (D.loc l).R.BdR ((l : ℚ_[l]) ^ N * c σ) -
        (algebraMap ℚ_[l] (D.loc l).R.BdR (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) *
          (D.loc l).actQdR σ b - b) - (D.loc l).ιB ((D.locA l).ιA a) ∈
        ((D.loc l).PD (botExt l)).Fil ((e : ℤ) + 1)) :
    ∃ (z : GQ l → ℚ_[l]) (x : (D.loc l).R.B),
      CocOn (Gj K s) (fun σ y => (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * y) Set.univ z ∧
      (∀ σ ∈ Gj K s, algebraMap ℚ_[l] (D.loc l).R.B (z σ) =
        (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) • (D.loc l).actQ σ x - x) ∧
      ∀ σ ∈ Gj K s, ‖z σ - (l : ℚ_[l]) ^ (N + (e + 2) * s + padicValNat l e + e / (l - 1) + 1 +
        (s + padicValNat l (e + 1))) * c σ‖ ≤ 1 := by
  obtain ⟨z, hz, hzc⟩ := GlobalTheory.Cyc.TwistLift.lift_cocycle D h2 h4 l K s hs e r c hb hc hl
  obtain ⟨b, hb0, hbσ⟩ := hr
  have hl1 : ∀ k : ℕ, ‖(l : ℚ_[l]) ^ k‖ ≤ 1 := fun k => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (Padic.norm_p_lt_one).le
  have hsm : ∀ (k : ℕ) (j : ℤ) (y : (D.loc l).R.BdR), y ∈ ((D.loc l).PD (botExt l)).Fil j →
      (l : (D.loc l).R.BdR) ^ k * y ∈ ((D.loc l).PD (botExt l)).Fil j := fun k j y hy => by
    have := nsmul_mem hy (l ^ k)
    rwa [nsmul_eq_mul, Nat.cast_pow] at this
  have hz1 : CocOn (Gj K s) (fun σ y => (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * y)
      Set.univ (fun σ => (l : ℚ_[l]) ^ N * z σ) :=
    ⟨continuousOn_const.mul hz.1, fun _ _ => trivial, fun g hg h hh => by
      simp only [hz.2.2 g hg h hh]; ring⟩
  obtain ⟨z', hz', hz'c⟩ := GlobalTheory.Cyc.ExpScalar.exists_expStar_zero_near D h2 h4 l K s hs e _ hz1
    ⟨(l : (D.loc l).R.BdR) ^ (s + padicValNat l (e + 1)) * b, hsm _ _ _ hb0, fun σ hσ => by
      obtain ⟨a, ha⟩ := hbσ σ hσ
      let u : ℤ_[l] := ⟨_, hzc σ hσ⟩
      have hu : z σ = (u : ℚ_[l]) + (l : ℚ_[l]) ^ (s + padicValNat l (e + 1)) * c σ := by
        simp [u]
      have hι : (D.loc l).ιB ((D.locA l).ιA (algebraMap ℤ_[l] (Ainf l) u)) =
          algebraMap ℚ_[l] _ (u : ℚ_[l]) := by
        have : (D.locA l).ιA (algebraMap ℤ_[l] (Ainf l) u) = algebraMap ℚ_[l] _ (u : ℚ_[l]) := by
          apply (D.locT l).eB.injective
          rw [(D.locT l).ιA, (D.locT l).zB, GlobalTheory.RingIface.zB_eq_aB_zA]
          exact congrArg (Formalism.Per.aB l)
            (padicInt_hom_witt_ext_pt (algebraMap ℤ_[l] (Ainf l)) (Formalism.Per.zA l) u)
        rw [this, AlgHom.commutes]
      refine ⟨(l : Ainf l) ^ (s + padicValNat l (e + 1)) * a +
        (l : Ainf l) ^ N * algebraMap ℤ_[l] (Ainf l) u, ?_⟩
      have := hsm (s + padicValNat l (e + 1)) _ _ ha
      convert this using 1
      simp only [hu, map_add, map_mul, map_pow, map_natCast, hι]
      ring⟩
  obtain ⟨x, hx⟩ := GlobalTheory.T.coboundary_bcris_of_dualExponential_zero D h2 h4 l K s hs e z' hz'
  refine ⟨z', x, hz'.1, hx, fun σ hσ => ?_⟩
  have h1 : z' σ - (l : ℚ_[l]) ^ (N + (e + 2) * s + padicValNat l e + e / (l - 1) + 1 +
        (s + padicValNat l (e + 1))) * c σ =
      (z' σ - (l : ℚ_[l]) ^ ((e + 2) * s + padicValNat l e + e / (l - 1) + 1) *
        ((l : ℚ_[l]) ^ N * z σ)) +
      (l : ℚ_[l]) ^ ((e + 2) * s + padicValNat l e + e / (l - 1) + 1 + N) *
        (z σ - (l : ℚ_[l]) ^ (s + padicValNat l (e + 1)) * c σ) := by ring
  rw [h1]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hz'c σ hσ) ?_)
  rw [norm_mul]
  exact mul_le_one₀ (hl1 _) (norm_nonneg _) (hzc σ hσ)
end GlobalTheory.Cyc.ClassBound
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
namespace GlobalTheory.Cyc.ClassBound
open TensorProduct
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
theorem scalar_of_isCob (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h4 : ArchimedeanSignatureMatching D) (K : FinExt l) (s : ℕ)
    (hs : Lev l s) (hle : Gj K s ≤ GK K) (e N r : ℕ) (Y : Type) [AddCommGroup Y] [Module ℤ_[l] Y]
    (ρ : ↥(GK K) →* (Y →ₗ[ℤ_[l]] Y)) (f : ↥(GK K) → Y) (hf : ∀ g h, f (g * h) = f g + ρ g (f h))
    (hfl : ∀ (n : ℕ) (g : ↥(GK K)), ∀ᶠ h in nhds g, ∃ y : Y, f h - f g = (l ^ n : ℕ) • y)
    (one : ↥(Mxi (AinfSub l) (xiU (D.locA l)) 0)) (hone : (one : WCb l) = 1)
    (hcob : IsCob (repQ (D.locA l) (Gj K s) (ρ.comp (Subgroup.inclusion hle)) 0 ((e : ℤ) + 1))
      (fun g => (l : ℤ_[l]) ^ N • (f (Subgroup.inclusion hle g) ⊗ₜ[ℤ_[l]]
        (Submodule.Quotient.mk one : Qab (AinfSub l) (xiU (D.locA l)) 0 ((e : ℤ) + 1)))))
    (ψ : Y →ₗ[ℤ_[l]] ℚ_[l]) (hψr : ∀ y, ‖ψ y‖ ≤ (l : ℝ) ^ r)
    (hψe : ∀ (g : ↥(GK K)) (y : Y), ‖ψ (ρ g y) -
      (((D.loc l).χQ g ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * ψ y‖ ≤ 1) :
    ∃ (z : GQ l → ℚ_[l]) (x : (D.loc l).R.B),
      CocOn (Gj K s) (fun σ y => (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * y) Set.univ z ∧
      (∀ σ ∈ Gj K s, algebraMap ℚ_[l] (D.loc l).R.B (z σ) =
        (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) • (D.loc l).actQ σ x - x) ∧
      ∀ g : ↥(GK K), (g : GQ l) ∈ Gj K s →
        ‖z g - (l : ℚ_[l]) ^ (N + (e + 2) * s + padicValNat l e + e / (l - 1) + 1 +
          (s + padicValNat l (e + 1))) * ψ (f g)‖ ≤ 1 := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : GQ l → ℚ_[l], ∀ (σ : GQ l) (h : σ ∈ GK K), c σ = ψ (f ⟨σ, h⟩) :=
    ⟨fun σ => if h : σ ∈ GK K then ψ (f ⟨σ, h⟩) else 0, fun σ h => dif_pos h⟩
  have H1 : ∀ σ ∈ Gj K s, ‖c σ‖ ≤ (l : ℝ) ^ r := fun σ hσ => by
    rw [hc σ (hle hσ)]; exact hψr _
  have H2 : ∀ σ ∈ Gj K s, ∀ τ ∈ Gj K s, ‖c (σ * τ) - c σ -
      (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * c τ‖ ≤ 1 := fun σ hσ τ hτ => by
    have h1 : f ⟨σ * τ, hle (mul_mem hσ hτ)⟩ = _ := hf ⟨σ, hle hσ⟩ ⟨τ, hle hτ⟩
    rw [hc σ (hle hσ), hc τ (hle hτ), hc _ (hle (mul_mem hσ hτ)), h1, ψ.map_add,
      add_sub_cancel_left]
    exact hψe ⟨σ, hle hσ⟩ _
  have H3 : ∀ σ ∈ Gj K s, ∀ᶠ τ in nhdsWithin σ (Gj K s), ‖c τ - c σ‖ ≤ 1 := fun σ hσ => by
    refine Filter.Eventually.filter_mono (nhdsWithin_mono σ (hle : (Gj K s : Set (GQ l)) ⊆ GK K)) ?_
    have h1 := hfl r ⟨σ, hle hσ⟩
    have h3 : nhdsWithin σ (GK K : Set (GQ l)) =
        Filter.map Subtype.val (nhds (⟨σ, hle hσ⟩ : ↥(GK K))) :=
      nhdsWithin_eq_map_subtype_coe (hle hσ)
    rw [h3, Filter.eventually_map]
    filter_upwards [h1] with τ ⟨y, hy⟩
    rw [hc σ (hle hσ), hc τ τ.2, ← ψ.map_sub]
    have h5 : ψ (f ⟨τ, τ.2⟩ - f ⟨σ, hle hσ⟩) = (l ^ r : ℕ) • ψ y := by
      rw [← map_nsmul, ← hy]
    rw [h5, nsmul_eq_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow, zpow_neg, zpow_natCast]
    have hl0 : (0 : ℝ) < (l : ℝ) ^ r := by
      have := (Fact.out : l.Prime).pos
      positivity
    rw [inv_mul_le_iff₀ hl0, mul_one]
    exact hψr _
  have H4 := GlobalTheory.PushCob.push_coboundary D l K s e r N Y (ρ.comp (Subgroup.inclusion hle)) ψ hψr
    (fun σ hσ y => hψe ⟨σ, hle hσ⟩ y) (fun g => f (Subgroup.inclusion hle g)) c
    (fun σ hσ => hc σ (hle hσ)) one hone hcob
  obtain ⟨z, x, hz, hx, hzc⟩ := scalar_step D h2 h4 K s hs e r N c H1 H2 H3 H4
  refine ⟨z, x, hz, hx, fun g hg => ?_⟩
  have := hzc g hg
  rwa [hc g g.2] at this
end GlobalTheory.Cyc.ClassBound
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
namespace GlobalTheory.Cyc.ClassBound
open TensorProduct
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 800000
theorem mem_HfD_of_isCob (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h4 : ArchimedeanSignatureMatching D) (K LL : FinExt l) (s : ℕ)
    (hs : Lev l s) (hK : K.1 ≤ Ks K s) (hle : Gj K s ≤ GK K) (e N r : ℕ)
    (Y : Type) [AddCommGroup Y] [Module ℤ_[l] Y]
    (ρ : ↥(GK K) →* (Y →ₗ[ℤ_[l]] Y)) (f : ↥(GK K) → Y) (hf : ∀ g h, f (g * h) = f g + ρ g (f h))
    (hfl : ∀ (n : ℕ) (g : ↥(GK K)), ∀ᶠ h in nhds g, ∃ y : Y, f h - f g = (l ^ n : ℕ) • y)
    (one : ↥(Mxi (AinfSub l) (xiU (D.locA l)) 0)) (hone : (one : WCb l) = 1)
    (hcob : IsCob (repQ (D.locA l) (Gj K s) (ρ.comp (Subgroup.inclusion hle)) 0 ((e : ℤ) + 1))
      (fun g => (l : ℤ_[l]) ^ N • (f (Subgroup.inclusion hle g) ⊗ₜ[ℤ_[l]]
        (Submodule.Quotient.mk one : Qab (AinfSub l) (xiU (D.locA l)) 0 ((e : ℤ) + 1)))))
    (V : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL))
    (hV : ∀ (g : ↥(GK K)) (x : V.V),
      V.ρ g x = (((D.loc l).χQ g ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) • x) {n : ℕ}
    (w : Module.Basis (Fin n) ℚ_[l] V.V) (hw : ∀ x : V.V, x ∈ V.L.T ↔ ∀ i, ‖w.repr x i‖ ≤ 1)
    (hwc : Continuous w.equivFun.symm) (Φ : Y →+ V.V)
    (hΦ : ∀ g y, Φ (ρ g y) - V.ρ g (Φ y) ∈ V.L.T)
    (ψ : Fin n → (Y →ₗ[ℤ_[l]] ℚ_[l])) (hψ : ∀ i y, ψ i y = w.repr (Φ y) i)
    (hψr : ∀ i y, ‖ψ i y‖ ≤ (l : ℝ) ^ r) :
    (fun g => (l ^ (padicValNat l (Module.finrank ℚ_[l] ↥(Ks K s)) -
      padicValNat l (Module.finrank ℚ_[l] ↥K.1)) : ℕ) •
        (Submodule.Quotient.mk ((l ^ (N + (e + 2) * s + padicValNat l e + e / (l - 1) + 1 +
          (s + padicValNat l (e + 1))) : ℕ) • Φ (f g)) : V.V ⧸ V.L.T)) ∈
      HfD ((D.loc l).PD K) V.L := by
  have hψe : ∀ i (g : ↥(GK K)) (y : Y), ‖ψ i (ρ g y) -
      (((D.loc l).χQ g ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * ψ i y‖ ≤ 1 := fun i g y => by
    have := (hw _).1 (hΦ g y) i
    rwa [map_sub w.repr, Finsupp.sub_apply, hV, map_smul w.repr, Finsupp.smul_apply, smul_eq_mul,
      ← hψ, ← hψ] at this
  choose z x hz hx hzc using fun i => scalar_of_isCob D h2 h4 K s hs hle e N r Y ρ f hf hfl one hone
    hcob (ψ i) (hψr i) (hψe i)
  generalize N + (e + 2) * s + padicValNat l e + e / (l - 1) + 1 +
    (s + padicValNat l (e + 1)) = k at hzc ⊢
  have A1 : ∀ g h, (l ^ k : ℕ) • Φ (f (g * h)) -
      ((l ^ k : ℕ) • Φ (f g) + V.ρ g ((l ^ k : ℕ) • Φ (f h))) ∈ V.L.T := fun g h => by
    rw [hf g h, Φ.map_add, map_nsmul (V.ρ g), ← smul_add, ← smul_sub, add_sub_add_left_eq_sub]
    exact nsmul_mem (hΦ _ _) _
  have A2 : ∀ i (g : ↥(GK K)), (g : GQ l) ∈ Gj K s →
      ‖z i g - w.repr ((l ^ k : ℕ) • Φ (f g)) i‖ ≤ 1 := fun i g hg => by
    have := hzc i g hg
    rw [hψ] at this
    rw [map_nsmul w.repr, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    exact this
  exact mem_HfD_of_coords (D.loc l) K LL s hK V
    (fun σ => (((D.loc l).χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l])) hV w hw hwc
    (fun g => (l ^ k : ℕ) • Φ (f g)) A1 z hz x hx A2
end GlobalTheory.Cyc.ClassBound
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
namespace GlobalTheory.Cyc.ClassBound
open TensorProduct
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
attribute [local instance high] modQuot
set_option maxHeartbeats 800000
theorem mem_HfD_of_lattice (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h4 : ArchimedeanSignatureMatching D) (K LL : FinExt l) (s : ℕ)
    (hs : Lev l s) (hK : K.1 ≤ Ks K s) (hle : Gj K s ≤ GK K) (e N : ℕ)
    (Y V : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL))
    (hV : ∀ g x, V.ρ g x =
      ((algebraMap ℚ_[l] ↥LL.1 (((D.loc l).PD K).χ g : ℚ_[l]))⁻¹) ^ e • x)
    (φ : ↥Y.L.T →ₗ[↥(OL LL)] (V.V ⧸ V.L.T)) (hφ : ∀ g y, φ (actT Y.L g y) = actD V.L g (φ y))
    (f : ↥(GK K) → ↥Y.L.T) (hf : ∀ g h, f (g * h) = f g + actT Y.L g (f h))
    (hfl : ∀ (n : ℕ) (g : ↥(GK K)), ∀ᶠ h in nhds g, ∃ y : ↥Y.L.T, f h - f g = (l ^ n : ℕ) • y)
    (one : ↥(Mxi (AinfSub l) (xiU (D.locA l)) 0)) (hone : (one : WCb l) = 1)
    (hcob : letI := zlMod LL Y
      IsCob (repQ (D.locA l) (Gj K s) ((actTZ LL Y).comp (Subgroup.inclusion hle)) 0 ((e : ℤ) + 1))
        (fun g => (l : ℤ_[l]) ^ N • (f (Subgroup.inclusion hle g) ⊗ₜ[ℤ_[l]]
          (Submodule.Quotient.mk one : Qab (AinfSub l) (xiU (D.locA l)) 0 ((e : ℤ) + 1))))) :
    (fun g => (l ^ cTB l s e (padicValNat l (Module.finrank ℚ_[l] ↥(Ks K s)) -
      padicValNat l (Module.finrank ℚ_[l] ↥K.1)) N : ℕ) • φ (f g)) ∈ HfD ((D.loc l).PD K) V.L := by
  letI := zlMod LL Y
  choose n w hw hw' hwc using GlobalTheory.Cyc.LatBasis.exists_basis l ↥(GK K) LL V
  choose m u hu hu' huc using GlobalTheory.Cyc.LatBasis.exists_basis l ↥(GK K) LL Y
  choose Φ ψ r hΦ hψ hψr using exists_coords (l := l) (LL := ↥LL.1) (O := ↥(OL LL)) (fun _ => rfl) Y V φ w u hu
  have hV' : ∀ (g : ↥(GK K)) (x : V.V),
      V.ρ g x = (((D.loc l).χQ g ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) • x := fun g x => by
    rw [hV, (D.loc l).PD_χ, ← map_inv₀, ← map_pow, algebraMap_smul, zpow_neg, zpow_natCast,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]
  have hΦ' := lift_equivariant Y V φ hφ Φ hΦ
  have key := mem_HfD_of_isCob D h2 h4 K LL s hs hK hle e N r ↥Y.L.T (actTZ LL Y) f hf hfl one hone
    hcob V hV' w hw hwc Φ hΦ' ψ hψ hψr
  have h3 := fun a b g => pow_smul_eq_mk V.L.T l a b _ _ (hΦ (f g))
  rw [cTB, funext (h3 _ _)]
  exact key
end GlobalTheory.Cyc.ClassBound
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ClassBound
open TensorProduct
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
attribute [local instance high] modQuot
set_option maxHeartbeats 800000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), admitted D HW F → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; TBat S E := by
  intro D HW F hA l _ K s LL h S E e M0 h0 Yt Y Z Ve ι π hses _ hZ _ hVe hcr hW yt hyt _ φ hφ f hf
  obtain ⟨-, h2, -, h4, h5, -, h7, -, -⟩ := hA
  have hK : K.1 ≤ Ks K s := h.2.2.1
  have hle : Gj K s ≤ GK K := fun _ hg x => hg ⟨x.1, hK x.2⟩
  let one : ↥(Mxi (AinfSub l) (xiU (D.locA l)) 0) := ⟨1, 1, (AinfSub l).one_mem, by simp⟩
  have hone : (one : WCb l) = 1 := rfl
  obtain ⟨hc1, hc2⟩ := GlobalTheory.ConnCoc.conn l ↥(GK K) LL Y Yt ι hses.1 yt f hf
  letI := zlMod LL Y
  have hcoc := GlobalTheory.TensorOneCoc.isCoc_tmul_one l (D.loc l) (D.locA l) (Gj K s) ↥Y.L.T
    ((actTZ LL Y).comp (Subgroup.inclusion hle)) ((e : ℤ) + 1)
    (fun g => f (Subgroup.inclusion hle g))
    (fun g g' => hc1 (Subgroup.inclusion hle g) (Subgroup.inclusion hle g'))
    (fun n g => (continuous_inclusion hle).continuousAt.eventually
      (hc2 n (Subgroup.inclusion hle g))) one hone
  have htor := GlobalTheory.T.ses_lattice_trivial_quotient D HW F h5 h7 l K s LL h e Yt Y Z ι π hle hses hZ hcr yt hyt f hf
    one hone
  have hcob := GlobalTheory.T.torsion_bound_of_weight_hyp D HW F h5 h7 l K s LL h Y M0 h0 0 ((e : ℤ) + 1) hle (by omega) hW _
    hcoc htor
  have key := mem_HfD_of_lattice D h2 h4 K LL s ⟨h.1, h.2.1⟩ hK hle e _ Y Ve hVe φ hφ f hc1 hc2
    one hone hcob
  have hl : ell S = l := (D.loc l).PD_p K
  have hs : S.W.s = s := (HW l).W_s K s LL h
  have hg : gK S = padicValNat l (Module.finrank ℚ_[l] ↥(Ks K s)) -
      padicValNat l (Module.finrank ℚ_[l] ↥K.1) := by
    rw [gK, hl, hs]; rfl
  simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rw [cTBY, hg, hl, hs]
  exact key
