-- Prove2me | solution 1 for GlobalTheory.T.deRhamComponent_wachLetter_basis_filtration
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:29:46.170589+00:00
-- url     : https://prove2.me/submissions/7b8182b4-42d5-44dd-a00d-834ae7602c52

import Mathlib
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltrationStatement
import Theorems.hex_ce.hex_f6.Thm_GlobalTheory_DeRhamSplit_mul_mem_DdR
import Theorems.hex_8c.hex_59.Thm_GlobalTheory_NL_CompD_act_FilV
import Theorems.hex_e3.hex_37.Thm_GlobalTheory_NL_CompD_act_compKer
import Theorems.hex_4c.hex_5b.Thm_GlobalTheory_NL_CompD_coords_ker
import Theorems.hex_be.hex_68.Thm_GlobalTheory_NL_CompD_coords_mu
import Theorems.hex_9d.hex_a9.Thm_GlobalTheory_NL_CompD_coords_smul
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_NL_CompD_coords_surj
import Theorems.hex_d7.hex_0c.Thm_GlobalTheory_NL_CompD_exists_conj
import Theorems.hex_07.hex_d4.Thm_GlobalTheory_NL_CompD_exists_factor
import Theorems.hex_9d.hex_59.Thm_GlobalTheory_NL_CompD_exists_lift
import Theorems.hex_ca.hex_0d.Thm_GlobalTheory_NL_CompD_exists_part
import Theorems.hex_83.hex_26.Thm_GlobalTheory_NL_CompD_exists_proj
import Theorems.hex_e3.hex_88.Thm_GlobalTheory_NL_CompD_exists_sum
import Theorems.hex_92.hex_c1.Thm_GlobalTheory_NL_CompD_filAt_iff
import Theorems.hex_ff.hex_55.Thm_GlobalTheory_NL_CompD_finite_DcrisL
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_NL_CompD_indep_of_span
import Theorems.hex_21.hex_6b.Thm_GlobalTheory_NL_CompD_iota_mem
import Theorems.hex_e6.hex_ae.Thm_GlobalTheory_NL_CompD_iota_mu
import Theorems.hex_c1.hex_95.Thm_GlobalTheory_NL_CompD_mem_DcrisL
import Theorems.hex_32.hex_72.Thm_GlobalTheory_NL_CompD_mem_DdR
import Theorems.hex_0c.hex_5d.Thm_GlobalTheory_NL_CompD_mem_DdRE
import Theorems.hex_82.hex_bf.Thm_GlobalTheory_NL_CompD_muHom_apply
import Theorems.hex_ee.hex_a3.Thm_GlobalTheory_NL_CompD_mu_FilV
import Theorems.hex_bd.hex_b1.Thm_GlobalTheory_NL_CompD_mu_mem_Dcris
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_NL_CompD_mu_mem_others
import Theorems.hex_6e.hex_99.Thm_GlobalTheory_NL_CompD_mu_mu
import Theorems.hex_36.hex_56.Thm_GlobalTheory_NL_CompD_mu_one
import Theorems.hex_49.hex_ce.Thm_GlobalTheory_NL_CompD_mu_sub
import Theorems.hex_96.hex_1b.Thm_GlobalTheory_NL_CompD_om_mul_mem_Fil
import Theorems.hex_24.hex_8f.Thm_GlobalTheory_NL_CompD_others_le_compKer
import Theorems.hex_a4.hex_14.Thm_GlobalTheory_NL_Points_points
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Per_CrisDR_isDR_of_isCrys
import Theorems.hex_28.hex_ab.Thm_GlobalTheory_Per_DeRhamSpan_tied_deRham_span
import Theorems.hex_c1.hex_e6.Thm_GlobalTheory_Per_LetterDim_tied_letter_component_finrank
import Theorems.hex_56.hex_59.Thm_GlobalTheory_RegularRing_isField_of_tied
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Period
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)
theorem mu_iota_mem [FiniteDimensional Qp K] [FiniteDimensional Qp K₀]
    (hc : Fintype.card (K →ₐ[Qp] LL) = finrank Qp K) (hc0 : Fintype.card (K₀ →ₐ[Qp] LL) = finrank Qp K₀)
    (τ : K →ₐ[Qp] LL) (k : K) (d : T.V ⊗[Qp] B) (hd : d ∈ Dcris PD T.ρ) :
    mu Qp LL T.V (algebraMap K BdR k) (ιV PD (LL := LL) (V := T.V) d) ∈
      (DcrisL PD T.ρ (τ.comp (IsScalarTower.toAlgHom Qp K₀ K))).map (ιV PD (LL := LL) (V := T.V)) ⊔
        others PD T τ := by
  obtain ⟨y, h1, h2⟩ := exists_sum hc0 _ (mu_mem_Dcris PD T) d hd
  rw [← h1, map_sum, map_sum]
  refine Submodule.sum_mem _ fun σ _ => ?_
  let N : Submodule LL (T.V ⊗[Qp] BdR) := DdR PD T.ρ ⊓ ⨅ c : K₀,
    LinearMap.ker (mu Qp LL T.V (algebraMap K BdR (algebraMap K₀ K c)) - σ c • LinearMap.id)
  have hN : ∀ x, x ∈ N ↔ x ∈ DdR PD T.ρ ∧
      ∀ c, mu Qp LL T.V (algebraMap K BdR (algebraMap K₀ K c)) x = σ c • x := by
    simp [N, Submodule.mem_iInf, sub_eq_zero]
  obtain ⟨z, hz1, hz2, hz3⟩ := exists_part PD T hc τ N inf_le_left (fun c x hx => by
      rw [hN] at hx ⊢
      refine ⟨GlobalTheory.DeRhamSplit.mul_mem_DdR PD T.ρ c x hx.1, fun c' => ?_⟩
      rw [mu_mu, mul_comm, ← mu_mu, hx.2, map_smul])
    (ιV PD (LL := LL) (V := T.V) (y σ)) (by
      rw [hN]
      exact ⟨iota_mem PD T _ (h2 σ).1, fun c => by rw [← iota_mu, (h2 σ).2, map_smul]⟩)
  by_cases hσ : σ = τ.comp (IsScalarTower.toAlgHom Qp K₀ K)
  · have e : mu Qp LL T.V (algebraMap K BdR k) (ιV PD (LL := LL) (V := T.V) (y σ)) =
        τ k • ιV PD (LL := LL) (V := T.V) (y σ) +
          (mu Qp LL T.V (algebraMap K BdR k) (ιV PD (LL := LL) (V := T.V) (y σ) - z) -
            τ k • (ιV PD (LL := LL) (V := T.V) (y σ) - z)) := by
      rw [map_sub, ((mem_DdRE PD T τ z).1 hz2).2 k, smul_sub]
      abel
    rw [e]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ?_))
      (Submodule.sub_mem _ (mu_mem_others PD T τ k _ hz3) (Submodule.smul_mem _ _ hz3))
    rw [← hσ, mem_DcrisL]
    exact h2 σ
  · obtain ⟨c, hc⟩ : ∃ c, σ c - τ (algebraMap K₀ K c) ≠ 0 := by
      by_contra h
      push Not at h
      exact hσ (AlgHom.ext fun c => sub_eq_zero.1 (h c))
    have hz : z = 0 := by
      rw [← smul_eq_zero_iff_right hc, sub_smul, ← ((hN z).1 hz1).2 c, ((mem_DdRE PD T τ z).1 hz2).2, sub_self]
    rw [hz, sub_zero] at hz3
    exact Submodule.mem_sup_right (mu_mem_others PD T τ k _ hz3)
end Period
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Local
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
theorem ddR_le {AI : LocAinf l P} (ht : LocTied l P AI) (K LL : FinExt l) (T : Lt K LL)
    (hc : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥K.1)
    (hc0 : Nat.card (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥(K0 K)) (hT : IsCrys (P.PD K) T.ρ)
    (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) :
    DdR (P.PD K) T.ρ ≤ (DcrisL (P.PD K) T.ρ (τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1))).map
      (ιV (P.PD K) (LL := ↥LL.1) (V := T.V)) ⊔ others (P.PD K) T τ := by
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  haveI : FiniteDimensional ℚ_[l] ↥(K0 K) := (P.PD K).finK₀
  rw [Nat.card_eq_fintype_card] at hc hc0
  intro y hy
  obtain ⟨m, c, d, hd, rfl⟩ := (GlobalTheory.Per.CrisDR.isDR_of_isCrys l _ _ ht K LL T.V T.ρ hT).2 y hy
  exact Submodule.sum_mem _ fun j _ => mu_iota_mem (P.PD K) T hc hc0 τ (c j) (d j) (hd j)
end Local
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Period
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)
theorem indep (τ : K →ₐ[Qp] LL) (ι : LL →ₐ[Qp] BdR) (hι : ∀ c, ι (τ c) = algebraMap K BdR c)
    (D : Submodule LL (T.V ⊗[Qp] B)) [FiniteDimensional LL D] (hD : finrank LL D = finrank LL T.V)
    (hle : DdR PD T.ρ ≤ D.map (ιV PD (LL := LL) (V := T.V)) ⊔ others PD T τ)
    (hspan : ∀ y : T.V ⊗[Qp] BdR, ∃ (m : ℕ) (b : Fin m → BdR) (d : Fin m → T.V ⊗[Qp] BdR),
      (∀ i, d i ∈ DdR PD T.ρ) ∧ y = ∑ i, mu Qp LL T.V (b i) (d i))
    (r : ℕ) (d : Fin r → T.V ⊗[Qp] B) (b : Fin r → BdR) (hd : ∀ a, d a ∈ D)
    (hli : LinearIndependent LL d)
    (h : ∑ a, mulVR T (b a) (ιV PD (LL := LL) (V := T.V) (d a)) ∈ compKer T ι) (a : Fin r) : b a = 0 := by
  let v := Module.finBasis LL T.V
  let A : D →+ (Fin (finrank LL T.V) → BdR) := (coords v ι).toAddMonoidHom.comp
    ((ιV PD (LL := LL) (V := T.V)) ∘ₗ D.subtype).toAddMonoidHom
  have hA : ∀ x : D, A x = coords v ι (ιV PD (LL := LL) (V := T.V) x) := fun _ => rfl
  have hl := indep_of_span ι hD A (fun c x => by rw [hA, hA, Submodule.coe_smul, map_smul, coords_smul])
    (by
      rw [eq_top_iff]
      intro f _
      obtain ⟨y, rfl⟩ := coords_surj v ι f
      obtain ⟨m, b, w, hw, rfl⟩ := hspan y
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [coords_mu]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨_, ⟨x, hx, rfl⟩, u, hu, e⟩ := Submodule.mem_sup.1 (hle (hw i))
      rw [← e, map_add, coords_ker T v ι u (others_le_compKer PD T τ ι hι hu), add_zero]
      exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
    (fun a => ⟨d a, hd a⟩) (LinearIndependent.of_comp D.subtype hli)
  refine Fintype.linearIndependent_iff.1 hl b ?_ a
  have := coords_ker T v ι _ h
  rw [map_sum] at this
  rw [← this]
  exact Finset.sum_congr rfl fun a _ => (coords_mu v ι _ _).symm
end Period
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Period
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)
theorem mem_FilV_of_comp {E : Type} [Field E] [Algebra Qp E] [Algebra K E] [Algebra E BdR]
    [IsScalarTower Qp E BdR] [IsScalarTower K E BdR] [FiniteDimensional Qp LL]
    (hE : Fintype.card (LL →ₐ[Qp] E) = finrank Qp LL) (τ : K →ₐ[Qp] LL) (ι : LL →ₐ[Qp] BdR) (a : ℤ)
    (hFil : ∀ c : E, ∀ b ∈ PD.Fil a, algebraMap E BdR c * b ∈ PD.Fil a)
    (htr : ∀ σ : LL →ₐ[Qp] E, (∀ k, σ (τ k) = algebraMap K E k) →
      ∃ g, ∀ c, PD.actdR g (ι c) = algebraMap E BdR (σ c))
    (y : T.V ⊗[Qp] BdR) (hy : y ∈ DdRE PD T.ρ τ)
    (h : y ∈ compKer T ι ⊔ FilV PD (LL := LL) (V := T.V) a) : y ∈ FilV PD (LL := LL) (V := T.V) a := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_proj hE
    ((muHom Qp T.V BdR).comp (IsScalarTower.toAlgHom Qp E BdR))
    (Algebra.lsmul Qp Qp (T.V ⊗[Qp] BdR) : LL →ₐ[Qp] _) (fun a c => by
      refine LinearMap.ext fun x => ?_
      simp [muHom_apply LL])
  simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, muHom_apply LL, Algebra.lsmul_apply] at h2 h3 h4 h5
  obtain ⟨hy1, hy2⟩ := (mem_DdRE PD T τ y).1 hy
  rw [← h1 y]
  refine Submodule.sum_mem _ fun σ _ => ?_
  by_cases hσ : ∀ k, σ (τ k) = algebraMap K E k
  · obtain ⟨g, hg⟩ := htr σ hσ
    obtain ⟨u, hu, w, hw, e1⟩ := Submodule.mem_sup.1 h
    have hu' := act_compKer PD T g ι ((IsScalarTower.toAlgHom Qp E BdR).comp σ) hg u hu
    have hk : ∀ x ∈ compKer T ((IsScalarTower.toAlgHom Qp E BdR).comp σ), e σ x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, y, rfl⟩ := hx
        rw [map_sub, h3, h2]
        exact sub_eq_zero.2 (h4 σ (σ c) y).symm
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [h3, hx, smul_zero]
    rw [← (mem_DdR PD T y).1 hy1 g, ← e1, map_add, map_add, hk _ hu', zero_add]
    exact h5 (FilV PD (LL := LL) (V := T.V) a).toAddSubgroup
      (fun c x hx => mu_FilV PD T a _ (hFil c) x hx) (fun c x hx => Submodule.smul_mem _ c hx) σ _
      (act_FilV PD T g a w hw)
  · push Not at hσ
    obtain ⟨k, hk⟩ := hσ
    have h6 : mu Qp LL T.V (algebraMap E BdR (σ (τ k) - algebraMap K E k)) (e σ y) = 0 := by
      rw [map_sub, mu_sub, ← h2, ← h4, ← IsScalarTower.algebraMap_apply, hy2, h3, sub_self]
    have h7 : e σ y = 0 := by
      rw [← mu_one (LL := LL) (e σ y), ← map_one (algebraMap E BdR), ← inv_mul_cancel₀ (sub_ne_zero.2 hk),
        map_mul, ← mu_mu, h6, map_zero]
    rw [h7]
    exact Submodule.zero_mem _
end Period
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Local
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
theorem mem_FilV_local [IsDomain P.R.BdR] (K LL : FinExt l) (T : Lt K LL) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1)
    (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR) (hι : ∀ c, ι (τ c) = algebraMap ↥K.1 P.R.BdR c) (a : ℤ)
    (y : T.V ⊗[ℚ_[l]] P.R.BdR) (hy : y ∈ DdRE (P.PD K) T.ρ τ)
    (h : y ∈ compKer T ι ⊔ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) a) :
    y ∈ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) a := by
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have hE := AlgHom.card ℚ_[l] ↥LL.1 (Om l)
  obtain ⟨σ₀, hσ₀⟩ := exists_factor hE ι
  refine mem_FilV_of_comp (P.PD K) T hE τ ι a (om_mul_mem_Fil _ K a) (fun σ hσ => ?_) y hy h
  obtain ⟨g, hg⟩ := exists_conj K LL τ σ₀ σ (fun k => (algebraMap (Om l) P.R.BdR).injective
    (by rw [← hσ₀, hι]; rfl)) hσ
  exact ⟨g, fun c => by rw [P.PD_actdR, hσ₀, P.actQdR_Om, hg]⟩
end Local
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Local
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
theorem component_tied {AI : LocAinf l P} (ht : LocTied l P AI) (K LL : FinExt l) (T : Lt K LL)
    (hc : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥K.1)
    (hc0 : Nat.card (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥(K0 K)) (hT : IsCrys (P.PD K) T.ρ)
    (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR)
    (hι : ∀ c, ι (τ c) = algebraMap ↥K.1 P.R.BdR c) (τ₀ : ↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1)
    (hτ : τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) = τ₀) :
    (∀ (r : ℕ) (d : Fin r → T.V ⊗[ℚ_[l]] P.R.B) (b : Fin r → P.R.BdR), (∀ a, d a ∈ DcrisL (P.PD K) T.ρ τ₀) →
      LinearIndependent ↥LL.1 d →
      ∑ a, mulVR T (b a) (ιV (P.PD K) (LL := ↥LL.1) (V := T.V) (d a)) ∈ compKer T ι → ∀ a, b a = 0) ∧
    (∀ d ∈ DcrisL (P.PD K) T.ρ τ₀, ∀ a : ℤ,
      ιV (P.PD K) (LL := ↥LL.1) (V := T.V) d ∈ FilAt (P.PD K) T τ a ↔
      ιV (P.PD K) (LL := ↥LL.1) (V := T.V) d ∈ compKer T ι ⊔ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) a) ∧
    (∀ w ∈ DdRE (P.PD K) T.ρ τ, ∃ d ∈ DcrisL (P.PD K) T.ρ τ₀,
      ιV (P.PD K) (LL := ↥LL.1) (V := T.V) d - w ∈ others (P.PD K) T τ) ∧
    finrank ↥LL.1 ↥(DcrisL (P.PD K) T.ρ τ₀) = finrank ↥LL.1 T.V := by
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have hdim := (GlobalTheory.Per.LetterDim.tied_letter_component_finrank l _ _ ht K LL T.V T.ρ).1 hc0 hT τ₀
  have hle := ddR_le ht K LL T hc hc0 hT τ
  rw [hτ] at hle
  rw [Nat.card_eq_fintype_card] at hc
  have hspan := GlobalTheory.Per.DeRhamSpan.tied_deRham_span l _ _ ht K LL T.V T.ρ
    (GlobalTheory.Per.CrisDR.isDR_of_isCrys l _ _ ht K LL T.V T.ρ hT).1
  haveI := finite_DcrisL (P.PD K) T.ρ hT τ₀
  haveI : IsDomain P.R.BdR := (GlobalTheory.RegularRing.isField_of_tied ht).isDomain
  exact ⟨indep (P.PD K) T τ ι hι _ hdim hle hspan,
    fun d hd a => filAt_iff (P.PD K) T hc τ ι hι a (mem_FilV_local P K LL T τ ι hι a) τ₀ d hd,
    exists_lift (P.PD K) T τ _ hle, hdim⟩
end Local
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
set_option maxHeartbeats 1000000
theorem component : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ ι, Comp (HW l) h i ζ τ ι → τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) = W.emb i → (∀ (r : ℕ) (d : Fin r → T.V ⊗[ℚ_[l]] (D.loc l).R.B) (b : Fin r → (D.loc l).R.BdR), (∀ a, d a ∈ Di (HW l) h T i) → LinearIndependent ↥LL.1 d → ∑ a, mulVR T (b a) (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (d a)) ∈ compKer T ι → ∀ a, b a = 0) ∧ (∀ d ∈ Di (HW l) h T i, ∀ a : ℤ, ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ FilAt ((D.loc l).PD K) T τ a ↔ ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ compKer T ι ⊔ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) a) ∧ (∀ w ∈ DdRE ((D.loc l).PD K) T.ρ τ, ∃ d ∈ Di (HW l) h T i, ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d - w ∈ ⨆ (τ' : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (_ : τ' ≠ τ), DdRE ((D.loc l).PD K) T.ρ τ') ∧ Module.finrank ↥LL.1 ↥(Di (HW l) h T i) = Module.finrank ↥LL.1 T.V := by
  intro D HW l _ K s LL h W T hT i ζ τ ι hC hτ
  obtain ⟨-, -, -, hc, hc0⟩ := Points.points D HW l K s LL h
  exact component_tied (D.locT l) K LL T hc hc0 hT τ ι hC.2.2 _ hτ
end GlobalTheory.NL.CompD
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ ι, Comp (HW l) h i ζ τ ι → τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) = W.emb i → (∀ (r : ℕ) (d : Fin r → T.V ⊗[ℚ_[l]] (D.loc l).R.B) (b : Fin r → (D.loc l).R.BdR), (∀ a, d a ∈ Di (HW l) h T i) → LinearIndependent ↥LL.1 d → ∑ a, mulVR T (b a) (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (d a)) ∈ compKer T ι → ∀ a, b a = 0) ∧ (∀ d ∈ Di (HW l) h T i, ∀ a : ℤ, ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ FilAt ((D.loc l).PD K) T τ a ↔ ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ compKer T ι ⊔ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) a) ∧ (∀ w ∈ DdRE ((D.loc l).PD K) T.ρ τ, ∃ d ∈ Di (HW l) h T i, ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d - w ∈ ⨆ (τ' : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (_ : τ' ≠ τ), DdRE ((D.loc l).PD K) T.ρ τ') ∧ Module.finrank ↥LL.1 ↥(Di (HW l) h T i) = Module.finrank ↥LL.1 T.V := by
  first | exact @GlobalTheory.NL.CompD.component | exact GlobalTheory.NL.CompD.component | (intros; apply GlobalTheory.NL.CompD.component <;> assumption)
