-- Prove2me | solution 1 for GlobalTheory.T.sobolev_bound_for_smooth_vectors
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:15:39.288763+00:00
-- url     : https://prove2.me/submissions/2e184235-7caf-48b0-bf5c-7d9a1eb97fce

import Mathlib
import Definitions.hex_de.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevBoundForSmoothVectors
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_c9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevBoundForSmoothVectorsStatement
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_50.hex_31.Thm_GlobalTheory_HolDict_RepresentativeL2_repr_properties
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_56.hex_6c.Thm_GlobalTheory_Mem_AutSpace_differentiable_oneP
import Theorems.hex_2e.hex_ad.Thm_GlobalTheory_Member_Arch_archM_of_one
import Theorems.hex_b1.hex_15.Thm_GlobalTheory_MemberAdelicTop_locallyCompact_secondCountable_t2
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem
import Theorems.hex_c5.hex_24.Thm_GlobalTheory_PointAtPlaceHom_comm_of_mem
import Theorems.hex_a8.hex_ec.Thm_GlobalTheory_PointAtPlaceHom_infMat_mul
import Theorems.hex_3e.hex_08.Thm_GlobalTheory_PointAtPlaceHom_infMat_one
import Theorems.hex_a7.hex_78.Thm_GlobalTheory_PointAtPlaceHom_mul_mem_UH
import Theorems.hex_c7.hex_03.Thm_GlobalTheory_PointAtPlaceHom_one_mem_UH
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
import Theorems.hex_b5.hex_ac.Thm_GlobalTheory_SmoothRep_exists_smooth_rep
import Theorems.hex_46.hex_34.Thm_GlobalTheory_SmoothRep_foldr_rel
import Theorems.hex_a4.hex_52.Thm_GlobalTheory_SobLoc_adj_apply
import Theorems.hex_27.hex_72.Thm_GlobalTheory_SobLoc_adj_eq_neg_iff
import Theorems.hex_01.hex_0f.Thm_GlobalTheory_SobLoc_adj_mul_self
import Theorems.hex_ba.hex_14.Thm_GlobalTheory_SobLoc_continuous_arch
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_SobLoc_exists_basis
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_SobLoc_exp_mem
import Theorems.hex_6f.hex_c8.Thm_GlobalTheory_SobLoc_foldr_inv
import Theorems.hex_7f.hex_d6.Thm_GlobalTheory_SobLoc_foldr_smooth
import Theorems.hex_83.hex_cd.Thm_GlobalTheory_SobLoc_mulSingle_mem
import Theorems.hex_23.hex_b3.Thm_GlobalTheory_SobLoc_oneP_spec
import Theorems.hex_cd.hex_68.Thm_GlobalTheory_SobolevGrowth_integral_le_adelic
import Theorems.hex_4c.hex_ea.Thm_GlobalTheory_SobolevGrowth_le_of_sums
import Theorems.hex_ea.hex_4e.Thm_GlobalTheory_SobolevGrowth_normInf_nonneg
import Theorems.hex_87.hex_74.Thm_GlobalTheory_T_bounded_automorphic_has_representative
import Theorems.hex_04.hex_ec.Thm_GlobalTheory_T_fundamental_domain_L2_bound
import Theorems.hex_6d.hex_4a.Thm_GlobalTheory_T_le_mul_setIntegral_image2_of_forall_le_alt
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_T_ncard_rationalPoints_translatedCompact_le_pow
import Theorems.hex_77.hex_f4.Thm_GlobalTheory_T_setIntegral_le_pow_mul_setIntegral_of_expanding
import Theorems.hex_73.hex_ab.Thm_GlobalTheory_T_sq_norm_le_mul_of_iterated_one_parameter_integral_le
import Theorems.hex_30.hex_b7.Thm_GlobalTheory_T_unitaryGroup_secondKind_coordinates_near_one
import Theorems.hex_59.hex_8c.Thm_GlobalTheory_continuous_prod_ofFn_curves
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SobolevGrowth
variable {D : D7}
theorem level_of_repr (V : HSp D) {μ : Measure (GA D V)} {𝓕 : Set (GA D V)}
    {ρ : GA D V →* (Lp ℂ 2 (nuQ V μ 𝓕) →L[ℂ] Lp ℂ 2 (nuQ V μ 𝓕))} (hp : FinPair V μ 𝓕) (hρ : IsReg V μ 𝓕 ρ)
    {F : Lp ℂ 2 (nuQ V μ 𝓕)} {ψ : GA D V → ℂ} (hψ : Continuous ψ) (hr : Repr V μ 𝓕 F ψ) {k : GA D V} (hk : ρ k F = F)
    (g : GA D V) : ψ (g * k) = ψ g := by
  obtain ⟨-, -, -, -, _, -, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  obtain ⟨-, huniq, -, htr, -⟩ := GlobalTheory.T.bounded_automorphic_has_representative D V μ 𝓕 ρ hp hρ
  have h1 := htr F ψ k hr
  rw [hk] at h1
  exact congrFun (huniq F (rTr V k ψ) ψ (hψ.comp (continuous_mul_const k)) hψ h1 hr) g
end GlobalTheory.SobolevGrowth
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SobLoc
section Local
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
open scoped Matrix.Norms.Operator
theorem exists_chart (Hm : ι → Mt n) (hH : ∀ τ, (Hm τ).IsHermitian) (hd : ∀ τ, (Hm τ).det ≠ 0) :
    ∃ (N : ℕ) (τs : Fin N → ι) (Xs : Fin N → Mt n) (s S K : ℝ) (W : Set (ι → Mt n)),
      (∀ i, Xs i ∈ lieH (Hm (τs i))) ∧ 0 < s ∧ 0 ≤ K ∧ W ∈ nhds (1 : ι → Mt n) ∧ ∀ x ∈ W, x ∈ UG Hm →
      ∃ f : (Fin N → ℝ) → (Fin N → ℝ),
        (∀ t ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s), ‖f t‖ ≤ S ∧
          (List.ofFn fun i => (Pi.mulSingle (τs i) (NormedSpace.exp (f t i • Xs i)) : ι → Mt n)).prod * x =
          (List.ofFn fun i => (Pi.mulSingle (τs i) (NormedSpace.exp (t i • Xs i)) : ι → Mt n)).prod) ∧
        ∀ t ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s),
          ∀ t' ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s), ‖t - t'‖ ≤ K * ‖f t - f t'‖ := by
  obtain ⟨N, τs, Xs, hX, hl, hs⟩ := exists_basis Hm
  have h1 := fun τ => Matrix.nonsing_inv_mul _ (hd τ).isUnit
  have h2 := fun τ => Matrix.mul_nonsing_inv _ (hd τ).isUnit
  obtain ⟨s, S, K, W, hs0, hK, hW, h⟩ := GlobalTheory.T.unitaryGroup_secondKind_coordinates_near_one (ι → Mt n) (adj Hm) N
    (fun i => Pi.single (τs i) (Xs i)) (fun i t => Pi.mulSingle (τs i) (NormedSpace.exp (t • Xs i)))
    (fun a => funext fun τ => by
      simp only [adj_apply, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, (hH τ).eq]
      rw [← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one])
    (fun a b => funext fun τ => by
      simp only [adj_apply, Pi.mul_apply, conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Hm τ), h2, Matrix.one_mul])
    (funext fun τ => by simp [adj_apply, h1])
    hl
    (fun i => (adj_eq_neg_iff hd _).2 fun τ => by
      by_cases c : τ = τs i
      · subst c
        rw [Pi.single_eq_same]
        exact hX i
      · rw [Pi.single_eq_of_ne c]
        show (0 : Mt n)ᴴ * Hm τ + Hm τ * 0 = 0
        simp)
    (fun X hX' => hs X ((adj_eq_neg_iff hd _).1 hX'))
    (fun i => ⟨by simp, by
      refine hasStrictDerivAt_pi.2 fun τ => ?_
      by_cases c : τ = τs i
      · subst c
        simp only [Pi.single_eq_same, Pi.mulSingle_eq_same]
        have h0 := hasStrictDerivAt_exp_smul_const (𝕂 := ℝ) (Xs i) (0 : ℝ)
        simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h0
        exact h0
      · simp only [Pi.single_eq_of_ne c, Pi.mulSingle_eq_of_ne c]
        exact hasStrictDerivAt_const _ _,
      fun t => adj_mul_self hd (mulSingle_mem (exp_mem (hd _) (hX i) t))⟩)
  exact ⟨N, τs, Xs, s, S, K, W, hX, hs0, hK, hW, fun x hx hu =>
    h x hx (adj_mul_self hd hu).1 (adj_mul_self hd hu).2⟩
end Local
end GlobalTheory.SobLoc
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SobLoc
open scoped Classical
variable {D : D7}
theorem exists_adelic_chart {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (U : Subgroup (GA D V))
    (hU : IsOpen (U : Set (GA D V))) :
    ∃ (N : ℕ) (τs : Fin N → D.what₂.Tau) (Xs : Fin N → Mt V.rank) (s S K : ℝ) (W : Set (GA D V)),
      (∀ i, Xs i ∈ lieAt V (τs i)) ∧ 0 < s ∧ 0 ≤ K ∧ W ∈ nhds (1 : GA D V) ∧ ∀ x ∈ W,
      ∃ f : (Fin N → ℝ) → (Fin N → ℝ), ∃ a ∈ U, a ∈ GfC V ∧
        (∀ t ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s), ‖f t‖ ≤ S ∧
          (List.ofFn fun i => oneP θ V (τs i) (Xs i) (f t i)).prod * x =
          (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod * a) ∧
        ∀ t ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s),
          ∀ t' ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s), ‖t - t'‖ ≤ K * ‖f t - f t'‖ := by
  have : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  obtain ⟨L, -, hmul, hc, hmem, hinv, hat, hdec, hcomm, hH⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hθ
  obtain ⟨N, τs, Xs, s, S, K, W, hX, hs, hK, hW, h⟩ :=
    exists_chart (gramAt D V) (fun τ => (hH τ).1) fun τ => (hH τ).2
  let ar : GA D V → D.what₂.Tau → Mt V.rank := fun g τ => archM V (θ τ) g
  have car : Continuous ar := continuous_pi fun τ => continuous_arch hθ V τ
  have ar1 : ar 1 = 1 := funext fun τ => GlobalTheory.PointAtPlaceHom.infMat_one V (θ τ)
  have L1 : L 1 = 1 := by rw [← ar1]; exact hinv 1 (one_mem _)
  have cL : Continuous fun g => g * (L (ar g))⁻¹ := continuous_id.mul (hc.comp_continuous car hmem).inv
  have hprod : ∀ l : List (D.what₂.Tau → Mt V.rank), (∀ u ∈ l, u ∈ UG (gramAt D V)) →
      l.prod ∈ UG (gramAt D V) ∧ L l.prod = (l.map L).prod := by
    intro l hl
    induction l with
    | nil => exact ⟨fun τ => GlobalTheory.PointAtPlaceHom.one_mem_UH _, L1⟩
    | cons u l ih =>
      obtain ⟨i1, i2⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have hu := hl u List.mem_cons_self
      rw [List.prod_cons, List.map_cons, List.prod_cons, hmul _ hu _ i1, i2]
      exact ⟨fun τ => GlobalTheory.PointAtPlaceHom.mul_mem_UH (hu τ) (i1 τ), rfl⟩
  have hΘ : ∀ t : Fin N → ℝ,
      (List.ofFn fun i => (Pi.mulSingle (τs i) (NormedSpace.exp (t i • Xs i)) : D.what₂.Tau → Mt V.rank)).prod ∈
        UG (gramAt D V) ∧
      L (List.ofFn fun i => (Pi.mulSingle (τs i) (NormedSpace.exp (t i • Xs i)) : D.what₂.Tau → Mt V.rank)).prod =
        (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod := by
    intro t
    obtain ⟨i1, i2⟩ := hprod
      (List.ofFn fun i => (Pi.mulSingle (τs i) (NormedSpace.exp (t i • Xs i)) : D.what₂.Tau → Mt V.rank))
      (List.forall_mem_ofFn_iff.2 fun i => mulSingle_mem (exp_mem (hH _).2 (hX i) _))
    refine ⟨i1, ?_⟩
    rw [i2, List.map_ofFn]
    congr 2
    funext i
    exact (hat _ _ (exp_mem (hH _).2 (hX i) _)).symm
  refine ⟨N, τs, Xs, s, S, K, ar ⁻¹' W ∩ (fun g => g * (L (ar g))⁻¹) ⁻¹' U, hX, hs, hK,
    Filter.inter_mem (car.continuousAt.preimage_mem_nhds (by rwa [ar1]))
      (cL.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simp [ar1, L1]))), fun x hx => ?_⟩
  obtain ⟨f, hf, hf'⟩ := h (ar x) hx.1 (hmem x)
  obtain ⟨a, ha, u, hu, rfl⟩ := hdec x
  have e1 : ar (a * u) = ar u := funext fun τ => by
    show archM V (θ τ) (a * u) = archM V (θ τ) u
    have := GlobalTheory.PointAtPlaceHom.infMat_mul V (θ τ) a u
    have h1 : archM V (θ τ) a = 1 := GlobalTheory.Member.Arch.archM_of_one V _ ha
    exact this.trans (by
      change archM V (θ τ) a * archM V (θ τ) u = _
      rw [h1, Matrix.one_mul])
  have e2 : L (ar (a * u)) = u := by rw [e1]; exact hinv u hu
  have haU : a ∈ U := by
    have := hx.2
    simp only [Set.mem_preimage, e2, mul_inv_cancel_right] at this
    exact this
  refine ⟨f, a, haU, ha, fun t ht => ⟨(hf t ht).1, ?_⟩, hf'⟩
  rw [← (hΘ t).2, ← (hf t ht).2, hmul _ (hΘ _).1 _ (hmem _), (hΘ _).2, e2, hcomm a ha u hu, mul_assoc]
end GlobalTheory.SobLoc
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SobLoc
open scoped Classical
variable {D : D7}
theorem local_sobolev : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) → ∀ μ : Measure (GA D V), μ.IsHaarMeasure → ∃ (S : List (List (D.what₂.Tau × Mt V.rank))) (Ω : Set (GA D V)) (C : ℝ), (∀ l ∈ S, ∀ p ∈ l, p.2 ∈ lieAt V p.1) ∧ IsCompact Ω ∧ ∀ ψ : GA D V → ℂ, Continuous ψ → (∀ k ∈ U, k ∈ GfC V → ∀ g, ψ (g * k) = ψ g) → (∀ l : List (D.what₂.Tau × Mt V.rank), (∀ p ∈ l, p.2 ∈ lieAt V p.1) → Continuous (l.foldr (fun p f => Rder θ V p.1 p.2 f) ψ)) → (∀ (k : ℕ) (τs : Fin k → D.what₂.Tau) (Xs : Fin k → Mt V.rank), (∀ i, Xs i ∈ lieAt V (τs i)) → ∀ g, ContDiff ℝ ∞ fun t : Fin k → ℝ => ψ (g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod)) → ∀ y, ‖ψ y‖ ^ 2 ≤ C * (S.map fun l => ∫ x in Ω, ‖(l.foldr (fun p f => Rder θ V p.1 p.2 f) ψ) (y * x)‖ ^ 2 ∂μ).sum := by
  intro D θ V hθ U hU μ hμ
  have : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  obtain ⟨_, _, _⟩ := GlobalTheory.MemberAdelicTop.locallyCompact_secondCountable_t2 D V
  have : BorelSpace (GA D V) := ⟨rfl⟩
  obtain ⟨N, τs, Xs, s, S, K, W, hX, hs, hK, hW, h⟩ := exists_adelic_chart hθ V U hU
  obtain ⟨-, -, -, -, -, -, -, -, -, hH⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hθ
  obtain ⟨B, hB, hBW, hBc⟩ := local_compact_nhds hW
  have hc := fun i => oneP_spec hθ V (hH (τs i)).2 (hX i)
  have hΘ := GlobalTheory.continuous_prod_ofFn_curves N (fun i => oneP θ V (τs i) (Xs i)) fun i => (hc i).1
  obtain ⟨C₁, hC₁, h₁⟩ := GlobalTheory.T.le_mul_setIntegral_image2_of_forall_le_alt (GA D V) μ N _ (Metric.closedBall 0 S) B (K ^ N) hΘ
    (isCompact_closedBall _ _) hBc hB (pow_nonneg hK _)
  obtain ⟨C₂, hC₂, h₂⟩ := GlobalTheory.T.sq_norm_le_mul_of_iterated_one_parameter_integral_le (GA D V) N (fun i => oneP θ V (τs i) (Xs i)) s hs hc
  let w : List (Fin N) → List (D.what₂.Tau × Mt V.rank) := List.map fun i => (τs i, Xs i)
  have hw : ∀ l, ∀ p ∈ w l, p.2 ∈ lieAt V p.1 := fun l p hp => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    exact hX i
  refine ⟨(List.finite_length_le (Fin N) N).toFinset.toList.map w,
    Set.image2 (fun (t : Fin N → ℝ) b => (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod * b) (Metric.closedBall 0 S) B,
    C₂ * C₁, fun l hl => ?_, ?_, fun ψ _ hψ hcont hsm y => ?_⟩
  · obtain ⟨l', -, rfl⟩ := List.mem_map.1 hl
    exact hw l'
  · rw [← Set.image_prod]
    exact ((isCompact_closedBall _ _).prod hBc).image ((hΘ.comp continuous_fst).mul continuous_snd)
  rw [mul_assoc]
  let F : List (Fin N) → GA D V → ℂ := fun l => (w l).foldr (fun p f => Rder θ V p.1 p.2 f) ψ
  have hFc : ∀ l, Continuous (F l) := fun l => hcont _ (hw l)
  have hFk : ∀ l, ∀ a ∈ U, a ∈ GfC V → ∀ g, F l (g * a) = F l g := fun l a haU ha => foldr_inv ha (hψ a haU ha) _
  have hFd : ∀ l i x, HasDerivAt (fun t => F l (x * oneP θ V (τs i) (Xs i) t)) (F (i :: l) x) 0 := fun l i x =>
    (GlobalTheory.Mem.AutSpace.differentiable_oneP (foldr_smooth hsm _ (hw l)) (hX i) x 0).hasDerivAt
  refine h₂ F hFc hFd y _ fun l hl => ?_
  have hF : Continuous fun g => ‖F l (y * g)‖ ^ 2 :=
    ((hFc l).comp (continuous_const.mul continuous_id)).norm.pow 2
  refine (h₁ (fun g => ‖F l (y * g)‖ ^ 2) _ hF (fun g => sq_nonneg _) fun x hx => ?_).trans
    (mul_le_mul_of_nonneg_left ?_ hC₁)
  · obtain ⟨f, a, haU, ha, hf, hf'⟩ := h x (hBW hx)
    clear_value F
    refine GlobalTheory.T.setIntegral_le_pow_mul_setIntegral_of_expanding N _ _ K f
      (fun t => ‖F l (y * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod)‖ ^ 2)
      (fun t => ‖F l (y * ((List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod * x))‖ ^ 2)
      (isCompact_univ_pi fun _ => isCompact_Icc) (isCompact_closedBall _ _) hK
      (hF.comp hΘ) (hF.comp (hΘ.mul continuous_const)) (fun g => sq_nonneg _) (fun g => sq_nonneg _)
      (fun t ht => ⟨mem_closedBall_zero_iff.2 (hf t ht).1, le_of_eq ?_⟩) hf'
    rw [(hf t ht).2, ← mul_assoc, hFk l a haU ha]
  · refine List.single_le_sum (fun r hr => ?_) _ (List.mem_map.2 ⟨w l, List.mem_map.2 ⟨l, ?_, rfl⟩, rfl⟩)
    · obtain ⟨l', -, rfl⟩ := List.mem_map.1 hr
      exact integral_nonneg fun g => sq_nonneg _
    · simpa using hl
end GlobalTheory.SobLoc
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.local_sobolev_inequality_adelic_unitary : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) → ∀ μ : Measure (GA D V), μ.IsHaarMeasure → ∃ (S : List (List (D.what₂.Tau × Mt V.rank))) (Ω : Set (GA D V)) (C : ℝ), (∀ l ∈ S, ∀ p ∈ l, p.2 ∈ lieAt V p.1) ∧ IsCompact Ω ∧ ∀ ψ : GA D V → ℂ, Continuous ψ → (∀ k ∈ U, k ∈ GfC V → ∀ g, ψ (g * k) = ψ g) → (∀ l : List (D.what₂.Tau × Mt V.rank), (∀ p ∈ l, p.2 ∈ lieAt V p.1) → Continuous (l.foldr (fun p f => Rder θ V p.1 p.2 f) ψ)) → (∀ (k : ℕ) (τs : Fin k → D.what₂.Tau) (Xs : Fin k → Mt V.rank), (∀ i, Xs i ∈ lieAt V (τs i)) → ∀ g, ContDiff ℝ ∞ fun t : Fin k → ℝ => ψ (g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod)) → ∀ y, ‖ψ y‖ ^ 2 ≤ C * (S.map fun l => ∫ x in Ω, ‖(l.foldr (fun p f => Rder θ V p.1 p.2 f) ψ) (y * x)‖ ^ 2 ∂μ).sum := by
  first | exact @GlobalTheory.SobLoc.local_sobolev | exact GlobalTheory.SobLoc.local_sobolev | (intros; apply GlobalTheory.SobLoc.local_sobolev <;> assumption)
end
section
noncomputable section
namespace GlobalTheory.SmoothRep
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem exists_smooth_repr : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (ρ : GA D V →* (Lp ℂ 2 (nuQ V μ 𝓕) →L[ℂ] Lp ℂ 2 (nuQ V μ 𝓕))), FinPair V μ 𝓕 → IsReg V μ 𝓕 ρ → ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) → ∀ F, IsSmoothVector' θ V ρ F → (∀ k ∈ U, k ∈ GfC V → ρ k F = F) → ∃ ψ, Repr V μ 𝓕 F ψ ∧ IsAutFun V ψ ∧ (∀ (k : ℕ) (τs : Fin k → D.what₂.Tau) (Xs : Fin k → Mt V.rank), (∀ i, Xs i ∈ lieAt V (τs i)) → ∀ g, ContDiff ℝ ∞ fun t : Fin k → ℝ => ψ (g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod)) ∧ ∀ l : List (D.what₂.Tau × Mt V.rank), (∀ p ∈ l, p.2 ∈ lieAt V p.1) → Continuous (l.foldr (fun p f => Rder θ V p.1 p.2 f) ψ) ∧ Repr V μ 𝓕 (l.foldr (dL2 θ V ρ) F) (l.foldr (fun p f => Rder θ V p.1 p.2 f) ψ) := by
  intro D θ V hθ μ 𝓕 ρ hp hr U hU F hF hFU
  obtain ⟨_, _, _, _, _, -, _⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  have := hp.haar
  have := hp.right
  obtain ⟨N, τs, Xs, s, S, K, W, hX, hs, hK, hW, h⟩ := GlobalTheory.SobLoc.exists_adelic_chart hθ V U hU
  obtain ⟨-, -, -, -, -, -, -, -, -, hH⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hθ
  obtain ⟨B, hB, hBW, hBc⟩ := local_compact_nhds hW
  have hc := fun i => GlobalTheory.SobLoc.oneP_spec hθ V (hH (τs i)).2 (hX i)
  have hΘ := GlobalTheory.continuous_prod_ofFn_curves N (fun i => oneP θ V (τs i) (Xs i)) fun i => (hc i).1
  obtain ⟨C₁, hC₁, h₁⟩ := GlobalTheory.T.le_mul_setIntegral_image2_of_forall_le_alt (GA D V) μ N _ (Metric.closedBall 0 S) B (K ^ N) hΘ
    (isCompact_closedBall _ _) hBc hB (pow_nonneg hK _)
  have hΩ : IsCompact (Set.image2 (fun (t : Fin N → ℝ) b => (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod * b)
      (Metric.closedBall 0 S) B) := by
    rw [← Set.image_prod]
    exact ((isCompact_closedBall _ _).prod hBc).image ((hΘ.comp continuous_fst).mul continuous_snd)
  obtain ⟨-, huniq, -, -, hlin, -⟩ := GlobalTheory.HolDict.RepresentativeL2.repr_properties D V μ 𝓕 ρ hp hr
  obtain ⟨R, hR⟩ := exists_smooth_rep (μ := μ) (ι := fun (F : Lp ℂ 2 (nuQ V μ 𝓕)) x => F (autMk V x)) (ρ := ρ)
    (H := U ⊓ GfC V) (U := U) (A := {p : D.what₂.Tau × Mt V.rank | p.2 ∈ lieAt V p.1})
    (e := fun p => oneP θ V p.1 p.2) (qs := fun i => (τs i, Xs i))
    (fun C hC => by
      obtain ⟨m, hm⟩ := GlobalTheory.T.ncard_rationalPoints_translatedCompact_le_pow D θ V hθ C hC
      obtain ⟨c, hc⟩ := hm 1
      refine GlobalTheory.T.fundamental_domain_L2_bound (GA D V) μ (GQ V) 𝓕 hp.fd C hC (c * normInf θ V 1 ^ m) fun y => ?_
      simpa using hc 1 (one_mem _) y)
    (fun a v w => hlin v w _ _ a (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl))
    hr.iso hr.cont hr.val hU
    (fun y hy k hk => ⟨U.mul_mem (U.mul_mem (U.inv_mem hy) hk.1) hy,
      (MonoidHom.normal_ker (infHom V)).conj_mem' k hk.2 y⟩)
    (fun p hp => GlobalTheory.SobLoc.oneP_spec hθ V (hH p.1).2 hp)
    (fun p t k hk => GlobalTheory.PointAtPlaceHom.comm_of_mem V (GlobalTheory.PointAtPlaceHom.atTau_mem V _ _) hk.2)
    hX hs hΘ hΩ hC₁
    (fun f hf hf0 hfk => h₁ f _ hf hf0 fun x hx => by
      obtain ⟨φ, a, haU, ha, hφ, hφ'⟩ := h x (hBW hx)
      refine GlobalTheory.T.setIntegral_le_pow_mul_setIntegral_of_expanding N _ _ K φ (fun t => f (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod)
        (fun t => f ((List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod * x))
        (isCompact_univ_pi fun _ => isCompact_Icc) (isCompact_closedBall _ _) hK
        (hf.comp hΘ) (hf.comp (hΘ.mul continuous_const)) (fun g => hf0 _) (fun g => hf0 _)
        (fun t ht => ⟨mem_closedBall_zero_iff.2 (hφ t ht).1, le_of_eq ?_⟩) hφ'
      rw [(hφ t ht).2, hfk a ⟨haU, ha⟩])
  have hF' : Sm ρ {p : D.what₂.Tau × Mt V.rank | p.2 ∈ lieAt V p.1} (fun p => oneP θ V p.1 p.2) F :=
    fun k ps hps => hF k (fun i => (ps i).1) (fun i => (ps i).2) hps
  have hFU' : ∀ k ∈ U ⊓ GfC V, ρ k F = F := fun k hk => hFU k hk.1 hk.2
  obtain ⟨r1, r2, r3, -⟩ := hR F hF' hFU'
  have hR' : ∀ w, Sm ρ {p : D.what₂.Tau × Mt V.rank | p.2 ∈ lieAt V p.1} (fun p => oneP θ V p.1 p.2) w →
      (∀ k ∈ U ⊓ GfC V, ρ k w = w) → ∀ p : D.what₂.Tau × Mt V.rank, p.2 ∈ lieAt V p.1 →
      Sm ρ {p : D.what₂.Tau × Mt V.rank | p.2 ∈ lieAt V p.1} (fun p => oneP θ V p.1 p.2) (dL2 θ V ρ p w) ∧
      (∀ k ∈ U ⊓ GfC V, ρ k (dL2 θ V ρ p w) = dL2 θ V ρ p w) ∧ Rder θ V p.1 p.2 (R w) = R (dL2 θ V ρ p w) := by
    intro w i1 i2 p hp
    obtain ⟨j1, j2, j3⟩ := (hR w i1 i2).2.2.2 p hp
    unfold dL2 Rder
    refine ⟨?_, ?_, ?_⟩
    · convert j1
    · convert j2
    · funext x
      convert (j3 x).deriv
  have hw := foldr_rel (A := fun p : D.what₂.Tau × Mt V.rank => p.2 ∈ lieAt V p.1)
    (S := fun w => Sm ρ {p : D.what₂.Tau × Mt V.rank | p.2 ∈ lieAt V p.1} (fun p => oneP θ V p.1 p.2) w ∧
      ∀ k ∈ U ⊓ GfC V, ρ k w = w) (d := dL2 θ V ρ) (d' := fun p f => Rder θ V p.1 p.2 f) (R := R)
    (fun w i p hp => and_assoc.2 (hR' w i.1 i.2 p hp)) ⟨hF', hFU'⟩
  refine ⟨R F, r2, ⟨fun γ hγ g => ?_, ⟨U, hU, fun k hk hk' g => ?_⟩, r1⟩,
    fun k τs Xs hX g => r3 k (fun i => (τs i, Xs i)) hX g, fun l hl => ?_⟩
  · refine congrFun (huniq F (fun x => R F (γ * x)) (R F) (by fun_prop) r1 ?_ r2) g
    filter_upwards [(measurePreserving_mul_left μ γ).quasiMeasurePreserving.ae r2] with x hx
    rw [← hx]
    congr 1
    refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
    simpa using hγ
  · refine congrFun (huniq F (fun x => R F (x * k)) (R F) (by fun_prop) r1 ?_ r2) g
    filter_upwards [(measurePreserving_mul_right μ k).quasiMeasurePreserving.ae r2, hr.val k F] with x hx hx'
    rw [← hx, ← hx', hFU k hk hk']
  · obtain ⟨⟨i1, i2⟩, i3⟩ := hw l hl
    rw [i3]
    exact ⟨(hR _ i1 i2).1, (hR _ i1 i2).2.1⟩
end GlobalTheory.SmoothRep
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.smooth_vector_automorphic_derivatives : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (ρ : GA D V →* (Lp ℂ 2 (nuQ V μ 𝓕) →L[ℂ] Lp ℂ 2 (nuQ V μ 𝓕))), FinPair V μ 𝓕 → IsReg V μ 𝓕 ρ → ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) → ∀ F, IsSmoothVector' θ V ρ F → (∀ k ∈ U, k ∈ GfC V → ρ k F = F) → ∃ ψ, Repr V μ 𝓕 F ψ ∧ IsAutFun V ψ ∧ (∀ (k : ℕ) (τs : Fin k → D.what₂.Tau) (Xs : Fin k → Mt V.rank), (∀ i, Xs i ∈ lieAt V (τs i)) → ∀ g, ContDiff ℝ ∞ fun t : Fin k → ℝ => ψ (g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod)) ∧ ∀ l : List (D.what₂.Tau × Mt V.rank), (∀ p ∈ l, p.2 ∈ lieAt V p.1) → Continuous (l.foldr (fun p f => Rder θ V p.1 p.2 f) ψ) ∧ Repr V μ 𝓕 (l.foldr (dL2 θ V ρ) F) (l.foldr (fun p f => Rder θ V p.1 p.2 f) ψ) := by
  first | exact @GlobalTheory.SmoothRep.exists_smooth_repr | exact GlobalTheory.SmoothRep.exists_smooth_repr | (intros; apply GlobalTheory.SmoothRep.exists_smooth_repr <;> assumption)
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SobolevGrowth
variable {D : D7}
theorem pointwise_growth : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (ρ : GA D V →* (Lp ℂ 2 (nuQ V μ 𝓕) →L[ℂ] Lp ℂ 2 (nuQ V μ 𝓕))), FinPair V μ 𝓕 → IsReg V μ 𝓕 ρ → ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) → ∃ (N : ℕ) (S : List (List (D.what₂.Tau × Mt V.rank))), (∀ l ∈ S, ∀ p ∈ l, p.2 ∈ lieAt V p.1) ∧ ∀ x, ∃ C : ℝ, ∀ F ψ, IsSmoothVector' θ V ρ F → (∀ k ∈ U, k ∈ GfC V → ρ k F = F) → Continuous ψ → Repr V μ 𝓕 F ψ → ∀ u ∈ GinfC V, ‖ψ (x * u)‖ ≤ C * normInf θ V u ^ N * (S.map fun l => ‖l.foldr (dL2 θ V ρ) F‖).sum := by
  intro D θ V hθ μ 𝓕 ρ hp hρ U hU
  obtain ⟨S, Ω, C₁, hS, hΩ, hsob⟩ := GlobalTheory.T.local_sobolev_inequality_adelic_unitary D θ V hθ U hU μ hp.haar
  have hcount := GlobalTheory.T.ncard_rationalPoints_translatedCompact_le_pow D θ V hθ Ω hΩ
  refine hcount.elim fun N hN => ?_
  refine ⟨N, S, hS, fun x => ?_⟩
  refine (hN x).elim fun C₂ hC₂ => ?_
  refine ⟨√|C₁| * |C₂|, fun F ψ hF hlev hψ hr u hu => ?_⟩
  obtain ⟨ψ', hr', haut, hsm, hder⟩ := GlobalTheory.T.smooth_vector_automorphic_derivatives D θ V hθ μ 𝓕 ρ hp hρ U hU F hF hlev
  have e : ψ' = ψ := (GlobalTheory.T.bounded_automorphic_has_representative D V μ 𝓕 ρ hp hρ).2.1 F ψ' ψ haut.cont hψ hr' hr
  subst e
  have h1 := hsob ψ' hψ (fun k hk hk' => level_of_repr V hp hρ hψ hr (hlev k hk hk')) (fun l hl => (hder l hl).1) hsm (x * u)
  have h2 := fun l hl => integral_le_adelic V hp hΩ (x * u) _ (hC₂ u hu) _ _ (hder l (hS l hl)).1 (hder l (hS l hl)).2
  have h3 := le_of_sums S
    (fun l => ∫ o in Ω, ‖(l.foldr (fun p f => Rder θ V p.1 p.2 f) ψ') (x * u * o)‖ ^ 2 ∂μ)
    (fun l => ‖l.foldr (dL2 θ V ρ) F‖) ‖ψ' (x * u)‖ C₁ C₂ (normInf θ V u) N (normInf_nonneg θ V u)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun _ => norm_nonneg _) h1 h2
  exact h3
end GlobalTheory.SobolevGrowth
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D), IsInfFam θ → ∀ (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) (ρ : GA D V →* (Lp ℂ 2 (nuQ V μ 𝓕) →L[ℂ] Lp ℂ 2 (nuQ V μ 𝓕))), FinPair V μ 𝓕 → IsReg V μ 𝓕 ρ → ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) → ∃ (N : ℕ) (S : List (List (D.what₂.Tau × Mt V.rank))), (∀ l ∈ S, ∀ p ∈ l, p.2 ∈ lieAt V p.1) ∧ ∀ x, ∃ C : ℝ, ∀ F ψ, IsSmoothVector' θ V ρ F → (∀ k ∈ U, k ∈ GfC V → ρ k F = F) → Continuous ψ → Repr V μ 𝓕 F ψ → ∀ u ∈ GinfC V, ‖ψ (x * u)‖ ≤ C * normInf θ V u ^ N * (S.map fun l => ‖l.foldr (dL2 θ V ρ) F‖).sum := by
  first | exact @GlobalTheory.SobolevGrowth.pointwise_growth | exact GlobalTheory.SobolevGrowth.pointwise_growth | (intros; apply GlobalTheory.SobolevGrowth.pointwise_growth <;> assumption)
