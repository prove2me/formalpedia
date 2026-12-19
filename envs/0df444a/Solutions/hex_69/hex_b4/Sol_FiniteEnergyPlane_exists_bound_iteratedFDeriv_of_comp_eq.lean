-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bound_iteratedFDeriv_of_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T14:55:54.322855+00:00
-- url     : https://prove2.me/submissions/dac8bb47-7990-491c-9828-f47a800036f6

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Nat

/-- pointwise Faà di Bruno bound -/
theorem sec_comp_bound {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {X : E → F} {q : E} {k : ℕ} {C D : ℝ} (hf : ContDiffAt ℝ k f (X q))
    (hX : ContDiffAt ℝ k X q) (hC : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f (X q)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i X q‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (fun y => f (X y)) q‖ ≤ k ! * C * D ^ k := by
  have h1 : ∀ᶠ y in 𝓝 (X q), ContDiffAt ℝ k f y := hf.eventually (by simp)
  obtain ⟨V, hVs, hV, hqV⟩ := _root_.mem_nhds_iff.1 h1
  have h2 : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ k X y ∧ X y ∈ V :=
    (hX.eventually (by simp)).and (hX.continuousAt.preimage_mem_nhds (hV.mem_nhds hqV))
  obtain ⟨U, hUs, hU, hqU⟩ := _root_.mem_nhds_iff.1 h2
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := k) (N := k) (g := f) (f := X)
    (s := U) (t := V) (fun y hy => (show ContDiffAt ℝ k f y from hVs hy).contDiffWithinAt)
    (fun y hy => (show ContDiffAt ℝ k X y ∧ X y ∈ V from hUs hy).1.contDiffWithinAt) le_rfl hV.uniqueDiffOn hU.uniqueDiffOn
    (fun y hy => (show ContDiffAt ℝ k X y ∧ X y ∈ V from hUs hy).2) hqU (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hV hqV]; exact hC i hi)
    (fun i hi1 hi => by rw [iteratedFDerivWithin_of_isOpen i hU hqU]; exact hD i hi1 hi)
  rwa [iteratedFDerivWithin_of_isOpen k hU hqU] at key

theorem sec_prod_bound {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {x : E} {k : ℕ} {K : ℝ} (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k g x) (h1 : ‖iteratedFDeriv ℝ k f x‖ ≤ K)
    (h2 : ‖iteratedFDeriv ℝ k g x‖ ≤ K) :
    ‖iteratedFDeriv ℝ k (fun y => (f y, g y)) x‖ ≤ K := by
  rw [iteratedFDeriv_prodMk hf hg le_rfl, ContinuousMultilinearMap.opNorm_prod]
  exact max_le h1 h2

theorem sec_compact_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (Q : Set X) (hQ : IsCompact Q)
    (hg : ∀ p ∈ Q, ContDiffAt ℝ ∞ g p) (n : ℕ) :
    ∃ M : ℝ, ∀ p ∈ Q, ∀ k ≤ n, ‖iteratedFDeriv ℝ k g p‖ ≤ M := by
  have hk : ∀ k : ℕ, ∃ M : ℝ, ∀ p ∈ Q, ‖iteratedFDeriv ℝ k g p‖ ≤ M := fun k =>
    hQ.exists_bound_of_continuousOn fun p hp =>
      ((hg p hp).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
  choose M hM using hk
  refine ⟨∑ k ∈ Finset.range (n + 1), |M k|, fun p hp k hk => ?_⟩
  refine (hM k p hp).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))

/-- `(A, L) ↦ L ∘ A⁻¹`. -/
noncomputable def secInv (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : (E →L[ℝ] F) × (E →L[ℝ] G)) : F →L[ℝ] G := p.2.comp p.1.inverse

section
variable (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem secInv_contDiffAt (A : E →L[ℝ] F) (L : E →L[ℝ] G) (hA : Function.Bijective A) :
    ContDiffAt ℝ ∞ (secInv E F G) (A, L) := by
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 hA.1)
    (LinearMap.range_eq_top.2 hA.2)
  have he : (e : E →L[ℝ] F) = A := by ext x; rfl
  have h0 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → F →L[ℝ] E) A := by
    rw [← he]; exact contDiffAt_map_inverse e
  have h1 : ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] F) × (E →L[ℝ] G) => p.1.inverse) (A, L) :=
    ContDiffAt.comp (A, L) (g := ContinuousLinearMap.inverse)
      (f := fun p : (E →L[ℝ] F) × (E →L[ℝ] G) => p.1) h0 contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] F) × (E →L[ℝ] G) => p.2) (A, L) := contDiffAt_snd
  exact ContDiffAt.clm_comp h2 h1

def secQ (K : ℝ) : Set ((E →L[ℝ] F) × (E →L[ℝ] G)) :=
  (closedBall 0 K ×ˢ closedBall 0 K) ∩ {p | ∀ v, ‖v‖ ≤ K * ‖p.1 v‖}

theorem secQ_compact [FiniteDimensional ℝ G] (K : ℝ) : IsCompact (secQ E F G K) := by
  haveI := FiniteDimensional.proper ℝ (E →L[ℝ] F)
  haveI := FiniteDimensional.proper ℝ (E →L[ℝ] G)
  refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right ?_
  simp only [setOf_forall]
  refine isClosed_iInter fun v => isClosed_le continuous_const ?_
  exact continuous_const.mul (continuous_fst.clm_apply continuous_const).norm

/-- `(A, L) ↦ L ∘ A⁻¹` has bounded derivatives on bounded sets of uniformly invertible `A`. -/
theorem sec_inv_bound [FiniteDimensional ℝ G] (n : ℕ) (K : ℝ) :
    ∃ M : ℝ, ∀ (A : E →L[ℝ] F) (L : E →L[ℝ] G), Function.Bijective A →
      ‖A‖ ≤ K → ‖L‖ ≤ K → (∀ v, ‖v‖ ≤ K * ‖A v‖) →
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k (secInv E F G) (A, L)‖ ≤ M := by
  by_cases hd : Module.finrank ℝ E = Module.finrank ℝ F
  swap
  · refine ⟨0, fun A L hA => absurd ?_ hd⟩
    exact (LinearEquiv.ofBijective (A : E →ₗ[ℝ] F) hA).finrank_eq
  obtain ⟨M, hM⟩ := sec_compact_bound (secInv E F G) (secQ E F G K) (secQ_compact E F G K)
    (fun p hp => by
      have hinj : Function.Injective p.1 := (injective_iff_map_eq_zero _).2 fun v hv => by
        have := hp.2 v
        rw [hv, norm_zero, mul_zero] at this
        exact norm_le_zero_iff.1 this
      exact secInv_contDiffAt E F G p.1 p.2 ⟨hinj,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (p.1 : E →ₗ[ℝ] F)) hd).1 hinj⟩) n
  refine ⟨M, fun A L hA hAK hLK hlow => hM (A, L) ?_⟩
  exact ⟨⟨mem_closedBall_zero_iff.2 hAK, mem_closedBall_zero_iff.2 hLK⟩, hlow⟩
end

theorem exists_bound_iteratedFDeriv_of_comp_eq_aux {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (n : ℕ) : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (K : ℝ),
    ∃ M : ℝ, ∀ (P : E → F) (B : E → G) (V : F → G) (x : E), ContDiffAt ℝ n P x →
      ContDiffAt ℝ n B x → ContDiffAt ℝ n V (P x) → (∀ᶠ y in 𝓝 x, V (P y) = B y) →
      Function.Bijective (fderiv ℝ P x) → (∀ v, ‖v‖ ≤ K * ‖fderiv ℝ P x v‖) →
      (∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k P x‖ ≤ K ∧ ‖iteratedFDeriv ℝ k B x‖ ≤ K) →
      ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k V (P x)‖ ≤ M := by
  induction n with
  | zero => exact fun K => ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ k h1 h2 => by omega⟩
  | succ n ih =>
    intro G _ _ _ K
    obtain ⟨M₁, hM₁⟩ := sec_inv_bound E F G n K
    set K₁ : ℝ := max K 1 with hK₁
    set K₂ : ℝ := max K (∑ k ∈ Finset.range (n + 1), (k ! : ℝ) * |M₁| * K₁ ^ k) with hK₂
    obtain ⟨M₂, hM₂⟩ := ih (G := F →L[ℝ] G) K₂
    refine ⟨max |M₁| M₂, fun P B V x hP hB hV hPB hbij hlow hbd k hk1 hk => ?_⟩
    have hn1 : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hle1 : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hdP : ContDiffAt ℝ n (fderiv ℝ P) x := hP.fderiv_right (by norm_cast)
    have hdB : ContDiffAt ℝ n (fderiv ℝ B) x := hB.fderiv_right (by norm_cast)
    have hdV : ContDiffAt ℝ n (fderiv ℝ V) (P x) := hV.fderiv_right (by norm_cast)
    have hP1 : ‖fderiv ℝ P x‖ ≤ K := by
      have := (hbd 1 le_rfl (by omega)).1; rwa [norm_iteratedFDeriv_one] at this
    have hB1 : ‖fderiv ℝ B x‖ ≤ K := by
      have := (hbd 1 le_rfl (by omega)).2; rwa [norm_iteratedFDeriv_one] at this
    have hgb := hM₁ (fderiv ℝ P x) (fderiv ℝ B x) hbij hP1 hB1 hlow
    have hgs := secInv_contDiffAt E F G (fderiv ℝ P x) (fderiv ℝ B x) hbij
    set B' : E → F →L[ℝ] G := fun y => secInv E F G (fderiv ℝ P y, fderiv ℝ B y) with hB'
    have hbij' : ∀ᶠ y in 𝓝 x, Function.Bijective (fderiv ℝ P y) := by
      have hc : ContinuousAt (fderiv ℝ P) x := hdP.continuousAt
      let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective (fderiv ℝ P x)
        (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
      have he : (e : E →L[ℝ] F) = fderiv ℝ P x := by ext x; rfl
      filter_upwards [hc.preimage_mem_nhds (by rw [← he]; exact ContinuousLinearEquiv.nhds e)]
        with y hy
      obtain ⟨e', he'⟩ := hy
      rw [← he']; exact e'.bijective
    have hVB : ∀ᶠ y in 𝓝 x, fderiv ℝ V (P y) = B' y := by
      have h1 := hP.eventually (by simp)
      have h2 := hP.continuousAt.eventually (hV.eventually (by simp))
      filter_upwards [h1, h2, hPB.eventually_nhds, hbij'] with y hy1 hy2 hy3 hy4
      have h3 : fderiv ℝ B y = (fderiv ℝ V (P y)).comp (fderiv ℝ P y) := by
        rw [← (show (fun y => V (P y)) =ᶠ[𝓝 y] B from hy3).fderiv_eq]
        exact fderiv_comp y (hy2.differentiableAt hn1) (hy1.differentiableAt hn1)
      let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective (fderiv ℝ P y)
        (LinearMap.ker_eq_bot.2 hy4.1) (LinearMap.range_eq_top.2 hy4.2)
      have he : (e : E →L[ℝ] F) = fderiv ℝ P y := by ext x; rfl
      show _ = (fderiv ℝ B y).comp (fderiv ℝ P y).inverse
      rw [h3, ← he, ContinuousLinearMap.inverse_equiv]
      ext v
      simp
    have hB's : ContDiffAt ℝ n B' x :=
      ContDiffAt.comp x (g := secInv E F G) (f := fun y => (fderiv ℝ P y, fderiv ℝ B y))
        (hgs.of_le (by exact_mod_cast le_top)) (hdP.prodMk hdB)
    have hB'b : ∀ j ≤ n, ‖iteratedFDeriv ℝ j B' x‖ ≤ (j ! : ℝ) * |M₁| * K₁ ^ j := by
      intro j hj
      have hjn : (j : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hj
      refine sec_comp_bound (f := secInv E F G) (X := fun y => (fderiv ℝ P y, fderiv ℝ B y))
        (hgs.of_le (by exact_mod_cast le_top)) ((hdP.prodMk hdB).of_le hjn)
        (fun i hi => (hgb i (hi.trans hj)).trans (le_abs_self _)) (fun i hi1 hi => ?_)
      have hin : (i : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hi.trans hj
      have hb := hbd (i + 1) (by omega) (by omega)
      rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv] at hb
      refine (sec_prod_bound (hdP.of_le hin) (hdB.of_le hin) hb.1 hb.2).trans ?_
      exact (le_max_left K 1).trans (le_self_pow₀ (le_max_right _ _) (by omega))
    obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
    · rw [norm_iteratedFDeriv_one, hVB.self_of_nhds]
      have := hB'b 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at this
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one] at this
      exact this.trans (le_max_left _ _)
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      refine (hM₂ P B' (fderiv ℝ V) x (hP.of_le (by exact_mod_cast Nat.le_succ n)) hB's hdV hVB
        hbij (fun v => (hlow v).trans ?_) (fun i hi1 hi => ⟨?_, ?_⟩) j (by omega)
        (by omega)).trans (le_max_right _ _)
      · gcongr; exact le_max_left _ _
      · exact (hbd i hi1 (by omega)).1.trans (le_max_left _ _)
      · refine (hB'b i hi).trans (le_trans ?_ (le_max_right _ _))
        exact Finset.single_le_sum (f := fun k => (k ! : ℝ) * |M₁| * K₁ ^ k)
          (fun k _ => by positivity) (Finset.mem_range.2 (by omega))

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

theorem solution {E F G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (n : ℕ) (K : ℝ) :
    ∃ M : ℝ, ∀ (P : E → F) (B : E → G) (V : F → G) (x : E), ContDiffAt ℝ n P x →
      ContDiffAt ℝ n B x → ContDiffAt ℝ n V (P x) → (∀ᶠ y in 𝓝 x, V (P y) = B y) →
      Function.Bijective (fderiv ℝ P x) → (∀ v, ‖v‖ ≤ K * ‖fderiv ℝ P x v‖) →
      (∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k P x‖ ≤ K ∧ ‖iteratedFDeriv ℝ k B x‖ ≤ K) →
      ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k V (P x)‖ ≤ M :=
  exists_bound_iteratedFDeriv_of_comp_eq_aux n K
