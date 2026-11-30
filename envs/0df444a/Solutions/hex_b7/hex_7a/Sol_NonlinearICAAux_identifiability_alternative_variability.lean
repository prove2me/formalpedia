-- Prove2me | solution 1 for NonlinearICAAux.identifiability_alternative_variability
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:58:22.976002+00:00
-- url     : https://prove2.me/submissions/5827c691-e828-4407-8f5c-e4be1d49a778

import Mathlib
import Definitions.hex_79.hex_2f.Def_NonlinearICAAux_Basic

open MeasureTheory
open scoped ENNReal

namespace NonlinearICAAux

theorem _root_.solution {n m : ℕ} (μ : Measure (Fin m → ℝ))
    [IsProbabilityMeasure μ] (q : Fin n → ℝ → (Fin m → ℝ) → ℝ) (f : (Fin n → ℝ) ≃ (Fin n → ℝ))
    (hM : IsAuxICAModel μ q f)
    (hq : ∀ i, ContDiff ℝ 3 (fun p : ℝ × (Fin m → ℝ) => q i p.1 p.2))
    (hvar : AltVariability q)
    (h : (Fin n → ℝ) ≃ (Fin n → ℝ)) (hh : IsC2Diffeo h) (ψ : Fin n → ℝ → (Fin m → ℝ) → ℝ)
    (hopt : ∀ x u, regFun ψ h x u = logRatio μ q f x u) :
    ∃ σ : Equiv.Perm (Fin n), ∃ φ : Fin n → ℝ → ℝ, (∀ i, Function.Bijective (φ i)) ∧
      ∀ x i, h x i = φ i (f.symm x (σ i)) := by
  have hjac : ∀ x, absJacDet f.symm x ≠ 0 := by
    intro x
    have hf : DifferentiableAt ℝ f (f.symm x) := (hM.1.1.differentiable (by simp)).differentiableAt
    have hfs : DifferentiableAt ℝ f.symm x := (hM.1.2.differentiable (by simp)).differentiableAt
    have hcomp : fderiv ℝ (f ∘ f.symm) x = (fderiv ℝ f (f.symm x)).comp (fderiv ℝ f.symm x) :=
      fderiv_comp x hf hfs
    have hid : (f : (Fin n → ℝ) → (Fin n → ℝ)) ∘ f.symm = id := funext f.apply_symm_apply
    rw [hid, fderiv_id] at hcomp
    have hdet := congr_arg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) =>
      LinearMap.det (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) hcomp
    change LinearMap.det LinearMap.id = LinearMap.det
      ((fderiv ℝ f (f.symm x) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
        (fderiv ℝ f.symm x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) at hdet
    rw [LinearMap.det_id, LinearMap.det_comp] at hdet
    rw [absJacDet, abs_ne_zero]
    intro h0
    rw [h0, mul_zero] at hdet
    exact one_ne_zero hdet
  have hmarg : ∀ s, margDensityS μ q s ≠ 0 := by
    intro s
    have hpos : 0 < margDensityS μ q s := by
      rw [margDensityS,
        integral_pos_iff_support_of_nonneg (fun u => Real.exp_nonneg _) (hM.2.2.2 s)]
      have hsupp : Function.support (fun u => Real.exp (condLogDensityS q s u)) = Set.univ :=
        Set.eq_univ_of_forall (fun u => Real.exp_ne_zero _)
      rw [hsupp, measure_univ]
      exact zero_lt_one
    exact ne_of_gt hpos
  have hlr (x : Fin n → ℝ) (u : Fin m → ℝ) : logRatio μ q f x u =
      condLogDensityS q (f.symm x) u - Real.log (margDensityS μ q (f.symm x)) := by
    unfold logRatio condDensityX margDensityX
    rw [Real.log_mul (Real.exp_ne_zero _) (hjac x), Real.log_exp,
      Real.log_mul (hmarg _) (hjac x)]
    ring
  let v := h.symm.trans f.symm
  have hv : IsC2Diffeo v := ⟨hM.1.2.comp hh.2, hh.1.comp hM.1.1⟩
  have hsep (y : Fin n → ℝ) (u : Fin m → ℝ) :
      ∑ i, ψ i (y i) u = ∑ i, q i (v y i) u - Real.log (margDensityS μ q (v y)) := by
    simpa [regFun, hlr, condLogDensityS, v] using hopt (h.symm y) u
  have h1 (i : Fin n) : ContDiff ℝ 2 (fun p : ℝ × (Fin m → ℝ) =>
      deriv (fun s => q i s p.2) p.1) := by
    let G := fun (p : ℝ × (Fin m → ℝ)) (s : ℝ) => q i s p.2
    have hG : ContDiff ℝ 3 (Function.uncurry G) :=
      (hq i).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact hG.fderiv_apply contDiff_fst (contDiff_const (c := (1 : ℝ))) (by decide)
  have h2 (i : Fin n) : ContDiff ℝ 1 (fun p : ℝ × (Fin m → ℝ) =>
      iteratedDeriv 2 (fun s => q i s p.2) p.1) := by
    let G := fun (p : ℝ × (Fin m → ℝ)) (s : ℝ) => deriv (fun t => q i t p.2) s
    have hG : ContDiff ℝ 2 (Function.uncurry G) :=
      (h1 i).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    exact hG.fderiv_apply contDiff_fst (contDiff_const (c := (1 : ℝ))) (by decide)
  classical
  suffices fac : ∃ τ : Equiv.Perm (Fin n), ∃ ν : Fin n → ℝ → ℝ,
      (∀ i, Function.Bijective (ν i)) ∧ ∀ y i, v y i = ν i (y (τ i)) by
    obtain ⟨τ, ν, hν, he⟩ := fac
    let e (i : Fin n) := Equiv.ofBijective (ν i) (hν i)
    refine ⟨τ.symm, fun i => (e (τ.symm i)).symm, fun i => (e (τ.symm i)).symm.bijective, ?_⟩
    intro x i
    apply (e (τ.symm i)).injective
    rw [Equiv.apply_symm_apply]
    simpa [e, v] using (he (h x) (τ.symm i)).symm
  suffices hrow : ∀ (y : Fin n → ℝ) (i j j' : Fin n), j ≠ j' →
      partialDeriv (fun y => v y i) j y * partialDeriv (fun y => v y i) j' y = 0 by
    have hv_diff : Differentiable ℝ v := hv.1.differentiable (by decide)
    have hvsym_diff : Differentiable ℝ v.symm := hv.2.differentiable (by decide)
    have hF_contDiff : ∀ i : Fin n, ContDiff ℝ 2 (fun y => v y i) := fun i =>
      (ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.comp hv.1
    have hF_diff : ∀ i : Fin n, Differentiable ℝ (fun y => v y i) := fun i =>
      (hF_contDiff i).differentiable (by decide)
    have hcont_pd : ∀ i j : Fin n, Continuous (fun y => partialDeriv (fun y => v y i) j y) := by
      intro i j
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp
        ((hF_contDiff i).continuous_fderiv (by decide))
    have hw_sum : ∀ w : Fin n → ℝ, w = ∑ k : Fin n, w k • Pi.single k (1 : ℝ) := by
      intro w
      ext m
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    have hfderiv_sum : ∀ (i : Fin n) (y w : Fin n → ℝ),
        fderiv ℝ (fun y => v y i) y w = ∑ k : Fin n, w k * partialDeriv (fun y => v y i) k y := by
      intro i y w
      conv_lhs => rw [hw_sum w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, partialDeriv]
    have hfderiv_proj : ∀ (i : Fin n) (y w : Fin n → ℝ),
        fderiv ℝ (fun y => v y i) y w = fderiv ℝ v y w i := by
      intro i y w
      have h1 : HasFDerivAt (fun y => v y i)
          ((ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ v y)) y :=
        (ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp y (hv_diff y).hasFDerivAt
      rw [h1.fderiv]
      rfl
    have hrow_nonempty : ∀ (y : Fin n → ℝ) (i : Fin n),
        ∃ j : Fin n, partialDeriv (fun y => v y i) j y ≠ 0 := by
      intro y i
      by_contra! hall
      have hcomp : HasFDerivAt (fun z => v (v.symm z))
          ((fderiv ℝ v (v.symm (v y))).comp (fderiv ℝ v.symm (v y))) (v y) :=
        (hv_diff (v.symm (v y))).hasFDerivAt.comp (v y) (hvsym_diff (v y)).hasFDerivAt
      have hid : HasFDerivAt (fun z => v (v.symm z))
          (ContinuousLinearMap.id ℝ (Fin n → ℝ)) (v y) := by
        have heq : (fun z => v (v.symm z)) = id := funext v.apply_symm_apply
        rw [heq]
        exact hasFDerivAt_id (v y)
      have hcomp_id := hcomp.unique hid
      rw [v.symm_apply_apply] at hcomp_id
      let w := fderiv ℝ v.symm (v y) (Pi.single i 1)
      have hw1 : fderiv ℝ v y w i = 1 := by
        have h2 : ((fderiv ℝ v y).comp (fderiv ℝ v.symm (v y))) (Pi.single i 1) =
            ContinuousLinearMap.id ℝ (Fin n → ℝ) (Pi.single i 1) :=
          congr_arg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L (Pi.single i 1)) hcomp_id
        simpa [w, Pi.single_eq_same] using congr_arg (fun z : Fin n → ℝ => z i) h2
      have hw0 : fderiv ℝ v y w i = 0 := by
        rw [← hfderiv_proj i y w, hfderiv_sum i y w]
        simp [hall]
      exact one_ne_zero (hw1.symm.trans hw0)
    have hcol_const : ∀ i : Fin n, ∃ j : Fin n, ∀ (y : Fin n → ℝ) (k : Fin n),
        k ≠ j → partialDeriv (fun y => v y i) k y = 0 := by
      intro i
      obtain ⟨j, hj0⟩ := hrow_nonempty 0 i
      refine ⟨j, fun y k hkj => ?_⟩
      let U : Set (Fin n → ℝ) := {z | partialDeriv (fun y => v y i) j z ≠ 0}
      let V : Set (Fin n → ℝ) := {z | ∃ m : Fin n, m ≠ j ∧ partialDeriv (fun y => v y i) m z ≠ 0}
      have hU_open : IsOpen U := isOpen_ne.preimage (hcont_pd i j)
      have hV_open : IsOpen V := by
        have hV_eq : V = ⋃ m : Fin n, ⋃ (_ : m ≠ j), {z | partialDeriv (fun y => v y i) m z ≠ 0} := by
          ext z
          simp [V]
        rw [hV_eq]
        exact isOpen_iUnion fun m => isOpen_iUnion fun _ => isOpen_ne.preimage (hcont_pd i m)
      have hUV_sub : (Set.univ : Set (Fin n → ℝ)) ⊆ U ∪ V := by
        intro z _
        obtain ⟨m, hm⟩ := hrow_nonempty z i
        by_cases hmj : m = j
        · left
          simpa [U, hmj] using hm
        · right
          exact ⟨m, hmj, hm⟩
      have hU_nonempty : (Set.univ ∩ U).Nonempty := ⟨0, Set.mem_univ 0, hj0⟩
      by_contra hky
      have hV_nonempty : (Set.univ ∩ V).Nonempty := ⟨y, Set.mem_univ y, ⟨k, hkj, hky⟩⟩
      obtain ⟨z, hz⟩ :=
        isPreconnected_univ U V hU_open hV_open hUV_sub hU_nonempty hV_nonempty
      rcases hz.2 with ⟨hzU, m, hmj, hzV⟩
      rcases mul_eq_zero.mp (hrow z i m j hmj) with hmz | hjz
      · exact hzV hmz
      · exact hzU hjz
    choose σ_fun hσ_fun using hcol_const
    let ν : Fin n → ℝ → ℝ := fun i t => v (Pi.single (σ_fun i) t) i
    have hν_eq : ∀ (y : Fin n → ℝ) (i : Fin n), v y i = ν i (y (σ_fun i)) := by
      intro y i
      let y' : Fin n → ℝ := Pi.single (σ_fun i) (y (σ_fun i))
      let d : Fin n → ℝ := y - y'
      have hdj : d (σ_fun i) = 0 := by
        simp [d, y', Pi.single_eq_same]
      have hd_fderiv : ∀ z : Fin n → ℝ, fderiv ℝ (fun z => v z i) z d = 0 := by
        intro z
        rw [hfderiv_sum i z d]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = σ_fun i
        · subst hk
          simp [hdj]
        · simp [hσ_fun i z k hk]
      let φ : ℝ → ℝ := fun t => v (y' + t • d) i
      have hφ_deriv : ∀ t : ℝ, HasDerivAt φ 0 t := by
        intro t
        have hγ : HasDerivAt (fun t : ℝ => y' + t • d) d t := by
          simpa [one_smul] using ((hasDerivAt_id t).smul_const d).const_add y'
        have hcomp := (hF_diff i (y' + t • d)).hasFDerivAt.comp_hasDerivAt t hγ
        rw [hd_fderiv (y' + t • d)] at hcomp
        exact hcomp
      have hφ_diff : Differentiable ℝ φ := fun t => (hφ_deriv t).differentiableAt
      have hφ_const := is_const_of_deriv_eq_zero hφ_diff (fun t => (hφ_deriv t).deriv) 1 0
      have hy'd : y' + (1 : ℝ) • d = y := by
        dsimp [d]
        rw [one_smul]
        abel
      have hφ1 : φ 1 = v y i := by
        dsimp [φ]
        rw [hy'd]
      have hφ0 : φ 0 = ν i (y (σ_fun i)) := by
        dsimp [φ, y', ν]
        rw [zero_smul, add_zero]
      exact hφ1.symm.trans (hφ_const.trans hφ0)
    have hσ_surj : Function.Surjective σ_fun := by
      intro j
      by_contra! hj
      have hv_eq : v (Pi.single j 1) = v 0 := by
        ext i
        rw [hν_eq (Pi.single j 1) i, hν_eq 0 i]
        have hne : σ_fun i ≠ j := hj i
        simp [Pi.single_eq_of_ne hne]
      have h10 : (Pi.single j 1 : Fin n → ℝ) j = (0 : Fin n → ℝ) j :=
        congr_fun (v.injective hv_eq) j
      simp [Pi.single_eq_same] at h10
    have hσ_bij : Function.Bijective σ_fun :=
      ⟨Finite.injective_iff_surjective.mpr hσ_surj, hσ_surj⟩
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σ_fun hσ_bij
    refine ⟨σ, ν, fun i => ⟨?_, ?_⟩, fun y i => hν_eq y i⟩
    · intro a b hab
      have hv_ab : v (Pi.single (σ i) a) = v (Pi.single (σ i) b) := by
        ext k
        rw [hν_eq (Pi.single (σ i) a) k, hν_eq (Pi.single (σ i) b) k]
        by_cases hki : k = i
        · subst hki
          simpa [σ, ν, Pi.single_eq_same] using hab
        · have hσ_ne : σ_fun k ≠ σ i := fun h => hki (hσ_bij.1 h)
          simp [Pi.single_eq_of_ne hσ_ne]
      have hab' := congr_fun (v.injective hv_ab) (σ i)
      simpa [Pi.single_eq_same] using hab'
    · intro t
      refine ⟨v.symm (fun _ => t) (σ i), ?_⟩
      have ht : v (v.symm (fun _ => t)) i = t := by
        rw [v.apply_symm_apply]
      exact (hν_eq (v.symm (fun _ => t)) i).symm.trans ht
  have hqs (a : Fin n) (u : Fin m → ℝ) : ContDiff ℝ 2 (fun s => q a s u) :=
    ((hq a).of_le (show (2 : WithTop ℕ∞) ≤ 3 by decide)).comp (contDiff_id.prodMk contDiff_const)
  let V := Fin n → ℝ
  have hc (i : Fin n) : ContDiff ℝ 2 (fun y => v y i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.comp hv.1
  have dp (F : V → ℝ) (g : ℝ → ℝ) (y : V) (j : Fin n)
      (hF : DifferentiableAt ℝ F y) (hg : DifferentiableAt ℝ g (F y)) :
      partialDeriv (fun z => g (F z)) j y = deriv g (F y) * partialDeriv F j y := by
    unfold partialDeriv
    change fderiv ℝ (g ∘ F) y _ = _
    rw [(hg.hasDerivAt.comp_hasFDerivAt y hF.hasFDerivAt).fderiv]
    rfl
  have ds (F : Fin n → V → ℝ) (y : V) (j : Fin n) (hF : ∀ i, DifferentiableAt ℝ (F i) y) :
      partialDeriv (fun z => ∑ i, F i z) j y = ∑ i, partialDeriv (F i) j y := by
    unfold partialDeriv
    rw [(HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hF i).hasFDerivAt)).fderiv]
    simp
  intro y i j k hjk
  obtain ⟨aidx, us, hli⟩ := hvar (v y)
  let u₀ : Fin m → ℝ := 0
  let D := fun (u : Fin m → ℝ) (a : Fin n) (s : ℝ) => q a s u - q a s u₀
  let P := fun (u : Fin m → ℝ) (a : Fin n) (s : ℝ) => ψ a s u - ψ a s u₀
  have hD u a : ContDiff ℝ 2 (D u a) := (hqs a u).sub (hqs a u₀)
  have heq u (z : V) : ∑ a, P u a (z a) = ∑ a, D u a (v z a) := by
    simp only [P, D, Finset.sum_sub_distrib, hsep]
    ring
  have hP u a : ContDiff ℝ 2 (P u a) := by
    let e := ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) a
    have hslice (t : ℝ) : P u a t =
        (∑ b, D u b (v (e t) b)) - ∑ b ∈ Finset.univ.erase a, P u b 0 := by
      have H := heq u (e t)
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at H
      have he : ∀ b ∈ Finset.univ.erase a, P u b (e t b) = P u b 0 := by
        intro b hb
        simp [e, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hb)]
      rw [Finset.sum_congr rfl he] at H
      simpa [e, Pi.single_eq_same] using eq_sub_of_add_eq' H
    rw [show P u a = _ from funext hslice]
    exact (ContDiff.sum fun b _ => (hD u b).comp ((hc b).comp e.contDiff)).sub contDiff_const
  have hfirst u (z : V) : deriv (P u j) (z j) =
      ∑ a, deriv (D u a) (v z a) * partialDeriv (fun z => v z a) j z := by
    have H := congrArg (fun F : V → ℝ => partialDeriv F j z) (funext (heq u))
    rw [ds, ds] at H
    · have hp (a : Fin n) : partialDeriv (fun z : V => P u a (z a)) j z =
            deriv (P u a) (z a) * (Pi.single j (1 : ℝ) : Fin n → ℝ) a := by
          rw [dp _ _ _ _ (differentiableAt_apply a z) ((hP u a).differentiable (by decide) _)]
          unfold partialDeriv
          rw [(hasFDerivAt_apply a z).fderiv]
          rfl
      have hd (a : Fin n) : partialDeriv (fun z => D u a (v z a)) j z = _ :=
        dp (fun z => v z a) (D u a) z j ((hc a).differentiable (by decide) z)
          ((hD u a).differentiable (by decide) _)
      have HE : deriv (P u j) (z j) = ∑ a, partialDeriv (fun x => D u a (v x a)) j z := by
        simpa [hp, Pi.single_apply] using H
      exact HE.trans (Finset.sum_congr rfl (fun a _ => hd a))
    · intro a
      exact ((hD u a).comp (hc a)).differentiable (by decide) z
    · intro a
      exact ((hP u a).comp (ContinuousLinearMap.proj (R := ℝ) a).contDiff).differentiable (by decide) z
  let A := fun a : Fin n => partialDeriv (partialDeriv (fun z => v z a) j) k y
  let B := fun a : Fin n => partialDeriv (fun z => v z a) j y * partialDeriv (fun z => v z a) k y
  let L : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ a : Fin n, (A a • LinearMap.proj (Sum.inl a) + B a • LinearMap.proj (Sum.inr a))
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_pi, two_mul])
  have hprod (F G : V → ℝ) (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) :
      partialDeriv (fun z => F z * G z) k y =
      F y * partialDeriv G k y + G y * partialDeriv F k y := by
    unfold partialDeriv
    change fderiv ℝ (F * G) y _ = _
    rw [(hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv]
    rfl
  have hpd a : Differentiable ℝ (partialDeriv (fun z => v z a) j) :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ) : Fin n → ℝ)).contDiff.comp
      ((hc a).fderiv_right (m := 1) (by decide))).differentiable (by decide)
  have hdD u a : Differentiable ℝ (deriv (D u a)) := by
    simpa only [iteratedDeriv_one] using (hD u a).differentiable_iteratedDeriv 1 (by decide)
  have eq0 u : ∑ a, (A a * deriv (D u a) (v y a) + B a * deriv (deriv (D u a)) (v y a)) = 0 := by
    have H := congrArg (fun F : V → ℝ => partialDeriv F k y) (funext (hfirst u))
    have hdP : Differentiable ℝ (deriv (P u j)) := by
      simpa only [iteratedDeriv_one] using (hP u j).differentiable_iteratedDeriv 1 (by decide)
    rw [dp _ _ _ _ (differentiableAt_apply j y) (hdP _), ds] at H
    · have hp0 : partialDeriv (fun z : V => z j) k y = 0 := by
        unfold partialDeriv
        rw [(hasFDerivAt_apply (𝕜 := ℝ) j y).fderiv]
        exact Pi.single_eq_of_ne hjk _
      rw [hp0, mul_zero] at H
      rw [H]
      apply Finset.sum_congr rfl
      intro a _
      rw [hprod (fun z => deriv (D u a) (v z a)) _ (((hdD u a).comp ((hc a).differentiable (by decide))) y) (hpd a y),
        dp _ _ _ _ ((hc a).differentiable (by decide) y) (hdD u a _)]
      dsimp [A, B]
      ring
    · intro a
      exact ((((hdD u a).comp ((hc a).differentiable (by decide))).mul (hpd a)) y)
  have hd1 u a s : deriv (D u a) s =
      deriv (fun t => q a t u) s - deriv (fun t => q a t u₀) s :=
    ((((hqs a u).differentiable (by decide) s).hasDerivAt).sub
      (((hqs a u₀).differentiable (by decide) s).hasDerivAt)).deriv
  have hdq u a : Differentiable ℝ (deriv (fun t => q a t u)) := by
    simpa only [iteratedDeriv_one] using (hqs a u).differentiable_iteratedDeriv 1 (by decide)
  have hd2 u a s : deriv (deriv (D u a)) s =
      deriv (deriv (fun t => q a t u)) s - deriv (deriv (fun t => q a t u₀)) s := by
    rw [show deriv (D u a) = _ from funext (hd1 u a)]
    exact ((hdq u a s).hasDerivAt.sub (hdq u₀ a s).hasDerivAt).deriv
  have hconstant (u : Fin m → ℝ) : L (wVec q (v y) u) = L (wVec q (v y) u₀) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    have H := eq0 u
    simp only [hd1, hd2] at H
    simpa [L, LinearMap.sum_apply, wVec, iteratedDeriv_succ, iteratedDeriv_zero] using H
  have hdcomp (a : Fin n ⊕ Fin n) : Differentiable ℝ (fun u => wVec q (v y) u a) := by
    cases a with
    | inl a => exact ((h1 a).comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
    | inr a => exact ((h2 a).comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
  let W := fun u => wVec q (v y) u
  have hdW : Differentiable ℝ W := differentiable_pi.mpr hdcomp
  have hker : Submodule.span ℝ (Set.range fun l => wAltVec q (v y) (us l) aidx) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    let u := us l
    let e : Fin m → ℝ := Pi.single aidx 1
    have hd : fderiv ℝ W u e = wAltVec q (v y) u aidx := by
      ext a
      have he := congrArg (fun F : (Fin m → ℝ) →L[ℝ] ℝ => F e) (fderiv_apply (hdW u) a)
      cases a <;> exact he.symm
    change L (wAltVec q (v y) u aidx) = 0
    rw [← hd]
    have H := (L.toContinuousLinearMap.hasFDerivAt.comp u (hdW u).hasFDerivAt).fderiv
    have E : L.toContinuousLinearMap ∘ W = fun _ => L (wVec q (v y) u₀) := funext hconstant
    rw [E, fderiv_fun_const] at H
    exact (congrArg (fun F : (Fin m → ℝ) →L[ℝ] ℝ => F e) H).symm
  rw [hspan] at hker
  have Hz : L (Pi.single (Sum.inr i) 1) = 0 := hker (by trivial)
  simpa [L, B, LinearMap.sum_apply, Pi.single_apply] using Hz

end NonlinearICAAux
