-- Prove2me | solution 1 for OffloadGNEP.Mono.hasFDerivAt_F_eq_JF
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:20:41.721247+00:00
-- url     : https://prove2.me/submissions/35037f18-d012-4f60-9e02-469fc6dd2ddb

import Mathlib
import Definitions.hex_ab.hex_e8.Def_OffloadGNEP_Mono_Setting

set_option autoImplicit false

open OffloadGNEP.Mono
open scoped Matrix

private theorem offload_sumTier (f : Tier → ℝ) :
    (∑ i, f i) = f .m + f .clet + f .cloud := by
  change (∑ i ∈ ({Tier.m, Tier.clet, Tier.cloud} : Finset Tier), f i) = _
  simp [add_assoc]

private theorem offload_recipSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hne : f x ≠ 0) :
    HasFDerivAt (fun y => (f y ^ 2)⁻¹) ((-2 / (f x) ^ 3) • f') x := by
  have hs : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-2 / (f x) ^ 3) (f x) := by
    convert (hasDerivAt_pow 2 (f x)).inv (pow_ne_zero 2 hne) using 1 <;>
      first | rfl | (field_simp [hne]; ring)
  exact hs.comp_hasFDerivAt x hf

theorem solution {N : ℕ} (P : Params N) (hA : P.AssumptionA) (hS : P.Standing)
    (x : Fin N → Tier → ℝ) (hm : ∀ u, P.alpha u * x u .m < 1) (hload : load P x < 1) :
    ∃ L : (Fin N → Tier → ℝ) →L[ℝ] (Fin N → Tier → ℝ), HasFDerivAt (F P) L x ∧
      ∀ (h : Fin N → Tier → ℝ) (u : Fin N) (i : Tier),
        L h u i = ∑ v, ∑ j, JF P x (u, i) (v, j) * h v j := by
  classical
  let ev (u : Fin N) (i : Tier) : (Fin N → Tier → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Tier => ℝ) i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Tier → ℝ) u)
  let ell : (Fin N → Tier → ℝ) →L[ℝ] ℝ :=
    (1 / (P.n : ℝ)) • ∑ v, P.delta v • ev v .clet
  let ellE (u : Fin N) : (Fin N → Tier → ℝ) →L[ℝ] ℝ :=
    (1 / (P.n : ℝ)) • ∑ v ∈ Finset.univ.erase u, P.delta v • ev v .clet
  have hev (u : Fin N) (i : Tier) :
      HasFDerivAt (fun y : Fin N → Tier → ℝ => y u i) (ev u i) x := by
    exact (ev u i).hasFDerivAt
  have hell : HasFDerivAt (load P) ell x := by
    convert ell.hasFDerivAt (x := x) using 1
    ext y
    simp [ell, ev, load, sum_apply]
  have hellE (u : Fin N) :
      HasFDerivAt (fun y : Fin N → Tier → ℝ =>
        (1 / (P.n : ℝ)) * ∑ v ∈ Finset.univ.erase u, P.delta v * y v .clet) (ellE u) x := by
    convert (ellE u).hasFDerivAt (x := x) using 1
    ext y
    simp [ellE, ev, sum_apply]
  have hD : HasFDerivAt (fun y => 1 - load P y) (-ell) x := hell.const_sub 1
  have hDne : 1 - load P x ≠ 0 := ne_of_gt (sub_pos.mpr hload)
  have hnne : (P.n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hS.1)
  have hcomponent (u : Fin N) (i : Tier) :
      ∃ A : (Fin N → Tier → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => F P y u i) A x ∧
        ∀ h, A h = ∑ v, ∑ j, JF P x (u, i) (v, j) * h v j := by
    cases i with
    | m =>
      have hden := ((hev u .m).const_mul (P.alpha u)).const_sub 1
      have hne : 1 - P.alpha u * x u .m ≠ 0 := ne_of_gt (sub_pos.mpr (hm u))
      refine ⟨P.alpha u • ((-2 / (1 - P.alpha u * x u .m) ^ 3) •
        (-(P.alpha u • ev u .m))), ?_, ?_⟩
      · simpa only [F, div_eq_mul_inv] using (offload_recipSq hden hne).const_mul (P.alpha u)
      · intro h
        simp [JF, offload_sumTier, ite_mul, ev, Au]
        ring
    | clet =>
      have hE := (hellE u).const_sub 1
      have hR := offload_recipSq hD hDne
      refine ⟨(P.delta u * (1 - (1 / (P.n : ℝ)) *
          ∑ v ∈ Finset.univ.erase u, P.delta v * x v .clet)) •
          ((-2 / (1 - load P x) ^ 3) • (-ell)) +
          ((1 - load P x) ^ 2)⁻¹ • (P.delta u • (-ellE u)), ?_, ?_⟩
      · simpa only [F, div_eq_mul_inv] using
          (((hE.const_mul (P.delta u)).fun_mul hR).const_add (P.beta u))
      · intro h
        have hsumx : (∑ v, P.delta v * x v .clet) =
            (∑ v ∈ Finset.univ.erase u, P.delta v * x v .clet) + P.delta u * x u .clet :=
          (Finset.sum_erase_add _ _ (Finset.mem_univ u)).symm
        have hsumh : (∑ v, P.delta v * h v .clet) =
            (∑ v ∈ Finset.univ.erase u, P.delta v * h v .clet) + P.delta u * h u .clet :=
          (Finset.sum_erase_add _ _ (Finset.mem_univ u)).symm
        have hEeq : 1 - (1 / (P.n : ℝ)) * ∑ v ∈ Finset.univ.erase u, P.delta v * x v .clet =
            (1 - load P x) + (1 / (P.n : ℝ)) * P.delta u * x u .clet := by
          rw [load, hsumx]
          ring
        have hsplit : (∑ v, (if u = v then Bu P x u else Buv P x u v) * h v .clet) =
            (∑ v ∈ Finset.univ.erase u, Buv P x u v * h v .clet) + Bu P x u * h u .clet := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
          simp only [if_pos rfl]
          congr 1
          exact Finset.sum_congr rfl fun v hv => by
            rw [if_neg (Ne.symm (Finset.mem_erase.mp hv).1)]
        have hBsum : (∑ v ∈ Finset.univ.erase u, Buv P x u v * h v .clet) =
            (1 / (P.n : ℝ) * P.delta u *
              (1 - load P x + 2 / (P.n : ℝ) * P.delta u * x u .clet) / (1 - load P x) ^ 3) *
              (∑ v ∈ Finset.univ.erase u, P.delta v * h v .clet) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by unfold Buv; ring
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.neg_apply, smul_eq_mul]
        simp only [JF, Matrix.of_apply, offload_sumTier, zero_mul, zero_add, add_zero]
        rw [hsplit, hBsum]
        simp only [ell, ellE, ContinuousLinearMap.smul_apply, sum_apply, smul_eq_mul,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ev]
        rw [hsumh]
        unfold Bu
        rw [hEeq]
        field_simp [hDne, hnne]
        <;> ring
    | cloud =>
      refine ⟨0, ?_, ?_⟩
      · exact hasFDerivAt_const (P.gamma u) x
      · intro h
        simp [JF]
  choose A hAder hAeq using hcomponent
  refine ⟨ContinuousLinearMap.pi (fun u => ContinuousLinearMap.pi (A u)), ?_, ?_⟩
  · exact hasFDerivAt_pi.mpr fun u => hasFDerivAt_pi.mpr fun i => hAder u i
  · intro h u i
    exact hAeq u i h
