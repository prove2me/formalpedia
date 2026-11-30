-- Prove2me | solution 1 for HitRunGaps.Spectral.KV.projection_cert
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:15.782327+00:00
-- url     : https://prove2.me/submissions/51d0ff12-d114-4a32-b68c-a809b9d8128d

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

namespace KVAux_projection_cert
open HitRunGaps.Spectral HitRunGaps.Spectral.KV HunterPDE.Shared

variable {n : ℕ} {K : Set (Space n)}

abbrev H (K : Set (Space n)) := PiLp 2 (fun _ : Fin n × Fin n => L2 K)

lemma one_le_inf : (∞ : WithTop ℕ∞) ≠ 0 := by simp

open Classical in
def L2of (K : Set (Space n)) (g : Space n → ℝ) : L2 K :=
  if h : MemLp g 2 (volume.restrict K) then h.toLp g else 0

lemma L2of_eq {g : Space n → ℝ} (h : MemLp g 2 (volume.restrict K)) :
    L2of K g = h.toLp g := by
  rw [L2of, dif_pos h]

lemma coe_L2of {g : Space n → ℝ} (h : MemLp g 2 (volume.restrict K)) :
    (L2of K g : Space n → ℝ) =ᵐ[volume.restrict K] g := by
  rw [L2of_eq h]; exact h.coeFn_toLp

lemma inner_L2of (a : L2 K) {g : Space n → ℝ} (h : MemLp g 2 (volume.restrict K)) :
    inner ℝ a (L2of K g) = ∫ x in K, a x * g x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coe_L2of h] with x hx
  simp [hx, mul_comm]

lemma L2of_zero : L2of K (0 : Space n → ℝ) = 0 := by
  rw [L2of_eq (MemLp.zero (p := 2) (μ := volume.restrict K))]
  exact MemLp.toLp_zero _

lemma L2of_add {a b : Space n → ℝ} (ha : MemLp a 2 (volume.restrict K))
    (hb : MemLp b 2 (volume.restrict K)) : L2of K (a + b) = L2of K a + L2of K b := by
  rw [L2of_eq (ha.add hb), L2of_eq ha, L2of_eq hb]
  exact MemLp.toLp_add ha hb

lemma L2of_smul (c : ℝ) {a : Space n → ℝ} (ha : MemLp a 2 (volume.restrict K)) :
    L2of K (c • a) = c • L2of K a := by
  rw [L2of_eq (ha.const_smul c), L2of_eq ha]
  exact MemLp.toLp_const_smul c ha

lemma test_pd {u : Space n → ℝ} (hu : IsTestFunction K u) (j : Fin n) :
    IsTestFunction K (partialDeriv u j) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((contDiff_infty_iff_fderiv.1 hu.1).2).clm_apply contDiff_const
  · exact hu.2.1.fderiv_apply ℝ _
  · exact (tsupport_fderiv_apply_subset ℝ _).trans hu.2.2

lemma test_memLp {u : Space n → ℝ} (hu : IsTestFunction K u) :
    MemLp u 2 (volume.restrict K) :=
  (hu.1.continuous.memLp_of_hasCompactSupport hu.2.1).restrict K

lemma test_zero_outside {u : Space n → ℝ} (hu : IsTestFunction K u) {x : Space n}
    (hx : x ∉ K) : u x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (hu.2.2 h))

lemma tf_zero : IsTestFunction K (0 : Space n → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

lemma tf_add {a b : Space n → ℝ} (ha : IsTestFunction K a) (hb : IsTestFunction K b) :
    IsTestFunction K (a + b) :=
  ⟨ha.1.add hb.1, ha.2.1.add hb.2.1, (tsupport_add a b).trans (Set.union_subset ha.2.2 hb.2.2)⟩

lemma tf_smul (c : ℝ) {a : Space n → ℝ} (ha : IsTestFunction K a) :
    IsTestFunction K (c • a) :=
  ⟨ha.1.const_smul c, ha.2.1.smul_left, (tsupport_smul_subset_right (fun _ => c) a).trans ha.2.2⟩

lemma pd_zero (j : Fin n) : partialDeriv (0 : Space n → ℝ) j = 0 := by
  funext x; simp [partialDeriv]

lemma pd_add {a b : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : Fin n) :
    partialDeriv (a + b) j = partialDeriv a j + partialDeriv b j := by
  funext x
  simp only [partialDeriv, Pi.add_apply]
  rw [fderiv_add ((ha.differentiable one_le_inf) x) ((hb.differentiable one_le_inf) x)]
  rfl

lemma pd_smul (c : ℝ) {a : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (j : Fin n) :
    partialDeriv (c • a) j = c • partialDeriv a j := by
  funext x
  simp only [partialDeriv, Pi.smul_apply]
  rw [fderiv_const_smul ((ha.differentiable one_le_inf) x) c]
  rfl

lemma ibp {a b : Space n → ℝ} (ha : IsTestFunction K a) (hb : IsTestFunction K b) (j : Fin n) :
    ∫ x, a x * partialDeriv b j x = - ∫ x, partialDeriv a j x * b x := by
  have hpa := test_pd ha j
  have hpb := test_pd hb j
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (hpa.1.continuous.mul hb.1.continuous).integrable_of_hasCompactSupport
      (hb.2.1.mul_left)
  · exact (ha.1.continuous.mul hpb.1.continuous).integrable_of_hasCompactSupport
      (ha.2.1.mul_right)
  · exact (ha.1.continuous.mul hb.1.continuous).integrable_of_hasCompactSupport
      (ha.2.1.mul_right)
  · intro x _; exact (ha.1.differentiable one_le_inf) x
  · intro x _; exact (hb.1.differentiable one_le_inf) x

lemma pd_pd_comm {v : Space n → ℝ} (hv : ContDiff ℝ ∞ v) (i j : Fin n) :
    partialDeriv (partialDeriv v i) j = partialDeriv (partialDeriv v j) i := by
  have h2 : ContDiff ℝ ∞ (fderiv ℝ v) := (contDiff_infty_iff_fderiv.1 hv).2
  have key : ∀ a b : Space n, ∀ x, fderiv ℝ (fun y => fderiv ℝ v y a) x b
      = fderiv ℝ (fderiv ℝ v) x b a := by
    intro a b x
    rw [fderiv_clm_apply ((h2.differentiable one_le_inf) x) (differentiableAt_const a)]
    simp
  funext x
  show fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single i 1)) x _ =
    fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single j 1)) x _
  rw [key, key]
  exact (hv.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)) _ _

lemma test_mul_integral {u v : Space n → ℝ} (hu : IsTestFunction K u) :
    ∫ x in K, u x * v x = ∫ x, u x * v x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by simp [test_zero_outside hu hx])

lemma swap {u v : Space n → ℝ} (hu : IsTestFunction K u) (hv : IsTestFunction K v)
    (i j : Fin n) :
    ∫ x in K, partialDeriv u j x * partialDeriv v i x =
      ∫ x in K, partialDeriv u i x * partialDeriv v j x := by
  rw [test_mul_integral (test_pd hu j), test_mul_integral (test_pd hu i)]
  have e1 := ibp (test_pd hv i) hu j
  have e2 := ibp (test_pd hv j) hu i
  rw [pd_pd_comm hv.1 i j] at e1
  have c1 : ∫ x, partialDeriv u j x * partialDeriv v i x =
      ∫ x, partialDeriv v i x * partialDeriv u j x := by
    congr 1; funext x; ring
  have c2 : ∫ x, partialDeriv u i x * partialDeriv v j x =
      ∫ x, partialDeriv v j x * partialDeriv u i x := by
    congr 1; funext x; ring
  rw [c1, c2, e1, e2]

lemma test_pd_integral {u : Space n → ℝ} (hu : IsTestFunction K u) (j : Fin n) :
    ∫ x in K, partialDeriv u j x = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => test_zero_outside (test_pd hu j) hx)]
  have i1 : Integrable (fun x => fderiv ℝ (fun _ : Space n => (1:ℝ)) x
      (EuclideanSpace.single j 1) * u x) := by simp
  have i2 : Integrable (fun x => (1:ℝ) * fderiv ℝ u x (EuclideanSpace.single j 1)) := by
    simp only [one_mul]
    exact (test_pd hu j).1.continuous.integrable_of_hasCompactSupport (test_pd hu j).2.1
  have i3 : Integrable (fun x => (1:ℝ) * u x) := by
    simp only [one_mul]
    exact hu.1.continuous.integrable_of_hasCompactSupport hu.2.1
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
    (fun x _ => differentiableAt_const _) (fun x _ => (hu.1.differentiable one_le_inf) x)
  simp at h
  exact h

lemma inner_L2of_test {u v : Space n → ℝ} (hu : IsTestFunction K u) (hv : IsTestFunction K v) :
    inner ℝ (L2of K u) (L2of K v) = ∫ x in K, u x * v x := by
  rw [inner_L2of _ (test_memLp hv)]
  refine integral_congr_ae ?_
  filter_upwards [coe_L2of (test_memLp hu)] with x hx
  rw [hx]

lemma pair_sum (c : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, (if i < j then c i j + c j i else 0) = ∑ i, ∑ j, c i j - ∑ i, c i i := by
  have e1 : ∀ i j : Fin n, (if i < j then c i j + c j i else 0) =
      (if i < j then c i j else 0) + (if i < j then c j i else 0) := by
    intro i j; split_ifs <;> simp
  have e2 : ∀ i j : Fin n, (if i < j then c i j else 0) + (if j < i then c i j else 0) =
      c i j - (if i = j then c i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp
    · simp [h, h.ne', not_lt_of_gt h]
  calc ∑ i, ∑ j, (if i < j then c i j + c j i else 0)
      = ∑ i, ∑ j, (if i < j then c i j else 0) + ∑ i, ∑ j, (if i < j then c j i else 0) := by
        simp_rw [e1, Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, (if i < j then c i j else 0) + ∑ i, ∑ j, (if j < i then c i j else 0) := by
        rw [Finset.sum_comm (f := fun i j => if i < j then c j i else 0)]
    _ = ∑ i, ∑ j, (c i j - (if i = j then c i j else 0)) := by
        rw [← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib, e2]
    _ = ∑ i, ∑ j, c i j - ∑ i, c i i := by
        simp [Finset.sum_sub_distrib]

end KVAux_projection_cert

namespace KVAux_projection_cert
open HitRunGaps.Spectral HitRunGaps.Spectral.KV HunterPDE.Shared

variable {n : ℕ} {K : Set (Space n)}

def IsTF (K : Set (Space n)) (φ : Fin n → Space n → ℝ) : Prop := ∀ i, IsTestFunction K (φ i)

def jac (K : Set (Space n)) (φ : Fin n → Space n → ℝ) : H K :=
  WithLp.toLp 2 (fun p => L2of K (partialDeriv (φ p.1) p.2))

lemma jac_apply (φ : Fin n → Space n → ℝ) (i j : Fin n) :
    jac K φ (i, j) = L2of K (partialDeriv (φ i) j) := rfl

lemma jac_zero : jac K (0 : Fin n → Space n → ℝ) = 0 := by
  refine PiLp.ext fun p => ?_
  rw [show jac K (0 : Fin n → Space n → ℝ) p = L2of K (partialDeriv (0 : Space n → ℝ) p.2)
    from rfl, pd_zero, L2of_zero]
  rfl

lemma jac_add {φ ψ : Fin n → Space n → ℝ} (hφ : IsTF K φ) (hψ : IsTF K ψ) :
    jac K (φ + ψ) = jac K φ + jac K ψ := by
  refine PiLp.ext fun p => ?_
  rw [PiLp.add_apply]
  show L2of K (partialDeriv (φ p.1 + ψ p.1) p.2) =
    L2of K (partialDeriv (φ p.1) p.2) + L2of K (partialDeriv (ψ p.1) p.2)
  rw [pd_add (hφ p.1).1 (hψ p.1).1, L2of_add (test_memLp (test_pd (hφ p.1) p.2))
    (test_memLp (test_pd (hψ p.1) p.2))]

lemma jac_smul (c : ℝ) {φ : Fin n → Space n → ℝ} (hφ : IsTF K φ) :
    jac K (c • φ) = c • jac K φ := by
  refine PiLp.ext fun p => ?_
  rw [PiLp.smul_apply]
  show L2of K (partialDeriv (c • φ p.1) p.2) = c • L2of K (partialDeriv (φ p.1) p.2)
  rw [pd_smul c (hφ p.1).1, L2of_smul c (test_memLp (test_pd (hφ p.1) p.2))]

def T (K : Set (Space n)) : Submodule ℝ (H K) where
  carrier := {V | ∃ φ, IsTF K φ ∧ jac K φ = V}
  add_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact ⟨φ + ψ, fun i => tf_add (hφ i) (hψ i), jac_add hφ hψ⟩
  zero_mem' := ⟨0, fun _ => tf_zero, jac_zero⟩
  smul_mem' := by
    rintro c _ ⟨φ, hφ, rfl⟩
    exact ⟨c • φ, fun i => tf_smul c (hφ i), jac_smul c hφ⟩

lemma jac_mem {φ : Fin n → Space n → ℝ} (hφ : IsTF K φ) :
    jac K φ ∈ (T K).topologicalClosure :=
  (T K).le_topologicalClosure ⟨φ, hφ, rfl⟩

lemma vanish_closure (Λ : H K → ℝ) (hΛ : Continuous Λ)
    (h : ∀ φ, IsTF K φ → Λ (jac K φ) = 0) :
    ∀ V ∈ (T K).topologicalClosure, Λ V = 0 := by
  intro V hV
  have hsub : ((T K : Submodule ℝ (H K)) : Set (H K)) ⊆ {V | Λ V = 0} := by
    intro W hW
    obtain ⟨φ, hφ, rfl⟩ := hW
    exact h φ hφ
  have hcl := closure_minimal hsub (isClosed_eq hΛ continuous_const)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hV
  exact hcl hV

lemma capp (p : Fin n × Fin n) : Continuous (fun V : H K => V p) := PiLp.continuous_apply 2 _ p

theorem main (hbdd : Bornology.IsBounded K) (f : L2 K) (hf : centered f) :
    ∃ U : Fin n → Fin n → L2 K, TestGradLimit U ∧
      inner ℝ f (tr U) = frob U ∧
      ‖tr U‖ ^ 2 + antiEnergy (skew U) = frob U ∧
      centered (f - tr U) ∧
      GradEqDiv (f - tr U) (skew U) := by
  classical
  set W := (T K).topologicalClosure with hW
  set F : H K := WithLp.toLp 2 (fun p => if p.1 = p.2 then f else 0) with hF
  set P : H K := W.starProjection F with hPdef
  have hPW : P ∈ W := W.starProjection_apply_mem F
  have riesz : ∀ V ∈ W, inner ℝ P V = ∑ i, inner ℝ f (V (i, i)) := by
    intro V hV
    have h0 := W.starProjection_inner_eq_zero F V hV
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [← h0, PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [hF]
    · intro j _ hji
      simp [hF, Ne.symm hji]
    · simp
  -- the quadratic identity
  have hquad : ∑ i, ∑ j, inner ℝ (P (i, j)) (P (j, i)) = ‖∑ i, P (i, i)‖ ^ 2 := by
    have := vanish_closure
      (fun V : H K => ∑ i, ∑ j, inner ℝ (V (i, j)) (V (j, i)) - ‖∑ i, V (i, i)‖ ^ 2)
      (by
        refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (capp (i, j)).inner (capp (j, i))).sub ?_
        exact (continuous_norm.comp (continuous_finsetSum _ fun i _ => capp (i, i))).pow 2)
      (by
        intro φ hφ
        simp only [jac_apply]
        rw [← real_inner_self_eq_norm_sq, sum_inner, sub_eq_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_L2of_test (test_pd (hφ i) j) (test_pd (hφ j) i),
          inner_L2of_test (test_pd (hφ i) i) (test_pd (hφ j) j), swap (hφ i) (hφ j) i j])
      P hPW
    simpa [sub_eq_zero] using this
  -- integral as inner product with the constant 1
  haveI : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hbdd.measure_lt_top.ne
  have hone : MemLp (fun _ : Space n => (1 : ℝ)) 2 (volume.restrict K) := memLp_const 1
  have hint : ∀ g : L2 K, ∫ x in K, g x = inner ℝ g (L2of K (fun _ => 1)) := by
    intro g; rw [inner_L2of g hone]; simp
  have htr0 : ∑ i, inner ℝ (P (i, i)) (L2of K (fun _ => 1)) = 0 := by
    refine vanish_closure (fun V : H K => ∑ i, inner ℝ (V (i, i)) (L2of K (fun _ => 1)))
      (continuous_finsetSum _ fun i _ => (capp (i, i)).inner continuous_const) ?_ P hPW
    intro φ hφ
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [jac_apply]
    rw [inner_L2of _ hone]
    rw [← test_pd_integral (hφ i) i]
    refine integral_congr_ae ?_
    filter_upwards [coe_L2of (test_memLp (test_pd (hφ i) i))] with x hx
    rw [hx, mul_one]
  refine ⟨fun i j => P (i, j), ?_, ?_, ?_, ?_, ?_⟩
  · -- TestGradLimit
    have hP : P ∈ closure ((T K : Submodule ℝ (H K)) : Set (H K)) := by
      rw [← Submodule.topologicalClosure_coe]; exact hPW
    obtain ⟨V, hVT, hVlim⟩ := mem_closure_iff_seq_limit.1 hP
    choose φ hφ hφV using hVT
    refine ⟨φ, fun k i => hφ k i, fun i j => ?_⟩
    have hnorm : Tendsto (fun k => ‖V k - P‖ₑ) atTop (𝓝 0) := by
      have h1 := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hVlim)
      simpa only [ENNReal.ofReal_zero, ofReal_norm] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
      (fun _ => bot_le) (fun k => ?_)
    have hm := test_memLp (test_pd (hφ k i) j)
    calc eLpNorm (fun x => partialDeriv (φ k i) j x - P (i, j) x) 2 (volume.restrict K)
        = ‖(V k - P) (i, j)‖ₑ := by
          rw [PiLp.sub_apply, ← hφV k, jac_apply, Lp.enorm_def]
          apply eLpNorm_congr_ae
          filter_upwards [coe_L2of hm, Lp.coeFn_sub (L2of K (partialDeriv (φ k i) j)) (P (i, j))]
            with x h1 h2
          rw [h2, Pi.sub_apply, h1]
      _ ≤ ‖V k - P‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ _)
  · -- ⟨f, tr U⟩ = frob U
    have hPP := riesz P hPW
    simp only [tr, frob]
    rw [inner_sum, ← hPP, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2,
      Fintype.sum_prod_type]
  · -- energy identity
    simp only [tr, frob, antiEnergy, skew]
    have e : ∀ i j : Fin n, (if i < j then ‖P (i, j) - P (j, i)‖ ^ 2 else 0) =
        if i < j then (‖P (i, j)‖ ^ 2 - inner ℝ (P (i, j)) (P (j, i))) +
          (‖P (j, i)‖ ^ 2 - inner ℝ (P (j, i)) (P (i, j))) else 0 := by
      intro i j
      split_ifs
      · rw [norm_sub_sq_real, real_inner_comm (P (j, i))]; ring
      · rfl
    simp_rw [e]
    rw [pair_sum (fun i j => ‖P (i, j)‖ ^ 2 - inner ℝ (P (i, j)) (P (j, i)))]
    simp only [real_inner_self_eq_norm_sq, sub_self, Finset.sum_const_zero, sub_zero,
      Finset.sum_sub_distrib]
    rw [hquad]; ring
  · -- centered
    unfold centered
    rw [hint, inner_sub_left, ← hint f, hf]
    simp only [tr]
    rw [sum_inner, htr0, sub_zero]
  · -- GradEqDiv
    intro φ hφ i
    have hD : ∀ j, MemLp (partialDeriv φ j) 2 (volume.restrict K) :=
      fun j => test_memLp (test_pd hφ j)
    rw [← inner_L2of _ (hD i)]
    rw [show (∑ j, ∫ x in K, skew (fun i j => P (i, j)) i j x * partialDeriv φ j x) =
        ∑ j, inner ℝ (skew (fun i j => P (i, j)) i j) (L2of K (partialDeriv φ j)) from
      Finset.sum_congr rfl fun j _ => (inner_L2of _ (hD j)).symm]
    -- (a) Riesz with the field φ placed in slot i
    set ψ : Fin n → Space n → ℝ := fun k => if k = i then φ else 0 with hψ
    have hψT : IsTF K ψ := by
      intro k
      by_cases h : k = i
      · simp only [hψ, h, if_true]; exact hφ
      · simp only [hψ, h, if_false]; exact tf_zero
    have hJ : ∀ k j, jac K ψ (k, j) = if k = i then L2of K (partialDeriv φ j) else 0 := by
      intro k j
      rw [jac_apply]
      by_cases h : k = i
      · simp [hψ, h]
      · simp [hψ, h, pd_zero, L2of_zero]
    have ha : ∑ j, inner ℝ (P (i, j)) (L2of K (partialDeriv φ j)) =
        inner ℝ f (L2of K (partialDeriv φ i)) := by
      have hR := riesz (jac K ψ) (jac_mem hψT)
      rw [PiLp.inner_apply, Fintype.sum_prod_type] at hR
      simp only [hJ] at hR
      have hL : ∑ k, ∑ j, inner ℝ (P (k, j))
          (if k = i then L2of K (partialDeriv φ j) else 0) =
          ∑ j, inner ℝ (P (i, j)) (L2of K (partialDeriv φ j)) := by
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
        simp
      have hRr : ∑ k, inner ℝ f (if k = i then L2of K (partialDeriv φ k) else 0) =
          inner ℝ f (L2of K (partialDeriv φ i)) := by
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
        simp
      rw [hL, hRr] at hR
      exact hR
    -- (b) the trace identity
    have hb : inner ℝ (∑ k, P (k, k)) (L2of K (partialDeriv φ i)) =
        ∑ j, inner ℝ (P (j, i)) (L2of K (partialDeriv φ j)) := by
      have := vanish_closure
        (fun V : H K => inner ℝ (∑ k, V (k, k)) (L2of K (partialDeriv φ i)) -
          ∑ j, inner ℝ (V (j, i)) (L2of K (partialDeriv φ j)))
        (by
          refine ((continuous_finsetSum _ fun k _ => capp (k, k)).inner continuous_const).sub ?_
          exact continuous_finsetSum _ fun j _ => (capp (j, i)).inner continuous_const)
        (by
          intro χ hχ
          simp only [jac_apply]
          rw [sum_inner, sub_eq_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_L2of_test (test_pd (hχ k) k) (test_pd hφ i),
            inner_L2of_test (test_pd (hχ k) i) (test_pd hφ k), swap (hχ k) hφ i k])
        P hPW
      simpa [sub_eq_zero] using this
    simp only [tr, skew, inner_sub_left, Finset.sum_sub_distrib]
    rw [ha, hb]

end KVAux_projection_cert

open HitRunGaps.Spectral HitRunGaps.Spectral.KV

theorem solution {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (f : L2 K) (hf : centered f) :
    ∃ U : Fin n → Fin n → L2 K, TestGradLimit U ∧
      inner ℝ f (tr U) = frob U ∧
      ‖tr U‖ ^ 2 + antiEnergy (skew U) = frob U ∧
      centered (f - tr U) ∧
      GradEqDiv (f - tr U) (skew U) :=
  KVAux_projection_cert.main hbdd f hf
