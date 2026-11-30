-- Prove2me | solution 1 for HitRunGaps.Spectral.lemma_1_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:11.059571+00:00
-- url     : https://prove2.me/submissions/bd2f2b6d-a071-461c-a7e8-f1d86d9e577a

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section
open HitRunGaps.Spectral HitRunGaps.Spectral.KV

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

end KVAux_projection_cert

namespace KVAux_V
variable {n : ℕ}

open HunterPDE.Shared (partialDeriv)

lemma pd_eq (u : Space n → ℝ) (i : Fin n) (x : Space n) :
    partialDeriv u i x = fderiv ℝ u x (EuclideanSpace.single i 1) := rfl

lemma pd_contDiff {u : Space n → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ (partialDeriv u i) := by
  have : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact this.clm_apply contDiff_const

lemma pd_hasCompactSupport {u : Space n → ℝ} (hu : HasCompactSupport u) (i : Fin n) :
    HasCompactSupport (partialDeriv u i) :=
  hu.fderiv_apply (𝕜 := ℝ) _

lemma tsupport_pd_subset (u : Space n → ℝ) (i : Fin n) :
    tsupport (partialDeriv u i) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport u)
  intro x hx
  by_contra h
  apply hx
  have : u =ᶠ[𝓝 x] 0 := by
    rw [← notMem_tsupport_iff_eventuallyEq]; exact h
  simp [pd_eq, this.fderiv_eq]

lemma pd_swap {u : Space n → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin n) (x : Space n) :
    partialDeriv (partialDeriv u j) i x = partialDeriv (partialDeriv u i) j x := by
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hs : IsSymmSndFDerivAt ℝ u x := hu.contDiffAt.isSymmSndFDerivAt (by simpa using h2)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := 1) (by rw [one_add_one_eq_two]; exact h2)).differentiable one_ne_zero) x
  show fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
    fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simp [hs (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)]

lemma ibp {a b : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (j : Fin n) :
    ∫ x, a x * partialDeriv b j x = - ∫ x, partialDeriv a j x * b x := by
  have hac : Continuous a := ha.continuous
  have hbc' : Continuous b := hb.continuous
  have hpa : Continuous (partialDeriv a j) := (pd_contDiff ha j).continuous
  have hpb : Continuous (partialDeriv b j) := (pd_contDiff hb j).continuous
  have h1 := ha.differentiable (by simp)
  have h2 := hb.differentiable (by simp)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (v := EuclideanSpace.single j 1)
    ((hpa.mul hbc').integrable_of_hasCompactSupport hbc.mul_left)
    ((hac.mul hpb).integrable_of_hasCompactSupport (pd_hasCompactSupport hbc j).mul_left)
    ((hac.mul hbc').integrable_of_hasCompactSupport hbc.mul_left)
    (fun x _ => h1 x) (fun x _ => h2 x)

lemma test_swap {a b : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (i j : Fin n) :
    ∫ x, partialDeriv a j x * partialDeriv b i x = ∫ x, partialDeriv a i x * partialDeriv b j x := by
  have e1 : ∫ x, partialDeriv a j x * partialDeriv b i x
      = ∫ x, partialDeriv b i x * partialDeriv a j x := by
    congr 1; ext x; ring
  have e2 : ∫ x, partialDeriv a i x * partialDeriv b j x
      = ∫ x, partialDeriv b j x * partialDeriv a i x := by
    congr 1; ext x; ring
  rw [e1, e2, ibp (pd_contDiff hb i) ha hac j, ibp (pd_contDiff hb j) ha hac i]
  congr 2; ext x; rw [pd_swap hb]

lemma memLp_test {a : Space n → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) (K : Set (Space n)) :
    MemLp a 2 (volume.restrict K) :=
  (ha.memLp_of_hasCompactSupport hac).restrict K

lemma inner_toLp {K : Set (Space n)} {a b : Space n → ℝ} (ha : MemLp a 2 (volume.restrict K))
    (hb : MemLp b 2 (volume.restrict K)) (hsupp : ∀ x, x ∉ K → a x = 0) :
    inner ℝ (ha.toLp a) (hb.toLp b) = ∫ x, a x * b x := by
  rw [MeasureTheory.L2.inner_def]
  have : (fun x => inner ℝ ((ha.toLp a : L2 K) x) ((hb.toLp b : L2 K) x)) =ᵐ[volume.restrict K]
      fun x => a x * b x := by
    filter_upwards [MemLp.coeFn_toLp ha, MemLp.coeFn_toLp hb] with x h1 h2
    rw [h1, h2]; simp [mul_comm]
  rw [integral_congr_ae this]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hsupp x hx])

lemma frob_algebra {K : Set (Space n)} (U : Fin n → Fin n → L2 K)
    (h : ∑ i, ∑ j, inner ℝ (U i j) (U j i) = ‖tr U‖ ^ 2) :
    frob U = ‖tr U‖ ^ 2 + antiEnergy (skew U) := by
  have split : ∀ F : Fin n → Fin n → ℝ, ∑ i, ∑ j, F i j =
      (∑ i, ∑ j, if i < j then F i j else 0) + (∑ i, ∑ j, if j < i then F i j else 0)
        + ∑ i, F i i := by
    intro F
    have : ∀ i j, F i j = (if i < j then F i j else 0) + (if j < i then F i j else 0)
        + (if i = j then F i j else 0) := by
      intro i j
      rcases lt_trichotomy i j with hij | hij | hij
      · simp [hij, hij.ne, not_lt_of_gt hij]
      · subst hij; simp
      · simp [hij, hij.ne', not_lt_of_gt hij]
    calc ∑ i, ∑ j, F i j = ∑ i, ∑ j, ((if i < j then F i j else 0) + (if j < i then F i j else 0)
        + (if i = j then F i j else 0)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => this i j
      _ = _ := by
          simp only [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
  have flip : ∀ F : Fin n → Fin n → ℝ, (∑ i, ∑ j, if i < j then F j i else 0)
      = ∑ i, ∑ j, if j < i then F i j else 0 := by
    intro F; rw [Finset.sum_comm]
  have hA : antiEnergy (skew U) = (∑ i, ∑ j, if i < j then ‖U i j‖ ^ 2 else 0)
      + (∑ i, ∑ j, if j < i then ‖U i j‖ ^ 2 else 0)
      - 2 * ∑ i, ∑ j, if i < j then inner ℝ (U i j) (U j i) else 0 := by
    rw [← flip (fun i j => ‖U i j‖ ^ 2), Finset.mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    unfold antiEnergy skew
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [norm_sub_sq_real]; ring
    · ring
  have hI := split (fun i j => inner ℝ (U i j) (U j i))
  have hsym : (∑ i, ∑ j, if j < i then inner ℝ (U i j) (U j i) else 0)
      = ∑ i, ∑ j, if i < j then inner ℝ (U i j) (U j i) else 0 := by
    rw [← flip]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm]
  have hF := split (fun i j => ‖U i j‖ ^ 2)
  simp only [real_inner_self_eq_norm_sq] at hI
  unfold frob
  rw [hF, hA, ← h, hI, hsym]
  ring

lemma trace_identity_test {K : Set (Space n)} (φ : Fin n → Space n → ℝ)
    (hφ : ∀ i, HunterPDE.Shared.IsTestFunction K (φ i)) :
    ∑ i, ∑ j, inner ℝ
        ((memLp_test (pd_contDiff (hφ i).1 j).continuous (pd_hasCompactSupport (hφ i).2.1 j) K).toLp
          (partialDeriv (φ i) j))
        ((memLp_test (pd_contDiff (hφ j).1 i).continuous (pd_hasCompactSupport (hφ j).2.1 i) K).toLp
          (partialDeriv (φ j) i))
      = ‖∑ i, (memLp_test (pd_contDiff (hφ i).1 i).continuous
          (pd_hasCompactSupport (hφ i).2.1 i) K).toLp (partialDeriv (φ i) i)‖ ^ 2 := by
  have hs : ∀ i j x, x ∉ K → partialDeriv (φ i) j x = 0 := fun i j x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx ((hφ i).2.2 (tsupport_pd_subset _ _ h)))
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_toLp _ _ (hs i j), inner_toLp _ _ (hs i i)]
  exact test_swap (hφ i).1 (hφ i).2.1 (hφ j).1 i j

lemma frob_identity {K : Set (Space n)} (U : Fin n → Fin n → L2 K) (hU : TestGradLimit U) :
    frob U = ‖tr U‖ ^ 2 + antiEnergy (skew U) := by
  apply frob_algebra
  obtain ⟨φ, hφ, hlim⟩ := hU
  let J : ℕ → Fin n → Fin n → L2 K := fun k i j =>
    (memLp_test (pd_contDiff (hφ k i).1 j).continuous (pd_hasCompactSupport (hφ k i).2.1 j) K).toLp
      (partialDeriv (φ k i) j)
  have hJ : ∀ i j, Tendsto (fun k => J k i j) atTop (𝓝 (U i j)) := by
    intro i j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have : ∀ k, ‖J k i j - U i j‖ = (eLpNorm (fun x => HunterPDE.Shared.partialDeriv (φ k i) j x
        - U i j x) 2 (volume.restrict K)).toReal := by
      intro k
      rw [Lp.norm_def]
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (J k i j) (U i j), MemLp.coeFn_toLp
        (memLp_test (pd_contDiff (hφ k i).1 j).continuous (pd_hasCompactSupport (hφ k i).2.1 j) K)]
        with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    simp_rw [this]
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim i j)
    exact h0
  let F : (Fin n → Fin n → L2 K) → ℝ := fun V =>
    ∑ i, ∑ j, inner ℝ (V i j) (V j i) - ‖∑ i, V i i‖ ^ 2
  have hF0 : ∀ k, F (J k) = 0 := by
    intro k
    simp only [F, sub_eq_zero]
    exact trace_identity_test (φ k) (hφ k)
  have hFlim : Tendsto (fun k => F (J k)) atTop (𝓝 (F U)) := by
    simp only [F]
    refine Tendsto.sub (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hJ i j).inner (hJ j i)) ?_
    exact ((tendsto_finsetSum _ fun i _ => hJ i i).norm).pow 2
  have : F U = 0 := tendsto_nhds_unique hFlim (by simp [hF0])
  simp only [F, sub_eq_zero] at this
  simpa [tr] using this

lemma flatMap_single_nil {n : ℕ} (i : Fin n) (l : List (Fin n)) (hi : i ∉ l) :
    l.flatMap (fun j => List.replicate ((Pi.single i 1 : Fin n → ℕ) j) j) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro x hx
  have hxi : x ≠ i := fun h => hi (h ▸ hx)
  simp [Pi.single_eq_of_ne hxi]

lemma flatMap_single {n : ℕ} (i : Fin n) (l : List (Fin n)) (hnd : l.Nodup) (hi : i ∈ l) :
    l.flatMap (fun j => List.replicate ((Pi.single i 1 : Fin n → ℕ) j) j) = [i] := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons]
    rcases List.nodup_cons.1 hnd with ⟨ha, hnd'⟩
    by_cases hai : a = i
    · subst hai
      rw [flatMap_single_nil a l ha]
      simp
    · have hil : i ∈ l := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h.symm hai
        · exact h
      rw [ih hnd' hil, Pi.single_eq_of_ne hai]
      simp

lemma multiDeriv_single {n : ℕ} (φ : Space n → ℝ) (i : Fin n) :
    HunterPDE.Shared.multiDeriv φ (Pi.single i 1) = HunterPDE.Shared.partialDeriv φ i := by
  unfold HunterPDE.Shared.multiDeriv HunterPDE.Shared.multiIndexList
  rw [flatMap_single i _ (List.nodup_finRange n) (List.mem_finRange i)]
  rfl

lemma memLp_of_continuous {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K)
    (F : Space n → ℝ) (hF : Continuous F) : MemLp F 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hbdd.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hF.continuousOn
  refine MemLp.of_bound hF.aestronglyMeasurable C ?_
  exact ae_restrict_of_forall_mem hopen.measurableSet (fun x hx => hC x (subset_closure hx))

lemma weak_smooth {n : ℕ} {K : Set (Space n)}
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (i : Fin n) (φ : Space n → ℝ)
    (hφ : HunterPDE.Shared.IsTestFunction K φ) :
    ∫ x in K, HunterPDE.Shared.partialDeriv g i x * φ x =
      -∫ x in K, g x * HunterPDE.Shared.partialDeriv φ i x := by
  obtain ⟨hφs, hφc, hφK⟩ := hφ
  have hφ0 : ∀ x, x ∉ K → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφK h))
  have hdφ0 : ∀ x, x ∉ K → HunterPDE.Shared.partialDeriv φ i x = 0 := fun x hx => by
    simp [HunterPDE.Shared.partialDeriv, fderiv_of_notMem_tsupport ℝ (fun h => hx (hφK h))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hφ0 x hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hdφ0 x hx])]
  have hgc : Continuous (fun x => fderiv ℝ g x (EuclideanSpace.single i 1)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ1 : ContDiff ℝ 1 φ := hφs.of_le (by exact_mod_cast le_top)
  have hφd : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
    (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := g) (g := φ) (v := EuclideanSpace.single i 1)
    ((hgc.mul hφs.continuous).integrable_of_hasCompactSupport (hφc.mul_left))
    ((hg.continuous.mul hφd).integrable_of_hasCompactSupport ((hφc.fderiv_apply (𝕜 := ℝ) _).mul_left))
    ((hg.continuous.mul hφs.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ => hg.differentiable one_ne_zero x) (fun x _ => hφ1.differentiable one_ne_zero x)
  simp only [HunterPDE.Shared.partialDeriv]
  linarith

lemma testGradLimit_seq {K : Set (Space n)} {U : Fin n → Fin n → L2 K} (hU : TestGradLimit U) :
    ∃ φ : ℕ → Fin n → Space n → ℝ, ∃ hφ : ∀ k i, HunterPDE.Shared.IsTestFunction K (φ k i),
      ∀ i j, Tendsto (fun k => (memLp_test (pd_contDiff (hφ k i).1 j).continuous
        (pd_hasCompactSupport (hφ k i).2.1 j) K).toLp (partialDeriv (φ k i) j)) atTop (𝓝 (U i j)) := by
  obtain ⟨φ, hφ, hlim⟩ := hU
  refine ⟨φ, hφ, fun i j => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have : ∀ k, ‖(memLp_test (pd_contDiff (hφ k i).1 j).continuous
        (pd_hasCompactSupport (hφ k i).2.1 j) K).toLp (partialDeriv (φ k i) j) - U i j‖ =
      (eLpNorm (fun x => HunterPDE.Shared.partialDeriv (φ k i) j x
        - U i j x) 2 (volume.restrict K)).toReal := by
    intro k
    rw [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub ((memLp_test (pd_contDiff (hφ k i).1 j).continuous
        (pd_hasCompactSupport (hφ k i).2.1 j) K).toLp (partialDeriv (φ k i) j)) (U i j),
      MemLp.coeFn_toLp
      (memLp_test (pd_contDiff (hφ k i).1 j).continuous (pd_hasCompactSupport (hφ k i).2.1 j) K)]
      with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  simp_rw [this]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim i j)

lemma inner_toLp_right {K : Set (Space n)} (g : L2 K) {b : Space n → ℝ}
    (hb : MemLp b 2 (volume.restrict K)) :
    inner ℝ g (hb.toLp b) = ∫ x in K, g x * b x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hb] with x h2
  rw [h2]; simp [mul_comm]

lemma integral_pd_zero {b : Space n → ℝ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (j : Fin n) : ∫ x, partialDeriv b j x = 0 := by
  have h := ibp (a := fun _ => (1 : ℝ)) contDiff_const hb hbc j
  have h0 : partialDeriv (fun _ : Space n => (1 : ℝ)) j = fun _ => 0 := by
    funext x; simp [pd_eq]
  simpa [h0] using h

lemma isTest_zero (K : Set (Space n)) : HunterPDE.Shared.IsTestFunction K (0 : Space n → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

lemma isTest_single {K : Set (Space n)} {φ : Space n → ℝ}
    (hφ : HunterPDE.Shared.IsTestFunction K φ) (i k : Fin n) :
    HunterPDE.Shared.IsTestFunction K (if k = i then φ else 0) := by
  by_cases h : k = i
  · simpa [h] using hφ
  · simpa [h] using isTest_zero K

def testH1 {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)] (χ : Space n → ℝ) (hχ : HunterPDE.Shared.IsTestFunction K χ) :
    H1 K where
  val := (memLp_test hχ.1.continuous hχ.2.1 K).toLp χ
  grad k := (memLp_test (pd_contDiff hχ.1 k).continuous (pd_hasCompactSupport hχ.2.1 k) K).toLp
    (partialDeriv χ k)
  weak k := by
    refine ⟨IntegrableOn.locallyIntegrableOn ((Lp.memLp _).integrable one_le_two),
      IntegrableOn.locallyIntegrableOn ((Lp.memLp _).integrable one_le_two), fun ψ hψ => ?_⟩
    rw [multiDeriv_single]
    have hs : (∑ j, (Pi.single k 1 : Fin n → ℕ) j) = 1 := by
      rw [Finset.sum_pi_single']; simp
    rw [hs, pow_one]
    have e1 : ∫ x in K, ((memLp_test (pd_contDiff hχ.1 k).continuous
        (pd_hasCompactSupport hχ.2.1 k) K).toLp (partialDeriv χ k) : L2 K) x * ψ x
        = ∫ x in K, partialDeriv χ k x * ψ x := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_test (pd_contDiff hχ.1 k).continuous
        (pd_hasCompactSupport hχ.2.1 k) K)] with x h; rw [h]
    have e2 : ∫ x in K, ((memLp_test hχ.1.continuous hχ.2.1 K).toLp χ : L2 K) x
        * HunterPDE.Shared.partialDeriv ψ k x = ∫ x in K, χ x * partialDeriv ψ k x := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_test hχ.1.continuous hχ.2.1 K)] with x h; rw [h]
    rw [e1, e2, weak_smooth χ (hχ.1.of_le (by exact_mod_cast le_top)) k ψ hψ]
    ring

lemma testH1_zeroTrace {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)] (χ : Space n → ℝ)
    (hχ : HunterPDE.Shared.IsTestFunction K χ) : ZeroTrace (testH1 χ hχ) := by
  refine ⟨fun _ => χ, fun _ => hχ, ?_, fun i => ?_⟩
  · have : eLpNorm (fun x => χ x - ((testH1 χ hχ).val : L2 K) x) 2 (volume.restrict K) = 0 := by
      rw [eLpNorm_congr_ae (g := 0)]
      · simp
      · filter_upwards [MemLp.coeFn_toLp (memLp_test hχ.1.continuous hχ.2.1 K)] with x h
        simp only [testH1] at *; rw [h]; simp
    simp only [this]; exact tendsto_const_nhds
  · have : eLpNorm (fun x => partialDeriv χ i x - ((testH1 χ hχ).grad i : L2 K) x) 2
        (volume.restrict K) = 0 := by
      rw [eLpNorm_congr_ae (g := 0)]
      · simp
      · filter_upwards [MemLp.coeFn_toLp (memLp_test (pd_contDiff hχ.1 i).continuous
          (pd_hasCompactSupport hχ.2.1 i) K)] with x h
        simp only [testH1] at *; rw [h]; simp
    simp only [this]; exact tendsto_const_nhds

def testV {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)] (φ : Space n → ℝ) (hφ : HunterPDE.Shared.IsTestFunction K φ)
    (i : Fin n) : V K :=
  ⟨fun k => testH1 (if k = i then φ else 0) (isTest_single hφ i k),
    fun k => testH1_zeroTrace _ _⟩

lemma testV_grad {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)] (φ : Space n → ℝ) (hφ : HunterPDE.Shared.IsTestFunction K φ)
    (i : Fin n) (g : L2 K) (k j : Fin n) :
    inner ℝ g (((testV φ hφ i).val k).grad j) =
      if k = i then ∫ x in K, g x * partialDeriv φ j x else 0 := by
  simp only [testV, testH1]
  rw [inner_toLp_right]
  by_cases h : k = i
  · subst h; simp
  · rw [if_neg h]
    simp [h, pd_eq]

lemma inner_div_testV {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)]
    (φ : Space n → ℝ) (hφ : HunterPDE.Shared.IsTestFunction K φ) (i : Fin n) (g : L2 K) :
    inner ℝ g (divergence (testV φ hφ i)) = ∫ x in K, g x * partialDeriv φ i x := by
  unfold divergence
  rw [inner_sum]
  simp_rw [testV_grad]
  simp

lemma fieldPair_testV {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)]
    (φ : Space n → ℝ) (hφ : HunterPDE.Shared.IsTestFunction K φ) (i : Fin n) (u : V K) :
    fieldPair u (testV φ hφ i) = ∑ j, ∫ x in K, ((u.val i).grad j : L2 K) x * partialDeriv φ j x := by
  unfold fieldPair
  simp_rw [testV_grad]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma testGradLimit_V {K : Set (Space n)} (u : V K) :
    TestGradLimit (fun i j => (u.val i).grad j) := by
  choose φ hφ h1 h2 using fun i => u.property i
  exact ⟨fun k i => φ i k, fun k i => hφ i k, fun i j => h2 i j⟩

lemma div_swap_identity {K : Set (Space n)} (U : Fin n → Fin n → L2 K) (hU : TestGradLimit U)
    (φ : Space n → ℝ) (hφ : HunterPDE.Shared.IsTestFunction K φ) (i : Fin n) :
    ∑ k, inner ℝ (U k k) ((memLp_test (pd_contDiff hφ.1 i).continuous
        (pd_hasCompactSupport hφ.2.1 i) K).toLp (partialDeriv φ i))
      = ∑ j, inner ℝ (U j i) ((memLp_test (pd_contDiff hφ.1 j).continuous
        (pd_hasCompactSupport hφ.2.1 j) K).toLp (partialDeriv φ j)) := by
  obtain ⟨ψ, hψ, hJ⟩ := testGradLimit_seq hU
  have hs : ∀ m k j x, x ∉ K → partialDeriv (ψ m k) j x = 0 := fun m k j x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx ((hψ m k).2.2 (tsupport_pd_subset _ _ h)))
  let F : (Fin n → Fin n → L2 K) → ℝ := fun V =>
    ∑ k, inner ℝ (V k k) ((memLp_test (pd_contDiff hφ.1 i).continuous
        (pd_hasCompactSupport hφ.2.1 i) K).toLp (partialDeriv φ i))
      - ∑ j, inner ℝ (V j i) ((memLp_test (pd_contDiff hφ.1 j).continuous
        (pd_hasCompactSupport hφ.2.1 j) K).toLp (partialDeriv φ j))
  have hF0 : ∀ m, F (fun k j => (memLp_test (pd_contDiff (hψ m k).1 j).continuous
        (pd_hasCompactSupport (hψ m k).2.1 j) K).toLp (partialDeriv (ψ m k) j)) = 0 := by
    intro m
    simp only [F, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_toLp _ _ (hs m k k), inner_toLp _ _ (hs m k i)]
    exact test_swap (hψ m k).1 (hψ m k).2.1 hφ.1 i k
  have hlim : Tendsto (fun m => F (fun k j => (memLp_test (pd_contDiff (hψ m k).1 j).continuous
        (pd_hasCompactSupport (hψ m k).2.1 j) K).toLp (partialDeriv (ψ m k) j))) atTop (𝓝 (F U)) := by
    simp only [F]
    exact Tendsto.sub (tendsto_finsetSum _ fun k _ => (hJ k k).inner tendsto_const_nhds)
      (tendsto_finsetSum _ fun j _ => (hJ j i).inner tendsto_const_nhds)
  have : F U = 0 := tendsto_nhds_unique hlim (by simp [hF0])
  simpa [F, sub_eq_zero] using this

lemma integral_eq_inner_one {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)] (g : L2 K) :
    ∫ x in K, g x = inner ℝ g ((memLp_const (1 : ℝ)).toLp (fun _ : Space n => (1 : ℝ))) := by
  rw [inner_toLp_right]; simp

lemma integral_trace_zero {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)]
    (U : Fin n → Fin n → L2 K) (hU : TestGradLimit U) (k : Fin n) :
    inner ℝ (U k k) ((memLp_const (1 : ℝ)).toLp (fun _ : Space n => (1 : ℝ))) = 0 := by
  obtain ⟨ψ, hψ, hJ⟩ := testGradLimit_seq hU
  have hs : ∀ m x, x ∉ K → partialDeriv (ψ m k) k x = 0 := fun m x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx ((hψ m k).2.2 (tsupport_pd_subset _ _ h)))
  have h0 : ∀ m, inner ℝ ((memLp_test (pd_contDiff (hψ m k).1 k).continuous
        (pd_hasCompactSupport (hψ m k).2.1 k) K).toLp (partialDeriv (ψ m k) k))
        ((memLp_const (1 : ℝ)).toLp (fun _ : Space n => (1 : ℝ))) = 0 := by
    intro m
    rw [inner_toLp _ _ (hs m)]
    simpa using integral_pd_zero (hψ m k).1 (hψ m k).2.1 k
  exact tendsto_nhds_unique ((hJ k k).inner tendsto_const_nhds)
    (tendsto_const_nhds.congr (fun m => (h0 m).symm))

lemma friedrichs {Ω : Set (Space n)} {c : Space n} {R : ℝ} (hΩ : Ω ⊆ Metric.closedBall c R)
    (i0 : Fin n) {φ : Space n → ℝ} (hφ : HunterPDE.Shared.IsTestFunction Ω φ) :
    ∫ x, φ x ^ 2 ≤ 4 * R ^ 2 * ∫ x, partialDeriv φ i0 x ^ 2 := by
  obtain ⟨hs, hc, hK⟩ := hφ
  have h0 : ∀ x, x ∉ Ω → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hK h))
  let b : Space n → ℝ := fun x => x i0 - c i0
  have hb : ContDiff ℝ ∞ b := by
    have : ContDiff ℝ ∞ (fun x : Space n => x i0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i0).contDiff
    exact this.sub contDiff_const
  have hbd : ∀ x, fderiv ℝ b x (EuclideanSpace.single i0 1) = 1 := by
    intro x
    have : HasFDerivAt b (EuclideanSpace.proj (𝕜 := ℝ) i0 : Space n →L[ℝ] ℝ) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i0).hasFDerivAt).sub_const _
    rw [this.fderiv]; simp
  let a : Space n → ℝ := fun x => φ x * φ x
  have ha : ContDiff ℝ ∞ a := hs.mul hs
  have hac : HasCompactSupport a := hc.mul_left
  have had : ∀ x, fderiv ℝ a x (EuclideanSpace.single i0 1) = 2 * φ x * partialDeriv φ i0 x := by
    intro x
    have hd : DifferentiableAt ℝ φ x := hs.differentiable (by simp) x
    have : fderiv ℝ a x = φ x • fderiv ℝ φ x + φ x • fderiv ℝ φ x := fderiv_mul hd hd
    rw [this]; simp [pd_eq]; ring
  have hpc : Continuous (partialDeriv φ i0) := (pd_contDiff hs i0).continuous
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := a) (g := b) (v := EuclideanSpace.single i0 1)
    ((ha.continuous_fderiv (by simp) |>.clm_apply continuous_const |>.mul hb.continuous)
      |>.integrable_of_hasCompactSupport (hac.fderiv_apply (𝕜 := ℝ) _).mul_right)
    ((ha.continuous.mul (hb.continuous_fderiv (by simp) |>.clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport hac.mul_right)
    ((ha.continuous.mul hb.continuous).integrable_of_hasCompactSupport hac.mul_right)
    (fun x _ => ha.differentiable (by simp) x) (fun x _ => hb.differentiable (by simp) x)
  simp only [hbd, had, mul_one] at key
  have e : ∫ x, φ x ^ 2 = ∫ x, -(2 * φ x * partialDeriv φ i0 x * b x) := by
    rw [integral_neg]
    have : (fun x => φ x ^ 2) = a := by funext x; simp [a, sq]
    rw [this]; exact key
  rw [e]
  have hint1 : Integrable (fun x => -(2 * φ x * partialDeriv φ i0 x * b x)) :=
    (((continuous_const.mul hs.continuous).mul hpc).mul hb.continuous).neg
      |>.integrable_of_hasCompactSupport
      (by
        have : HasCompactSupport (fun x => 2 * φ x * partialDeriv φ i0 x * b x) :=
          ((hc.mul_left (f := fun _ => (2:ℝ))).mul_right).mul_right
        exact this.neg)
  have hint2 : Integrable (fun x => φ x ^ 2 / 2 + 2 * R ^ 2 * partialDeriv φ i0 x ^ 2) := by
    refine Integrable.add ?_ ?_
    · exact ((hs.continuous.pow 2).div_const 2).integrable_of_hasCompactSupport
        (hc.mono (fun x hx h => hx (by simp [h])))
    · exact (continuous_const.mul (hpc.pow 2)).integrable_of_hasCompactSupport
        ((pd_hasCompactSupport hc i0).mono (fun x hx h => hx (by simp [h])))
  have hle : ∫ x, -(2 * φ x * partialDeriv φ i0 x * b x) ≤
      ∫ x, (φ x ^ 2 / 2 + 2 * R ^ 2 * partialDeriv φ i0 x ^ 2) := by
    refine integral_mono hint1 hint2 fun x => ?_
    by_cases hx : x ∈ Ω
    · have hbx : |b x| ≤ R := by
        have h1 := hΩ hx
        rw [Metric.mem_closedBall, EuclideanSpace.dist_eq] at h1
        have : |x i0 - c i0| ≤ Real.sqrt (∑ i, dist (x i) (c i) ^ 2) := by
          rw [← Real.dist_eq]
          exact Real.le_sqrt_of_sq_le
            (Finset.single_le_sum (f := fun i => dist (x i) (c i) ^ 2)
              (fun i _ => sq_nonneg _) (Finset.mem_univ i0) |>.trans (le_of_eq rfl))
        exact this.trans h1
      have hR : 0 ≤ R := (abs_nonneg _).trans hbx
      have habs : -(2 * φ x * partialDeriv φ i0 x * b x) ≤ 2 * |φ x| * |partialDeriv φ i0 x| * R := by
        have : -(2 * φ x * partialDeriv φ i0 x * b x) ≤ |2 * φ x * partialDeriv φ i0 x * b x| :=
          neg_le_abs _
        refine this.trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left hbx (by positivity)
      refine habs.trans ?_
      nlinarith [sq_nonneg (|φ x| - 2 * R * |partialDeriv φ i0 x|), sq_abs (φ x),
        sq_abs (partialDeriv φ i0 x), abs_nonneg (φ x), abs_nonneg (partialDeriv φ i0 x)]
    · rw [h0 x hx]; simp; positivity
  have hsplit : ∫ x, (φ x ^ 2 / 2 + 2 * R ^ 2 * partialDeriv φ i0 x ^ 2) =
      (∫ x, φ x ^ 2) / 2 + 2 * R ^ 2 * ∫ x, partialDeriv φ i0 x ^ 2 := by
    rw [integral_add, integral_div, integral_const_mul]
    · exact ((hs.continuous.pow 2).div_const 2).integrable_of_hasCompactSupport
        (hc.mono (fun x hx h => hx (by simp [h])))
    · exact (continuous_const.mul (hpc.pow 2)).integrable_of_hasCompactSupport
        ((pd_hasCompactSupport hc i0).mono (fun x hx h => hx (by simp [h])))
  rw [← e] at hle ⊢
  rw [hsplit] at hle
  linarith

lemma tendsto_J {K : Set (Space n)} {U : Fin n → Fin n → L2 K}
    (φ : ℕ → Fin n → Space n → ℝ) (hφ : ∀ k i, HunterPDE.Shared.IsTestFunction K (φ k i))
    (hlim : ∀ i j, Tendsto (fun k => eLpNorm
      (fun x => HunterPDE.Shared.partialDeriv (φ k i) j x - U i j x) 2 (volume.restrict K))
      atTop (𝓝 0)) (i j : Fin n) :
    Tendsto (fun k => (memLp_test (pd_contDiff (hφ k i).1 j).continuous
        (pd_hasCompactSupport (hφ k i).2.1 j) K).toLp (partialDeriv (φ k i) j)) atTop (𝓝 (U i j)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have : ∀ k, ‖(memLp_test (pd_contDiff (hφ k i).1 j).continuous
        (pd_hasCompactSupport (hφ k i).2.1 j) K).toLp (partialDeriv (φ k i) j) - U i j‖ =
      (eLpNorm (fun x => HunterPDE.Shared.partialDeriv (φ k i) j x
        - U i j x) 2 (volume.restrict K)).toReal := by
    intro k
    rw [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub ((memLp_test (pd_contDiff (hφ k i).1 j).continuous
        (pd_hasCompactSupport (hφ k i).2.1 j) K).toLp (partialDeriv (φ k i) j)) (U i j),
      MemLp.coeFn_toLp
      (memLp_test (pd_contDiff (hφ k i).1 j).continuous (pd_hasCompactSupport (hφ k i).2.1 j) K)]
      with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  simp_rw [this]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim i j)

lemma isTest_sub {K : Set (Space n)} {a b : Space n → ℝ} (ha : HunterPDE.Shared.IsTestFunction K a)
    (hb : HunterPDE.Shared.IsTestFunction K b) : HunterPDE.Shared.IsTestFunction K (a - b) :=
  ⟨ha.1.sub hb.1, ha.2.1.sub hb.2.1, (tsupport_sub a b).trans (Set.union_subset ha.2.2 hb.2.2)⟩

lemma pd_sub {a b : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : Fin n) :
    partialDeriv (a - b) j = partialDeriv a j - partialDeriv b j := by
  funext x
  simp only [pd_eq, Pi.sub_apply]
  rw [fderiv_sub (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)]
  rfl

lemma norm_toLp_sq {K : Set (Space n)} {a : Space n → ℝ} (ha : MemLp a 2 (volume.restrict K))
    (hsupp : ∀ x, x ∉ K → a x = 0) : ‖ha.toLp a‖ ^ 2 = ∫ x, a x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp ha ha hsupp]
  congr 1; funext x; ring

lemma friedrichs_L2 {K : Set (Space n)} {c : Space n} {R : ℝ} (hK : K ⊆ Metric.closedBall c R)
    (i0 : Fin n) {φ : Space n → ℝ} (hφ : HunterPDE.Shared.IsTestFunction K φ) :
    ‖(memLp_test hφ.1.continuous hφ.2.1 K).toLp φ‖ ≤ 2 * |R| *
      ‖(memLp_test (pd_contDiff hφ.1 i0).continuous (pd_hasCompactSupport hφ.2.1 i0) K).toLp
        (partialDeriv φ i0)‖ := by
  have h0 : ∀ x, x ∉ K → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h))
  have h1 : ∀ x, x ∉ K → partialDeriv φ i0 x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 (tsupport_pd_subset _ _ h)))
  have e := friedrichs hK i0 hφ
  rw [← norm_toLp_sq (memLp_test hφ.1.continuous hφ.2.1 K) h0,
    ← norm_toLp_sq (memLp_test (pd_contDiff hφ.1 i0).continuous (pd_hasCompactSupport hφ.2.1 i0) K) h1]
    at e
  have : (2 * |R| * ‖(memLp_test (pd_contDiff hφ.1 i0).continuous
      (pd_hasCompactSupport hφ.2.1 i0) K).toLp (partialDeriv φ i0)‖) ^ 2 =
      4 * R ^ 2 * ‖(memLp_test (pd_contDiff hφ.1 i0).continuous
      (pd_hasCompactSupport hφ.2.1 i0) K).toLp (partialDeriv φ i0)‖ ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by rw [this]; exact e)

lemma toLp_sub_test {K : Set (Space n)} {a b : Space n → ℝ} (ha : HunterPDE.Shared.IsTestFunction K a)
    (hb : HunterPDE.Shared.IsTestFunction K b) :
    (memLp_test ha.1.continuous ha.2.1 K).toLp a - (memLp_test hb.1.continuous hb.2.1 K).toLp b =
      (memLp_test (isTest_sub ha hb).1.continuous (isTest_sub ha hb).2.1 K).toLp (a - b) := by
  rw [← MemLp.toLp_sub]

lemma toLp_pd_sub_test {K : Set (Space n)} {a b : Space n → ℝ}
    (ha : HunterPDE.Shared.IsTestFunction K a) (hb : HunterPDE.Shared.IsTestFunction K b) (j : Fin n) :
    (memLp_test (pd_contDiff ha.1 j).continuous (pd_hasCompactSupport ha.2.1 j) K).toLp
        (partialDeriv a j) -
      (memLp_test (pd_contDiff hb.1 j).continuous (pd_hasCompactSupport hb.2.1 j) K).toLp
        (partialDeriv b j) =
      (memLp_test (pd_contDiff (isTest_sub ha hb).1 j).continuous
        (pd_hasCompactSupport (isTest_sub ha hb).2.1 j) K).toLp (partialDeriv (a - b) j) := by
  rw [← MemLp.toLp_sub]
  congr 1
  exact (pd_sub ha.1 hb.1 j).symm

lemma cauchy_val {K : Set (Space n)} {c : Space n} {R : ℝ} (hK : K ⊆ Metric.closedBall c R)
    (i0 : Fin n) (ψ : ℕ → Space n → ℝ) (hψ : ∀ k, HunterPDE.Shared.IsTestFunction K (ψ k))
    (g : L2 K)
    (hg : Tendsto (fun k => (memLp_test (pd_contDiff (hψ k).1 i0).continuous
        (pd_hasCompactSupport (hψ k).2.1 i0) K).toLp (partialDeriv (ψ k) i0)) atTop (𝓝 g)) :
    ∃ v : L2 K, Tendsto (fun k => (memLp_test (hψ k).1.continuous (hψ k).2.1 K).toLp (ψ k))
      atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  have hc := hg.cauchySeq
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / (2 * |R| + 1)) (by positivity)
  refine ⟨N, fun m hm k hk => ?_⟩
  have := hN m hm k hk
  rw [dist_eq_norm] at this ⊢
  rw [toLp_sub_test (hψ m) (hψ k)]
  rw [toLp_pd_sub_test (hψ m) (hψ k)] at this
  have hF := friedrichs_L2 hK i0 (isTest_sub (hψ m) (hψ k))
  calc _ ≤ _ := hF
    _ ≤ 2 * |R| * (ε / (2 * |R| + 1)) := by gcongr
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg R]

lemma eLpNorm_tendsto_of_norm {K : Set (Space n)} (a : ℕ → Space n → ℝ)
    (ha : ∀ k, MemLp (a k) 2 (volume.restrict K)) (v : L2 K)
    (h : Tendsto (fun k => (ha k).toLp (a k)) atTop (𝓝 v)) :
    Tendsto (fun k => eLpNorm (fun x => a k x - v x) 2 (volume.restrict K)) atTop (𝓝 0) := by
  have e : ∀ k, eLpNorm (fun x => a k x - v x) 2 (volume.restrict K) =
      ENNReal.ofReal ‖(ha k).toLp (a k) - v‖ := by
    intro k
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub ((ha k).toLp (a k)) v, MemLp.coeFn_toLp (ha k)] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  simp_rw [e]
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal ((tendsto_iff_norm_sub_tendsto_zero).1 h)

lemma lift {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)] {c : Space n} {R : ℝ}
    (hK : K ⊆ Metric.closedBall c R) (hn : 0 < n) (U : Fin n → Fin n → L2 K)
    (hU : TestGradLimit U) : ∃ u : V K, ∀ i j, (u.val i).grad j = U i j := by
  obtain ⟨φ, hφ, hlim⟩ := hU
  let i0 : Fin n := ⟨0, hn⟩
  have hJ := tendsto_J φ hφ hlim
  have hv : ∀ i, ∃ v : L2 K, Tendsto (fun k => (memLp_test (hφ k i).1.continuous
      (hφ k i).2.1 K).toLp (φ k i)) atTop (𝓝 v) := fun i =>
    cauchy_val hK i0 (fun k => φ k i) (fun k => hφ k i) (U i i0) (hJ i i0)
  choose v hv using hv
  let w : Fin n → H1 K := fun i =>
    { val := v i
      grad := U i
      weak := fun j => by
        refine ⟨IntegrableOn.locallyIntegrableOn ((Lp.memLp _).integrable one_le_two),
          IntegrableOn.locallyIntegrableOn ((Lp.memLp _).integrable one_le_two), fun ψ hψ => ?_⟩
        rw [multiDeriv_single]
        have hs : (∑ l, (Pi.single j 1 : Fin n → ℕ) l) = 1 := by
          rw [Finset.sum_pi_single']; simp
        rw [hs, pow_one]
        have m1 := memLp_test hψ.1.continuous hψ.2.1 K
        have m2 := memLp_test (pd_contDiff hψ.1 j).continuous (pd_hasCompactSupport hψ.2.1 j) K
        rw [← inner_toLp_right _ m1, ← inner_toLp_right _ m2]
        have hseq : ∀ k, inner ℝ ((memLp_test (pd_contDiff (hφ k i).1 j).continuous
            (pd_hasCompactSupport (hφ k i).2.1 j) K).toLp (partialDeriv (φ k i) j)) (m1.toLp ψ)
            = -1 * inner ℝ ((memLp_test (hφ k i).1.continuous (hφ k i).2.1 K).toLp (φ k i))
              (m2.toLp (partialDeriv ψ j)) := by
          intro k
          have s1 : ∀ x, x ∉ K → partialDeriv (φ k i) j x = 0 := fun x hx =>
            image_eq_zero_of_notMem_tsupport
              (fun h => hx ((hφ k i).2.2 (tsupport_pd_subset _ _ h)))
          have s2 : ∀ x, x ∉ K → φ k i x = 0 := fun x hx =>
            image_eq_zero_of_notMem_tsupport (fun h => hx ((hφ k i).2.2 h))
          rw [inner_toLp _ _ s1, inner_toLp _ _ s2, ibp (hφ k i).1 hψ.1 hψ.2.1 j]
          ring
        exact tendsto_nhds_unique ((hJ i j).inner tendsto_const_nhds)
          (((hv i).inner tendsto_const_nhds).const_mul (-1) |>.congr (fun k => (hseq k).symm)) }
  have hz : ∀ i, ZeroTrace (w i) := by
    intro i
    refine ⟨fun k => φ k i, fun k => hφ k i, ?_, fun j => hlim i j⟩
    exact eLpNorm_tendsto_of_norm (fun k => φ k i)
      (fun k => memLp_test (hφ k i).1.continuous (hφ k i).2.1 K) (v i) (hv i)
  exact ⟨⟨w, hz⟩, fun i j => rfl⟩

open KVAux_projection_cert (H T jac jac_mem vanish_closure capp L2of L2of_eq IsTF)

lemma tendsto_toLp_of_eLpNorm {K : Set (Space n)} (a : ℕ → Space n → ℝ)
    (ha : ∀ k, MemLp (a k) 2 (volume.restrict K)) (v : L2 K)
    (h : Tendsto (fun k => eLpNorm (fun x => a k x - v x) 2 (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun k => (ha k).toLp (a k)) atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have : ∀ k, ‖(ha k).toLp (a k) - v‖ = (eLpNorm (fun x => a k x - v x) 2 (volume.restrict K)).toReal := by
    intro k
    rw [Lp.norm_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub ((ha k).toLp (a k)) v, MemLp.coeFn_toLp (ha k)] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  simp_rw [this]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

def DU {K : Set (Space n)} (U : Fin n → Fin n → L2 K) : H K := WithLp.toLp 2 (fun p => U p.1 p.2)

lemma DU_apply {K : Set (Space n)} (U : Fin n → Fin n → L2 K) (i j : Fin n) : DU U (i, j) = U i j := rfl

lemma tendsto_H {K : Set (Space n)} (A : ℕ → H K) (B : H K)
    (h : ∀ p, Tendsto (fun k => A k p) atTop (𝓝 (B p))) : Tendsto A atTop (𝓝 B) := by
  have e : ∀ V : H K, V = WithLp.toLp 2 (fun p => V p) := fun V => rfl
  rw [e B]
  have : Tendsto (fun k => (fun p => A k p)) atTop (𝓝 (fun p => B p)) := tendsto_pi_nhds.2 h
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp this

lemma mem_W {K : Set (Space n)} (U : Fin n → Fin n → L2 K) (hU : TestGradLimit U) :
    DU U ∈ (T K).topologicalClosure := by
  obtain ⟨φ, hφ, hlim⟩ := hU
  have hJ := tendsto_J φ hφ hlim
  have ht : Tendsto (fun k => jac K (φ k)) atTop (𝓝 (DU U)) := by
    apply tendsto_H
    rintro ⟨i, j⟩
    have : ∀ k, jac K (φ k) (i, j) = (memLp_test (pd_contDiff (hφ k i).1 j).continuous
        (pd_hasCompactSupport (hφ k i).2.1 j) K).toLp (partialDeriv (φ k i) j) := by
      intro k
      rw [KVAux_projection_cert.jac_apply, L2of_eq]
    simp_rw [this]
    exact hJ i j
  exact (T K).isClosed_topologicalClosure.mem_of_tendsto ht
    (Eventually.of_forall fun k => jac_mem (hφ k))

lemma testGradLimit_of_mem {K : Set (Space n)} (P : H K) (hP : P ∈ (T K).topologicalClosure) :
    TestGradLimit (fun i j => P (i, j)) := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hP
  obtain ⟨V, hV, hlim⟩ := hP
  choose φ hφ hjac using hV
  refine ⟨φ, fun k => hφ k, fun i j => ?_⟩
  have hc : Tendsto (fun k => V k (i, j)) atTop (𝓝 (P (i, j))) :=
    ((capp (i, j)).tendsto P).comp hlim
  have e : ∀ k, V k (i, j) = (memLp_test (pd_contDiff (hφ k i).1 j).continuous
      (pd_hasCompactSupport (hφ k i).2.1 j) K).toLp (partialDeriv (φ k i) j) := by
    intro k
    rw [← hjac k, KVAux_projection_cert.jac_apply, L2of_eq]
  simp_rw [e] at hc
  exact eLpNorm_tendsto_of_norm (fun k => partialDeriv (φ k i) j) _ (P (i, j)) hc

def Dv {K : Set (Space n)} (u : V K) : H K := DU (fun i j => (u.val i).grad j)

lemma Dv_mem {K : Set (Space n)} (u : V K) : Dv u ∈ (T K).topologicalClosure :=
  mem_W _ (testGradLimit_V u)

lemma fieldPair_eq_inner {K : Set (Space n)} (u v : V K) : fieldPair u v = inner ℝ (Dv u) (Dv v) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]; rfl

lemma fieldEnergy_eq_norm {K : Set (Space n)} (u : V K) : fieldEnergy u = ‖Dv u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← fieldPair_eq_inner]
  unfold fieldPair fieldEnergy
  simp_rw [real_inner_self_eq_norm_sq]

def testVF {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)] (ψ : Fin n → Space n → ℝ)
    (hψ : IsTF K ψ) : V K :=
  ⟨fun k => testH1 (ψ k) (hψ k), fun k => testH1_zeroTrace _ _⟩

lemma Dv_testVF {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)] (ψ : Fin n → Space n → ℝ)
    (hψ : IsTF K ψ) : Dv (testVF ψ hψ) = jac K ψ := by
  refine PiLp.ext fun p => ?_
  show ((memLp_test (pd_contDiff (hψ p.1).1 p.2).continuous (pd_hasCompactSupport (hψ p.1).2.1 p.2) K).toLp
    (partialDeriv (ψ p.1) p.2)) = _
  rw [KVAux_projection_cert.jac_apply, L2of_eq]

lemma H1_ext {K : Set (Space n)} (a b : H1 K) (hv : a.val = b.val) (hg : a.grad = b.grad) : a = b := by
  cases a; cases b; simp only at hv hg; subst hv; subst hg; rfl

lemma inner_div_eq {K : Set (Space n)} (f : L2 K) (v : V K) :
    inner ℝ f (divergence v) = ∑ i, inner ℝ f ((v.val i).grad i) := by
  unfold divergence; rw [inner_sum]

lemma eq_of_inner_jac {K : Set (Space n)} (A : H K) (hA : A ∈ (T K).topologicalClosure)
    (h : ∀ ψ, IsTF K ψ → inner ℝ A (jac K ψ) = 0) : A = 0 := by
  have := vanish_closure (fun V => inner ℝ A V) (continuous_const.inner continuous_id) h A hA
  simpa using this

lemma val_eq {K : Set (Space n)} {c : Space n} {R : ℝ} (hK : K ⊆ Metric.closedBall c R)
    (hn : 0 < n) (a b : H1 K) (ha : ZeroTrace a) (hb : ZeroTrace b) (hg : a.grad = b.grad) :
    a.val = b.val := by
  obtain ⟨φ, hφ, hφv, hφg⟩ := ha
  obtain ⟨ψ, hψ, hψv, hψg⟩ := hb
  let i0 : Fin n := ⟨0, hn⟩
  have h1 := tendsto_toLp_of_eLpNorm φ (fun k => memLp_test (hφ k).1.continuous (hφ k).2.1 K) _ hφv
  have h2 := tendsto_toLp_of_eLpNorm ψ (fun k => memLp_test (hψ k).1.continuous (hψ k).2.1 K) _ hψv
  have h3 := tendsto_toLp_of_eLpNorm (fun k => partialDeriv (φ k) i0)
    (fun k => memLp_test (pd_contDiff (hφ k).1 i0).continuous (pd_hasCompactSupport (hφ k).2.1 i0) K)
    _ (hφg i0)
  have h4 := tendsto_toLp_of_eLpNorm (fun k => partialDeriv (ψ k) i0)
    (fun k => memLp_test (pd_contDiff (hψ k).1 i0).continuous (pd_hasCompactSupport (hψ k).2.1 i0) K)
    _ (hψg i0)
  have hle : ∀ k, ‖(memLp_test (hφ k).1.continuous (hφ k).2.1 K).toLp (φ k) -
      (memLp_test (hψ k).1.continuous (hψ k).2.1 K).toLp (ψ k)‖ ≤ 2 * |R| *
      ‖(memLp_test (pd_contDiff (hφ k).1 i0).continuous (pd_hasCompactSupport (hφ k).2.1 i0) K).toLp
        (partialDeriv (φ k) i0) -
       (memLp_test (pd_contDiff (hψ k).1 i0).continuous (pd_hasCompactSupport (hψ k).2.1 i0) K).toLp
        (partialDeriv (ψ k) i0)‖ := by
    intro k
    rw [toLp_sub_test (hφ k) (hψ k), toLp_pd_sub_test (hφ k) (hψ k)]
    exact friedrichs_L2 hK i0 (isTest_sub (hφ k) (hψ k))
  have hlim := le_of_tendsto_of_tendsto' (h1.sub h2).norm
    (((h3.sub h4).norm).const_mul (2 * |R|)) hle
  rw [hg, sub_self, norm_zero, mul_zero] at hlim
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hlim)

lemma riesz_exists {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)] {c : Space n} {R : ℝ}
    (hK : K ⊆ Metric.closedBall c R) (f : L2 K) : ∃ u : V K, Represents f u := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun v => ?_⟩
    simp [divergence, fieldPair]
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
  obtain ⟨u, hu⟩ := lift hK hn _ (testGradLimit_of_mem P hPW)
  refine ⟨u, fun v => ?_⟩
  have hDu : Dv u = P := PiLp.ext fun p => hu p.1 p.2
  rw [fieldPair_eq_inner, hDu, riesz _ (Dv_mem v), inner_div_eq]
  rfl

lemma riesz_unique {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)] {c : Space n} {R : ℝ}
    (hK : K ⊆ Metric.closedBall c R) (f : L2 K) (u1 u2 : V K) (h1 : Represents f u1)
    (h2 : Represents f u2) : u1 = u2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact Subtype.ext (funext fun i => i.elim0)
  have hD : Dv u1 - Dv u2 = 0 := by
    apply eq_of_inner_jac _ (Submodule.sub_mem _ (Dv_mem u1) (Dv_mem u2))
    intro ψ hψ
    rw [← Dv_testVF ψ hψ, inner_sub_left, ← fieldPair_eq_inner, ← fieldPair_eq_inner,
      ← h1, ← h2, sub_self]
  rw [sub_eq_zero] at hD
  have hg : ∀ i, (u1.val i).grad = (u2.val i).grad := fun i => funext fun j => by
    have := congrArg (fun V : H K => V (i, j)) hD
    exact this
  apply Subtype.ext
  funext i
  exact H1_ext _ _ (val_eq hK hn _ _ (u1.property i) (u2.property i) (hg i)) (hg i)

lemma dualNorm_eq {K : Set (Space n)} (f : L2 K) (u : V K) (hu : Represents f u) :
    Real.sqrt (fieldEnergy u) = dualNorm f := by
  unfold dualNorm
  have hr : ∀ v : V K, 0 < fieldEnergy v →
      inner ℝ f (divergence v) / Real.sqrt (fieldEnergy v) = inner ℝ (Dv u) (Dv v) / ‖Dv v‖ := by
    intro v _
    rw [hu v, fieldPair_eq_inner, fieldEnergy_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  have hub : ∀ r ∈ {r : ℝ | ∃ v : V K, 0 < fieldEnergy v ∧
      r = inner ℝ f (divergence v) / Real.sqrt (fieldEnergy v)}, r ≤ ‖Dv u‖ := by
    rintro r ⟨v, hv, rfl⟩
    rw [hr v hv]
    have hpos : 0 < ‖Dv v‖ := by
      rw [fieldEnergy_eq_norm] at hv
      exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hv; simp at hv)
    rw [div_le_iff₀ hpos]
    exact real_inner_le_norm _ _
  rw [fieldEnergy_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  by_cases h0 : ‖Dv u‖ = 0
  · rw [h0]
    have hDu : Dv u = 0 := norm_eq_zero.1 h0
    have hsub : {r : ℝ | ∃ v : V K, 0 < fieldEnergy v ∧
        r = inner ℝ f (divergence v) / Real.sqrt (fieldEnergy v)} ⊆ {0} := by
      rintro r ⟨v, hv, rfl⟩
      rw [hr v hv, hDu]; simp
    rcases Set.eq_empty_or_nonempty {r : ℝ | ∃ v : V K, 0 < fieldEnergy v ∧
        r = inner ℝ f (divergence v) / Real.sqrt (fieldEnergy v)} with he | hne
    · rw [he, Real.sSup_empty]
    · rw [(Set.Nonempty.subset_singleton_iff hne).1 hsub, csSup_singleton]
  · have hpos : 0 < fieldEnergy u := by
      rw [fieldEnergy_eq_norm]; positivity
    symm
    apply IsGreatest.csSup_eq
    refine ⟨⟨u, hpos, ?_⟩, hub⟩
    rw [hr u hpos, real_inner_self_eq_norm_sq, pow_two, mul_div_assoc, div_self h0, mul_one]

lemma div_eq_trace {K : Set (Space n)} (u : V K) : divergence u = ∑ i, Dv u (i, i) := rfl

lemma exists_zero_V {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)] {c : Space n} {R : ℝ}
    (hK : K ⊆ Metric.closedBall c R) : ∃ u : V K, divergence u = 0 ∧ fieldEnergy u = 0 := by
  obtain ⟨u, hu⟩ := riesz_exists hK (0 : L2 K)
  have h0 : Dv u = 0 := by
    have := hu u
    rw [inner_zero_left, fieldPair_eq_inner, real_inner_self_eq_norm_sq] at this
    have : ‖Dv u‖ = 0 := by nlinarith [norm_nonneg (Dv u)]
    exact norm_eq_zero.1 this
  refine ⟨u, ?_, ?_⟩
  · rw [div_eq_trace, h0]; simp
  · rw [fieldEnergy_eq_norm, h0]; simp

lemma min_energy {K : Set (Space n)} [IsFiniteMeasure (volume.restrict K)] {c : Space n} {R : ℝ}
    (hK : K ⊆ Metric.closedBall c R) (hn : 0 < n) (f : L2 K)
    (hne : ∃ u : V K, divergence u = f) :
    ∃ u : V K, divergence u = f ∧ ∀ w : V K, divergence w = f → fieldEnergy u ≤ fieldEnergy w := by
  set W := (T K).topologicalClosure with hW
  let A : Set (H K) := {U | U ∈ W ∧ ∑ i, U (i, i) = f}
  have hcl : IsClosed A := by
    show IsClosed ((W : Set (H K)) ∩ {U : H K | ∑ i, U (i, i) = f})
    refine IsClosed.inter (T K).isClosed_topologicalClosure ?_
    exact isClosed_eq (continuous_finsetSum _ fun i _ => capp (i, i)) continuous_const
  have hcv : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    refine ⟨W.add_mem (W.smul_mem a hx.1) (W.smul_mem b hy.1), ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, hx.2, hy.2]
    rw [← add_smul, hab, one_smul]
  obtain ⟨u0, hu0⟩ := hne
  have hA : A.Nonempty := ⟨Dv u0, Dv_mem u0, by rw [← div_eq_trace, hu0]⟩
  obtain ⟨P, hPA, hPmin⟩ := exists_norm_eq_iInf_of_complete_convex hA hcl.isComplete hcv 0
  obtain ⟨u, hu⟩ := lift hK hn _ (testGradLimit_of_mem P hPA.1)
  have hDu : Dv u = P := PiLp.ext fun p => hu p.1 p.2
  refine ⟨u, by rw [div_eq_trace, hDu]; exact hPA.2, fun w hw => ?_⟩
  rw [fieldEnergy_eq_norm, fieldEnergy_eq_norm, hDu]
  have hwA : Dv w ∈ A := ⟨Dv_mem w, by rw [← div_eq_trace, hw]⟩
  have hle : ‖(0 : H K) - P‖ ≤ ‖(0 : H K) - Dv w‖ := by
    rw [hPmin]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨Dv w, hwA⟩ : A)
  simp only [zero_sub, norm_neg] at hle
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

end KVAux_V

open HitRunGaps.Spectral HitRunGaps.Spectral.KV in
theorem solution {n : ℕ} {Ω : Set (Space n)} (hΩ : IsDomain Ω)
    (hBA : babuskaAziz Ω < ⊤) (f : Q Ω) :
    ∃ u : V Ω, divergence u = f.val ∧
      ENNReal.ofReal (fieldEnergy u) ≤ babuskaAziz Ω * ENNReal.ofReal (‖f.val‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.2.1.measure_lt_top.ne
  obtain ⟨R, hR⟩ := hΩ.2.1.subset_closedBall (0 : Space n)
  by_cases hf : f.val = 0
  · obtain ⟨u, hu1, hu2⟩ := KVAux_V.exists_zero_V hR
    exact ⟨u, by rw [hu1, hf], by rw [hu2]; simp⟩
  have hle : (⨅ (u : V Ω) (_ : divergence u = f.val),
      ENNReal.ofReal (fieldEnergy u) / ENNReal.ofReal (‖f.val‖ ^ 2)) ≤ babuskaAziz Ω := by
    unfold babuskaAziz
    exact le_iSup₂_of_le (f := fun (g : Q Ω) (_ : g.val ≠ 0) => ⨅ (u : V Ω) (_ : divergence u = g.val),
      ENNReal.ofReal (fieldEnergy u) / ENNReal.ofReal (‖g.val‖ ^ 2)) f hf le_rfl
  have hne : ∃ u : V Ω, divergence u = f.val := by
    by_contra hcon
    push Not at hcon
    have : (⨅ (u : V Ω) (_ : divergence u = f.val),
        ENNReal.ofReal (fieldEnergy u) / ENNReal.ofReal (‖f.val‖ ^ 2)) = ⊤ := by
      simp [hcon]
    rw [this] at hle
    exact absurd hBA (not_lt.2 hle)
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      obtain ⟨u, hu⟩ := hne
      exact absurd (hu.symm.trans (by simp [divergence])) hf
    · exact h
  obtain ⟨u, hu, hmin⟩ := KVAux_V.min_energy hR hn f.val hne
  refine ⟨u, hu, ?_⟩
  have hc0 : ENNReal.ofReal (‖f.val‖ ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos (norm_pos_iff.2 hf) 2
  have h1 : ENNReal.ofReal (fieldEnergy u) / ENNReal.ofReal (‖f.val‖ ^ 2) ≤ babuskaAziz Ω := by
    refine le_trans (le_iInf₂ fun w hw => ?_) hle
    exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (hmin w hw)) _
  rwa [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)] at h1
