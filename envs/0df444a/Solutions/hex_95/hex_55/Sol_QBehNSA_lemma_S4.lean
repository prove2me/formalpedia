-- Prove2me | solution 1 for QBehNSA.lemma_S4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:40:53.811835+00:00
-- url     : https://prove2.me/submissions/93828e0f-6dea-4b42-b5ee-e96cb65336c1

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Theorems.hex_ce.hex_e6.Thm_QBehNSA_remark_S5

open QBehNSA
open scoped InnerProductSpace ComplexConjugate Kronecker Matrix MatrixOrder ComplexOrder

set_option linter.deprecated false

/-- A commuting-projection model, bundled. -/
structure S4Model (X Y : Type) where
  H : Type
  [nacg : NormedAddCommGroup H]
  [ips : InnerProductSpace ℂ H]
  [cs : CompleteSpace H]
  ψ : H
  A : X → H →L[ℂ] H
  B : Y → H →L[ℂ] H
  hψ : ‖ψ‖ = 1
  hA : ∀ i, IsStarProjection (A i)
  hB : ∀ j, IsStarProjection (B j)
  hcomm : ∀ i j, A i * B j = B j * A i

attribute [instance] S4Model.nacg S4Model.ips S4Model.cs

namespace S4Model

variable {X Y : Type} (M : S4Model X Y)

/-- The generator attached to a letter. -/
def gen : X ⊕ Y → (M.H →L[ℂ] M.H)
  | Sum.inl i => M.A i
  | Sum.inr j => M.B j

lemma gen_proj (g : X ⊕ Y) : IsStarProjection (M.gen g) := by
  cases g with
  | inl i => exact M.hA i
  | inr j => exact M.hB j

/-- The operator of a word. -/
def op : List (X ⊕ Y) → (M.H →L[ℂ] M.H)
  | [] => 1
  | (g :: w) => M.gen g * op w

/-- The vector of a word. -/
def vec (w : List (X ⊕ Y)) : M.H := M.op w M.ψ

lemma norm_gen_le (g : X ⊕ Y) : ‖M.gen g‖ ≤ 1 := IsStarProjection.norm_le _ (M.gen_proj g)

lemma norm_op_le : ∀ w : List (X ⊕ Y), ‖M.op w‖ ≤ 1
  | [] => by simp only [op]; exact ContinuousLinearMap.norm_id_le
  | (g :: w) => by
    simp only [op]
    have h1 := M.norm_gen_le g
    have h2 := norm_op_le w
    calc ‖M.gen g * M.op w‖ ≤ ‖M.gen g‖ * ‖M.op w‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := by ring

lemma norm_vec_le (w : List (X ⊕ Y)) : ‖M.vec w‖ ≤ 1 := by
  calc ‖M.vec w‖ = ‖M.op w M.ψ‖ := rfl
    _ ≤ ‖M.op w‖ * ‖M.ψ‖ := (M.op w).le_opNorm _
    _ ≤ 1 * 1 := by rw [M.hψ]; gcongr; exact M.norm_op_le w
    _ = 1 := by ring

/-- Linear combinations of word vectors. -/
noncomputable def L : (List (X ⊕ Y) →₀ ℂ) →ₗ[ℂ] M.H := Finsupp.linearCombination ℂ M.vec

lemma norm_L_le (f : List (X ⊕ Y) →₀ ℂ) : ‖M.L f‖ ≤ f.sum (fun _ a => ‖a‖) := by
  rw [L, Finsupp.linearCombination_apply, Finsupp.sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finsupp.sum]
  refine Finset.sum_le_sum (fun w _ => ?_)
  rw [norm_smul]
  calc ‖f w‖ * ‖M.vec w‖ ≤ ‖f w‖ * 1 := by gcongr; exact M.norm_vec_le w
    _ = ‖f w‖ := by ring

lemma L_cons (g : X ⊕ Y) (f : List (X ⊕ Y) →₀ ℂ) :
    M.L (Finsupp.lmapDomain ℂ ℂ (List.cons g) f) = M.gen g (M.L f) := by
  rw [L, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  rfl

lemma L_single_nil : M.L (Finsupp.single [] 1) = M.ψ := by
  simp [L, vec, op]

end S4Model

/-- The ultrafilter used for limits. -/
private noncomputable abbrev s4U : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

private lemma s4_ulim_exists (z : ℕ → ℂ) (C : ℝ) (hz : ∀ n, ‖z n‖ ≤ C) :
    ∃ c : ℂ, Filter.Tendsto z s4U (nhds c) := by
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
    (Ultrafilter.map z (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      exact Filter.univ_mem' (fun n => by simpa using hz n))
  exact ⟨c, by rw [Ultrafilter.coe_map] at hc; exact hc⟩

/-- Ultrafilter limit (junk value `0` if no limit exists). -/
private noncomputable def s4ulim (z : ℕ → ℂ) : ℂ := Filter.limUnder s4U z

private lemma s4ulim_spec (z : ℕ → ℂ) (C : ℝ) (hz : ∀ n, ‖z n‖ ≤ C) :
    Filter.Tendsto z s4U (nhds (s4ulim z)) :=
  tendsto_nhds_limUnder (s4_ulim_exists z C hz)

variable {X Y : Type}

/-- The pre-Hilbert space of formal combinations of words. -/
def s4V (_M : ℕ → S4Model X Y) : Type := List (X ⊕ Y) →₀ ℂ

noncomputable instance (M : ℕ → S4Model X Y) : AddCommGroup (s4V M) :=
  inferInstanceAs (AddCommGroup (List (X ⊕ Y) →₀ ℂ))

noncomputable instance (M : ℕ → S4Model X Y) : Module ℂ (s4V M) :=
  inferInstanceAs (Module ℂ (List (X ⊕ Y) →₀ ℂ))

/-- The identification of `s4V M` with formal combinations. -/
def s4out (M : ℕ → S4Model X Y) : s4V M →ₗ[ℂ] (List (X ⊕ Y) →₀ ℂ) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `n`-th realization map. -/
noncomputable def s4Lv (M : ℕ → S4Model X Y) (n : ℕ) : s4V M →ₗ[ℂ] (M n).H :=
  (M n).L ∘ₗ s4out M

/-- The limiting Gram form. -/
private noncomputable def s4inner (M : ℕ → S4Model X Y) (f g : s4V M) : ℂ :=
  s4ulim (fun n => ⟪s4Lv M n f, s4Lv M n g⟫_ℂ)

private lemma s4inner_spec (M : ℕ → S4Model X Y) (f g : s4V M) :
    Filter.Tendsto (fun n => ⟪s4Lv M n f, s4Lv M n g⟫_ℂ) s4U (nhds (s4inner M f g)) := by
  refine s4ulim_spec _ ((Finsupp.sum (s4out M f) (fun _ a => ‖a‖)) *
    (Finsupp.sum (s4out M g) (fun _ a => ‖a‖))) (fun n => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul ((M n).norm_L_le _) ((M n).norm_L_le _) (norm_nonneg _)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

@[instance_reducible] private noncomputable def s4core (M : ℕ → S4Model X Y) : PreInnerProductSpace.Core ℂ (s4V M) where
  inner f g := s4inner M f g
  conj_inner_symm f g := by
    have h1 := (Complex.continuous_conj.tendsto _).comp (s4inner_spec M g f)
    have h2 := s4inner_spec M f g
    have e : ((starRingEnd ℂ) ∘ fun n => ⟪s4Lv M n g, s4Lv M n f⟫_ℂ) =
        fun n => ⟪s4Lv M n f, s4Lv M n g⟫_ℂ := by
      funext n; exact inner_conj_symm _ _
    rw [e] at h1
    exact tendsto_nhds_unique h1 h2
  re_inner_nonneg f := by
    have h := (Complex.continuous_re.tendsto _).comp (s4inner_spec M f f)
    refine ge_of_tendsto h (Filter.Eventually.of_forall (fun n => ?_))
    simp only [Function.comp_apply]
    have h := inner_self_nonneg (𝕜 := ℂ) (x := s4Lv M n f)
    simpa using h
  add_left f f' g := by
    have h1 := s4inner_spec M (f + f') g
    have h2 := (s4inner_spec M f g).add (s4inner_spec M f' g)
    have e : (fun n => ⟪s4Lv M n (f + f'), s4Lv M n g⟫_ℂ) =
        fun n => ⟪s4Lv M n f, s4Lv M n g⟫_ℂ + ⟪s4Lv M n f', s4Lv M n g⟫_ℂ := by
      funext n
      rw [map_add, inner_add_left]
    rw [e] at h1
    exact tendsto_nhds_unique h1 h2
  smul_left f g r := by
    have h1 := s4inner_spec M (r • f) g
    have h2 := (s4inner_spec M f g).const_mul (conj r)
    have e : (fun n => ⟪s4Lv M n (r • f), s4Lv M n g⟫_ℂ) =
        fun n => conj r * ⟪s4Lv M n f, s4Lv M n g⟫_ℂ := by
      funext n
      rw [map_smul, inner_smul_left]
    rw [e] at h1
    exact tendsto_nhds_unique h1 h2

noncomputable instance s4V.instSeminormed (M : ℕ → S4Model X Y) :
    SeminormedAddCommGroup (s4V M) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (s4V M) _ _ _ (s4core M)

noncomputable instance s4V.instIPS (M : ℕ → S4Model X Y) : InnerProductSpace ℂ (s4V M) :=
  InnerProductSpace.ofCore (s4core M)

private lemma s4V_inner (M : ℕ → S4Model X Y) (f g : s4V M) :
    ⟪f, g⟫_ℂ = s4inner M f g := rfl


/-- The GNS Hilbert space. -/
abbrev s4H (M : ℕ → S4Model X Y) : Type := UniformSpace.Completion (s4V M)

/-- Prepending a letter. -/
noncomputable def s4cons (M : ℕ → S4Model X Y) (g : X ⊕ Y) : s4V M →ₗ[ℂ] s4V M :=
  Finsupp.lmapDomain ℂ ℂ (List.cons g)

lemma s4Lv_cons (M : ℕ → S4Model X Y) (n : ℕ) (g : X ⊕ Y) (f : s4V M) :
    s4Lv M n (s4cons M g f) = (M n).gen g (s4Lv M n f) :=
  (M n).L_cons g f

private lemma s4gen_symm (M : ℕ → S4Model X Y) (n : ℕ) (g : X ⊕ Y) (x y : (M n).H) :
    ⟪(M n).gen g x, y⟫_ℂ = ⟪x, (M n).gen g y⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ((M n).gen_proj g).isSelfAdjoint) x y

private lemma s4gen_idem (M : ℕ → S4Model X Y) (n : ℕ) (g : X ⊕ Y) (x : (M n).H) :
    (M n).gen g ((M n).gen g x) = (M n).gen g x := by
  have h := ((M n).gen_proj g).isIdempotentElem.eq
  rw [← ContinuousLinearMap.mul_apply, h]

private lemma s4_eq_of (M : ℕ → S4Model X Y) (a b : s4V M)
    (h : ∀ n, s4Lv M n a = s4Lv M n b) : (a : s4H M) = (b : s4H M) := by
  rw [← sub_eq_zero, ← UniformSpace.Completion.coe_sub, ← norm_eq_zero,
    UniformSpace.Completion.norm_coe]
  have h0 : ⟪a - b, a - b⟫_ℂ = 0 := by
    rw [s4V_inner]
    have hs := s4inner_spec M (a - b) (a - b)
    have e : (fun n => ⟪s4Lv M n (a - b), s4Lv M n (a - b)⟫_ℂ) = fun _ => 0 := by
      funext n; rw [map_sub, h n, sub_self, inner_zero_left]
    rw [e] at hs
    exact tendsto_nhds_unique hs tendsto_const_nhds
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h0]
  simp

private lemma s4_cons_bound (M : ℕ → S4Model X Y) (g : X ⊕ Y) (f : s4V M) :
    ‖((s4cons M g f : s4V M) : s4H M)‖ ≤ 1 * ‖((f : s4V M) : s4H M)‖ := by
  rw [UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, one_mul]
  have hre : RCLike.re ⟪s4cons M g f, s4cons M g f⟫_ℂ ≤ RCLike.re ⟪f, f⟫_ℂ := by
    rw [s4V_inner, s4V_inner]
    have h1 := (Complex.continuous_re.tendsto _).comp (s4inner_spec M (s4cons M g f) (s4cons M g f))
    have h2 := (Complex.continuous_re.tendsto _).comp (s4inner_spec M f f)
    refine le_of_tendsto_of_tendsto' h1 h2 (fun n => ?_)
    simp only [Function.comp_apply, s4Lv_cons]
    have e1 := inner_self_eq_norm_sq (𝕜 := ℂ) ((M n).gen g (s4Lv M n f))
    have e2 := inner_self_eq_norm_sq (𝕜 := ℂ) (s4Lv M n f)
    simp only [RCLike.re_to_complex] at e1 e2
    rw [e1, e2]
    have hb : ‖(M n).gen g (s4Lv M n f)‖ ≤ ‖s4Lv M n f‖ := by
      calc ‖(M n).gen g (s4Lv M n f)‖ ≤ ‖(M n).gen g‖ * ‖s4Lv M n f‖ :=
            ((M n).gen g).le_opNorm _
        _ ≤ 1 * ‖s4Lv M n f‖ := by gcongr; exact (M n).norm_gen_le g
        _ = ‖s4Lv M n f‖ := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  exact Real.sqrt_le_sqrt hre

private lemma s4_dense (M : ℕ → S4Model X Y) :
    DenseRange ((UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := s4V M)).toLinearMap) :=
  UniformSpace.Completion.denseRange_coe

/-- The GNS operator of a letter. -/
noncomputable def s4op (M : ℕ → S4Model X Y) (g : X ⊕ Y) : s4H M →L[ℂ] s4H M :=
  (((UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := s4V M)).toLinearMap) ∘ₗ s4cons M g).extendOfNorm
    ((UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := s4V M)).toLinearMap)

private lemma s4op_coe (M : ℕ → S4Model X Y) (g : X ⊕ Y) (f : s4V M) :
    s4op M g (f : s4H M) = ((s4cons M g f : s4V M) : s4H M) :=
  LinearMap.extendOfNorm_eq (s4_dense M) ⟨1, fun x => s4_cons_bound M g x⟩ f

private lemma s4op_symm (M : ℕ → S4Model X Y) (g : X ⊕ Y) (x y : s4H M) :
    ⟪s4op M g x, y⟫_ℂ = ⟪x, s4op M g y⟫_ℂ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a =>
    induction y using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih b =>
      rw [s4op_coe, s4op_coe, UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
        s4V_inner, s4V_inner]
      have h1 := s4inner_spec M (s4cons M g a) b
      have h2 := s4inner_spec M a (s4cons M g b)
      have e : (fun n => ⟪s4Lv M n (s4cons M g a), s4Lv M n b⟫_ℂ) =
          fun n => ⟪s4Lv M n a, s4Lv M n (s4cons M g b)⟫_ℂ := by
        funext n; rw [s4Lv_cons, s4Lv_cons, s4gen_symm]
      rw [e] at h1
      exact tendsto_nhds_unique h1 h2

private lemma s4op_proj (M : ℕ → S4Model X Y) (g : X ⊕ Y) : IsStarProjection (s4op M g) := by
  refine ⟨?_, ?_⟩
  · show s4op M g * s4op M g = s4op M g
    ext x
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a =>
      rw [ContinuousLinearMap.mul_apply, s4op_coe, s4op_coe]
      exact s4_eq_of M _ _ (fun n => by rw [s4Lv_cons, s4Lv_cons, s4gen_idem])
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    exact s4op_symm M g x y

private lemma s4op_comm (M : ℕ → S4Model X Y) (i : X) (j : Y) :
    s4op M (Sum.inl i) * s4op M (Sum.inr j) = s4op M (Sum.inr j) * s4op M (Sum.inl i) := by
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a =>
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, s4op_coe, s4op_coe,
      s4op_coe, s4op_coe]
    refine s4_eq_of M _ _ (fun n => ?_)
    rw [s4Lv_cons, s4Lv_cons, s4Lv_cons, s4Lv_cons]
    show (M n).A i ((M n).B j _) = (M n).B j ((M n).A i _)
    rw [← ContinuousLinearMap.mul_apply, (M n).hcomm i j, ContinuousLinearMap.mul_apply]

/-- Outcome maps on formal combinations. -/
noncomputable def s4outc (M : ℕ → S4Model X Y) (g : X ⊕ Y) (a : Fin 2) : s4V M →ₗ[ℂ] s4V M :=
  if a = 1 then s4cons M g else LinearMap.id - s4cons M g

private lemma s4_outcome_coe (M : ℕ → S4Model X Y) (g : X ⊕ Y) (a : Fin 2) (f : s4V M) :
    outcomeOp (s4op M g) a (f : s4H M) = ((s4outc M g a f : s4V M) : s4H M) := by
  unfold outcomeOp s4outc
  split_ifs
  · exact s4op_coe M g f
  · rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, s4op_coe,
      LinearMap.sub_apply, LinearMap.id_apply, UniformSpace.Completion.coe_sub]

private lemma s4Lv_outc (M : ℕ → S4Model X Y) (n : ℕ) (g : X ⊕ Y) (a : Fin 2) (f : s4V M) :
    s4Lv M n (s4outc M g a f) = outcomeOp ((M n).gen g) a (s4Lv M n f) := by
  unfold outcomeOp s4outc
  split_ifs
  · exact s4Lv_cons M n g f
  · rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, s4Lv_cons,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]

/-- The empty word. -/
noncomputable def s4one (M : ℕ → S4Model X Y) : s4V M := Finsupp.single [] 1

/-- The cyclic vector. -/
noncomputable def s4ψ (M : ℕ → S4Model X Y) : s4H M := ((s4one M : s4V M) : s4H M)

private lemma s4Lv_ψ (M : ℕ → S4Model X Y) (n : ℕ) :
    s4Lv M n (s4one M) = (M n).ψ :=
  (M n).L_single_nil

private lemma s4ψ_norm (M : ℕ → S4Model X Y) : ‖s4ψ M‖ = 1 := by
  rw [s4ψ, UniformSpace.Completion.norm_coe, norm_eq_sqrt_re_inner (𝕜 := ℂ), s4V_inner]
  have hs := s4inner_spec M (s4one M)
    (s4one M)
  have e : (fun n => ⟪s4Lv M n (s4one M),
      s4Lv M n (s4one M)⟫_ℂ) = fun _ => 1 := by
    funext n
    rw [s4Lv_ψ, inner_self_eq_norm_sq_to_K, (M n).hψ]
    simp
  rw [e] at hs
  rw [tendsto_nhds_unique hs tendsto_const_nhds]
  simp

/-- The GNS values are the ultrafilter limits of the model values. -/
private lemma s4_values (M : ℕ → S4Model X Y) (a b : Fin 2) (i : X) (j : Y) :
    Filter.Tendsto (fun n => ⟪(M n).ψ, (outcomeOp ((M n).A i) a * outcomeOp ((M n).B j) b) (M n).ψ⟫_ℂ)
      s4U (nhds ⟪s4ψ M, (outcomeOp (s4op M (Sum.inl i)) a * outcomeOp (s4op M (Sum.inr j)) b)
        (s4ψ M)⟫_ℂ) := by
  rw [ContinuousLinearMap.mul_apply, s4ψ, s4_outcome_coe, s4_outcome_coe,
    UniformSpace.Completion.inner_coe, s4V_inner]
  have hs := s4inner_spec M (s4one M)
    (s4outc M (Sum.inl i) a (s4outc M (Sum.inr j) b (s4one M)))
  have e : (fun n => ⟪s4Lv M n (s4one M),
      s4Lv M n (s4outc M (Sum.inl i) a (s4outc M (Sum.inr j) b
        (s4one M)))⟫_ℂ) =
      fun n => ⟪(M n).ψ, (outcomeOp ((M n).A i) a * outcomeOp ((M n).B j) b) (M n).ψ⟫_ℂ := by
    funext n
    rw [s4Lv_outc, s4Lv_outc, s4Lv_ψ, ContinuousLinearMap.mul_apply]
    rfl
  rw [e] at hs
  exact hs

/-- `C_qc` is closed. -/
private lemma s4_closure_sub [Fintype X] [Fintype Y] : closure (Cqc X Y) ⊆ Cqc X Y := by
  intro p hp
  obtain ⟨pn, hpn, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  choose H i1 i2 i3 ψ A B hψ hA hB hcomm hval using hpn
  let M : ℕ → S4Model X Y := fun n =>
    { H := H n, nacg := i1 n, ips := i2 n, cs := i3 n, ψ := ψ n, A := A n, B := B n,
      hψ := hψ n, hA := hA n, hB := hB n, hcomm := hcomm n }
  refine ⟨s4H M, inferInstance, inferInstance, inferInstance, s4ψ M,
    fun i => s4op M (Sum.inl i), fun j => s4op M (Sum.inr j), s4ψ_norm M,
    fun i => s4op_proj M _, fun j => s4op_proj M _, fun i j => s4op_comm M i j, ?_⟩
  intro a b i j
  have h1 := s4_values M a b i j
  have h2 : Filter.Tendsto (fun n => ((pn n (a, b, i, j) : ℝ) : ℂ)) s4U
      (nhds ((p (a, b, i, j) : ℝ) : ℂ)) := by
    have hc : Filter.Tendsto (fun n => pn n (a, b, i, j)) Filter.atTop
        (nhds (p (a, b, i, j))) := ((continuous_apply (a, b, i, j)).tendsto p).comp hlim
    have hc' := (Complex.continuous_ofReal.tendsto _).comp hc
    exact hc'.mono_left ((Filter.hyperfilter_le_cofinite).trans Nat.cofinite_eq_atTop.le)
  have e : (fun n => ((pn n (a, b, i, j) : ℝ) : ℂ)) =
      fun n => ⟪(M n).ψ, (outcomeOp ((M n).A i) a * outcomeOp ((M n).B j) b) (M n).ψ⟫_ℂ := by
    funext n
    exact hval n a b i j
  rw [e] at h2
  exact tendsto_nhds_unique h2 h1

/-! ### Finite-dimensional tensor models are commuting-operator models -/

private lemma s4_pos_of_psd {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (hM : M.PosSemidef) : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M).IsPositive := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [← ContinuousLinearMap.nonneg_iff_isPositive, map_mul, map_star]
  exact star_mul_self_nonneg _

/-- The purification identity `⟨ψ, (X ⊗ 1) ψ⟩ = Tr(ρ X)` for `ρ = B⋆B` and `ψ(s, r) = conj B(r, s)`. -/
private lemma s4_purif {S : Type} [Fintype S] [DecidableEq S] (B : Matrix S S ℂ)
    (X : Matrix S S ℂ) :
    ⟪(WithLp.toLp 2 (fun q : S × S => star (B q.2 q.1)) : EuclideanSpace ℂ (S × S)),
      Matrix.toEuclideanCLM (n := S × S) (𝕜 := ℂ) (X ⊗ₖ (1 : Matrix S S ℂ))
        (WithLp.toLp 2 (fun q : S × S => star (B q.2 q.1)))⟫_ℂ = (star B * B * X).trace := by
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp]
  have h1 : ∀ s r : S, ((X ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ (fun q : S × S => star (B q.2 q.1))) (s, r) =
      ∑ s', X s s' * star (B r s') := by
    intro s r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun s' _ => ?_)
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have lhs : dotProduct ((X ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ (fun q : S × S => star (B q.2 q.1)))
      (star (fun q : S × S => star (B q.2 q.1))) =
      ∑ s, ∑ s', ∑ r, X s s' * star (B r s') * B r s := by
    simp only [dotProduct, Fintype.sum_prod_type, h1, Pi.star_apply, star_star, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    exact Finset.sum_comm
  rw [lhs]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun s' _ =>
    Finset.sum_congr rfl (fun r _ => ?_)))
  ring

private lemma s4_sub_kron {m n : Type} (A A' : Matrix m m ℂ) (C : Matrix n n ℂ) :
    (A - A') ⊗ₖ C = A ⊗ₖ C - A' ⊗ₖ C := by
  ext x y
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, sub_mul]

private lemma s4_kron_sub {m n : Type} (A : Matrix m m ℂ) (C C' : Matrix n n ℂ) :
    A ⊗ₖ (C - C') = A ⊗ₖ C - A ⊗ₖ C' := by
  ext x y
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, mul_sub]

private lemma s4_Cq_sub [Fintype X] [Fintype Y] : Cq X Y 2 2 ⊆ Cqc X Y := by
  rintro p ⟨dA, dB, ρ, E, G, hρ, hE, hG, hval⟩
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.1.nonneg
  let T : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ → (EuclideanSpace ℂ ((Fin dA × Fin dB) × (Fin dA × Fin dB)) →L[ℂ] EuclideanSpace ℂ ((Fin dA × Fin dB) × (Fin dA × Fin dB))) :=
    fun M => Matrix.toEuclideanCLM (n := (Fin dA × Fin dB) × (Fin dA × Fin dB)) (𝕜 := ℂ) (M ⊗ₖ (1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ))
  have hT1 : T 1 = 1 := by
    simp only [T, Matrix.one_kronecker_one, map_one]
  have hTmul : ∀ M N, T M * T N = T (M * N) := by
    intro M N
    simp only [T, ← map_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hTsub : ∀ M N, T M - T N = T (M - N) := by
    intro M N
    simp only [T, ← map_sub, s4_sub_kron]
  set ψ : EuclideanSpace ℂ ((Fin dA × Fin dB) × (Fin dA × Fin dB)) := WithLp.toLp 2 (fun q : (Fin dA × Fin dB) × (Fin dA × Fin dB) => star (B q.2 q.1))
  have hval' : ∀ M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ, ⟪ψ, T M ψ⟫_ℂ = (ρ * M).trace := by
    intro M
    rw [hB]
    exact s4_purif B M
  let E' : X → (EuclideanSpace ℂ ((Fin dA × Fin dB) × (Fin dA × Fin dB)) →L[ℂ] EuclideanSpace ℂ ((Fin dA × Fin dB) × (Fin dA × Fin dB))) :=
    fun i => T ((E i 1) ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))
  let G' : Y → (EuclideanSpace ℂ ((Fin dA × Fin dB) × (Fin dA × Fin dB)) →L[ℂ] EuclideanSpace ℂ ((Fin dA × Fin dB) × (Fin dA × Fin dB))) :=
    fun j => T ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ (G j 1))
  have hE0 : ∀ i, E i 0 = 1 - E i 1 := by
    intro i
    have h := (hE i).2
    rw [Fin.sum_univ_two] at h
    rw [← h]; abel
  have hG0 : ∀ j, G j 0 = 1 - G j 1 := by
    intro j
    have h := (hG j).2
    rw [Fin.sum_univ_two] at h
    rw [← h]; abel
  have hEout : ∀ i a, outcomeOp (E' i) a = T ((E i a) ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) := by
    intro i a
    unfold outcomeOp
    split_ifs with ha
    · subst ha; rfl
    · have ha0 : a = 0 := by omega
      subst ha0
      rw [← hT1, hTsub, hE0, s4_sub_kron, Matrix.one_kronecker_one]
  have hGout : ∀ j b, outcomeOp (G' j) b = T ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ (G j b)) := by
    intro j b
    unfold outcomeOp
    split_ifs with hb
    · subst hb; rfl
    · have hb0 : b = 0 := by omega
      subst hb0
      rw [← hT1, hTsub, hG0, s4_kron_sub, Matrix.one_kronecker_one]
  have hpsd : ∀ M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ, M.PosSemidef → (T M).IsPositive := by
    intro M hM
    exact s4_pos_of_psd _ (hM.kronecker Matrix.PosSemidef.one)
  have hψ : ‖ψ‖ = 1 := by
    have h1 := hval' 1
    rw [hT1, Matrix.mul_one, hρ.2, ContinuousLinearMap.one_apply,
      inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖ψ‖ ^ 2 = 1 := by
      have h4 : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, Complex.ofReal_one]; exact h1
      exact Complex.ofReal_injective h4
    have h3 : 0 ≤ ‖ψ‖ := norm_nonneg _
    nlinarith
  refine remark_S5 X Y ψ hψ E' G' (fun i => ⟨?_, ?_⟩) (fun j => ⟨?_, ?_⟩) ?_ p ?_
  · exact hpsd _ (((hE i).1 1).kronecker Matrix.PosSemidef.one)
  · have := hEout i 0
    unfold outcomeOp at this
    simp only [show ¬ ((0 : Fin 2) = 1) from by decide, if_false] at this
    rw [this]
    exact hpsd _ (((hE i).1 0).kronecker Matrix.PosSemidef.one)
  · exact hpsd _ (Matrix.PosSemidef.one.kronecker ((hG j).1 1))
  · have := hGout j 0
    unfold outcomeOp at this
    simp only [show ¬ ((0 : Fin 2) = 1) from by decide, if_false] at this
    rw [this]
    exact hpsd _ (Matrix.PosSemidef.one.kronecker ((hG j).1 0))
  · intro i j
    simp only [E', G', hTmul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  · intro a b i j
    rw [hEout, hGout, hTmul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hval',
      hval a b i j]

theorem solution (X Y : Type) [Fintype X] [Fintype Y] : Cqa X Y 2 2 ⊆ Cqc X Y := by
  intro p hp
  exact s4_closure_sub (closure_mono s4_Cq_sub hp)
