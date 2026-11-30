-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.exists_den_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:18:30.729065+00:00
-- url     : https://prove2.me/submissions/3037b006-402b-4f43-9852-2ee5fa8d529e

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped TensorProduct

theorem aux_mul {K : Type} [Field K] [NumberField K] (e : K) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : K) * e ∈ (algebraMap (𝓞 K) K).range := by
  have halg : IsAlgebraic ℤ e := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic e)
  obtain ⟨d, hd, hi⟩ := halg.exists_integral_multiple
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_⟩
  have h : IsIntegral ℤ ((d.natAbs : K) * e) := by
    rcases Int.natAbs_eq d with h | h
    · have : (d.natAbs : K) * e = d • e := by
        rw [zsmul_eq_mul]; congr 1
        conv_rhs => rw [h]
        simp
      rw [this]; exact hi
    · have : (d.natAbs : K) * e = -(d • e) := by
        rw [zsmul_eq_mul, ← neg_mul]; congr 1
        conv_rhs => rw [h]
        simp
      rw [this]; exact hi.neg
  exact ⟨⟨_, h⟩, rfl⟩

section
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)

theorem aux_intF (f : F) (h : f ∈ (algebraMap (𝓞 F) F).range) : IntF f := by
  obtain ⟨r, rfl⟩ := h
  intro v
  show algebraMap (𝓞 F) (v.adicCompletion F) r ∈ v.adicCompletionIntegers F
  exact HeightOneSpectrum.coe_mem_adicCompletionIntegers v r

theorem aux_clear (s : Finset F) : ∃ D : ℕ, 0 < D ∧ ∀ f ∈ s, ((D : F) * f) ∈ (algebraMap (𝓞 F) F).range := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨D, hD, h⟩ := ih
    obtain ⟨m, hm, ha⟩ := aux_mul a
    refine ⟨m * D, Nat.mul_pos hm hD, fun f hf => ?_⟩
    rw [Nat.cast_mul]
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [mul_comm (m:F), mul_assoc]
      exact mul_mem (natCast_mem _ D) ha
    · rw [mul_assoc]
      exact mul_mem (natCast_mem _ m) (h f hf)

theorem aux_lat {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG) :
    ∃ D : ℕ, 0 < D ∧ ∀ l ∈ L, ∀ j k, ((D : F) * b.repr (l j) k) ∈ (algebraMap (𝓞 F) F).range := by
  classical
  haveI : Module.Finite (𝓞 E) L := Module.Finite.iff_fg.mpr hfg
  have hZ : Module.Finite ℤ L := Module.Finite.trans (𝓞 E) L
  obtain ⟨s, hs⟩ := hZ.fg_top
  set T : Finset F := s.biUnion fun g => (Finset.univ : Finset (Fin n × ι)).image
    fun p => b.repr ((g : Fin n → E) p.1) p.2 with hT
  obtain ⟨D, hD, h⟩ := aux_clear T
  refine ⟨D, hD, fun l hl j k => ?_⟩
  have key : ∀ x : L, x ∈ Submodule.span ℤ (s : Set L) → ∀ j k,
      ((D : F) * b.repr ((x : Fin n → E) j) k) ∈ (algebraMap (𝓞 F) F).range := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem g hg =>
      intro j k
      refine h _ ?_
      rw [hT]
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩⟩
    | zero =>
      intro j k
      have : (((0 : L) : Fin n → E) j) = 0 := rfl
      rw [this, map_zero, Finsupp.zero_apply, mul_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      intro j k
      have : (((x + y : L) : Fin n → E) j) = (x : Fin n → E) j + (y : Fin n → E) j := rfl
      rw [this, map_add, Finsupp.add_apply, mul_add]
      exact add_mem (hx j k) (hy j k)
    | smul c x _ hx =>
      intro j k
      have : (((c • x : L) : Fin n → E) j) = c • (x : Fin n → E) j := by
        rw [Submodule.coe_smul_of_tower, Pi.smul_apply]
      rw [this, map_zsmul, Finsupp.smul_apply, mul_smul_comm]
      exact zsmul_mem (hx j k) c
  exact key ⟨l, hl⟩ (by rw [hs]; trivial) j k

theorem aux_coord_tmul (e : E) (a : FiniteAdeleRing (𝓞 F) F) (k : ι) :
    coord b (e ⊗ₜ[F] a) k = b.repr e k • a := rfl

theorem aux_expand (x : E ⊗[F] FiniteAdeleRing (𝓞 F) F) : x = ∑ k, b k ⊗ₜ[F] coord b x k := by
  induction x using TensorProduct.induction_on with
  | zero =>
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_zero]; exact TensorProduct.tmul_zero _ _
  | tmul e a =>
    simp only [aux_coord_tmul, ← TensorProduct.smul_tmul]
    rw [← TensorProduct.sum_tmul, b.sum_repr]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, Pi.add_apply, TensorProduct.tmul_add]

theorem aux_alg (f : F) (a : FiniteAdeleRing (𝓞 F) F) (D : ℕ) :
    D • (f • a) = algebraMap F (FiniteAdeleRing (𝓞 F) F) ((D : F) * f) * a := by
  rw [nsmul_eq_mul, Algebra.smul_def, map_mul, map_natCast, mul_assoc]

theorem aux_oh (a c : FiniteAdeleRing (𝓞 F) F) (ha : a ∈ Ohat F) (hc : c ∈ Ohat F) : a * c ∈ Ohat F :=
  fun v => mul_mem (ha v) (hc v)
theorem aux_ohadd (a c : FiniteAdeleRing (𝓞 F) F) (ha : a ∈ Ohat F) (hc : c ∈ Ohat F) : a + c ∈ Ohat F :=
  fun v => add_mem (ha v) (hc v)
theorem aux_oh0 : (0 : FiniteAdeleRing (𝓞 F) F) ∈ Ohat F := fun v => zero_mem (v.adicCompletionIntegers F)
theorem aux_ohsum {α : Type} (s : Finset α) (f : α → FiniteAdeleRing (𝓞 F) F) (h : ∀ i ∈ s, f i ∈ Ohat F) :
    ∑ i ∈ s, f i ∈ Ohat F :=
  Finset.sum_induction f (fun x => x ∈ Ohat F) aux_ohadd aux_oh0 h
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
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
local notation "Af" => FiniteAdeleRing (𝓞 F) F
variable {b}
theorem _root_.solution (b : Module.Basis ι F E) :
    ∃ m : ℕ, 0 < m ∧ ∀ x y : E ⊗[F] Af, IntC b x → IntC b y → IntC b (m • (x * y))  := by
  classical
  obtain ⟨D, hD, h⟩ := aux_clear ((Finset.univ : Finset (ι × ι × ι)).image fun p => b.repr (b p.1 * b p.2.1) p.2.2)
  refine ⟨D, hD, fun x y hx hy => ?_⟩
  intro j
  have e : x * y = ∑ k, ∑ l, (b k * b l) ⊗ₜ[F] (coord b x k * coord b y l) := by
    conv_lhs => rw [aux_expand b x, aux_expand b y]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
  rw [e, map_nsmul, Pi.smul_apply, map_sum, Finset.sum_apply, Finset.smul_sum]
  refine aux_ohsum _ _ fun k _ => ?_
  rw [map_sum, Finset.sum_apply, Finset.smul_sum]
  refine aux_ohsum _ _ fun l _ => ?_
  rw [aux_coord_tmul, aux_alg]
  refine aux_oh _ _ (aux_intF _ (h _ ?_)) (aux_oh _ _ (hx k) (hy l))
  exact Finset.mem_image.mpr ⟨(k, l, j), Finset.mem_univ _, rfl⟩

