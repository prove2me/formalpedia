-- Prove2me | solution 1 for GlobalTheory.T.exists_integralIdempotent_splitPlace_cmFiniteAdeles
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:17:27.905682+00:00
-- url     : https://prove2.me/submissions/525081bf-12db-42ae-a133-1dd3ed09535a

import Mathlib
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralIdempotentSplitPlaceCmFiniteAdeles
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralIdempotentSplitPlaceCmFiniteAdelesStatement
import Theorems.hex_fe.hex_21.Thm_GlobalTheory_SplitIdem_one_tmul_algebraMap
import Theorems.hex_ab.hex_1a.Thm_GlobalTheory_SplitIdem_singleAt_int
import Theorems.hex_30.hex_2f.Thm_GlobalTheory_SplitIdem_singleAt_ne
import Theorems.hex_16.hex_61.Thm_GlobalTheory_SplitIdem_singleAt_self
import Theorems.hex_3c.hex_80.Thm_GlobalTheory_SplitSep_exists_sep
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.SplitIdem
theorem exists_idem : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (s : ReciprocityTheory.Aut.SplitPlace L),
    ∃ ε : ReciprocityTheory.Aut.AL L, ε * ε = ε ∧ ε * ReciprocityTheory.Aut.conjAL L ε = 0 ∧ ε ∈ ReciprocityTheory.Aut.ALint L ∧
      s.proj ε = 1 ∧ ReciprocityTheory.Aut.compAt L s.v (ε + ReciprocityTheory.Aut.conjAL L ε) = 1 ∧
      ∀ v, v ≠ s.v → ReciprocityTheory.Aut.compAt L v ε = 0 ∧ ReciprocityTheory.Aut.compAt L v (ReciprocityTheory.Aut.conjAL L ε) = 0 := by
  intro L _ _ _ s
  obtain ⟨e, he, he'⟩ := GlobalTheory.SplitSep.exists_sep (L := L) s
  set cc := IsCMField.complexConj L with hcc
  set α := s.i (e : L) with hα
  set β := s.i (cc (e : L)) with hβ
  have hαβ : Valued.v (α - β) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_left _ (he'.trans_eq he.symm)]; exact he
  have hne : α - β ≠ 0 := by
    intro h; rw [h, map_zero] at hαβ; exact zero_ne_one hαβ
  set a := (α - β)⁻¹ with ha
  set b := -β * a with hb
  have hva : Valued.v a = 1 := by rw [ha, map_inv₀, hαβ, inv_one]
  have hvb : Valued.v b ≤ 1 := by
    rw [hb, map_mul, Valuation.map_neg, hva, mul_one]; exact he'.le
  have hT : cc ((e : L) + cc (e : L)) = (e : L) + cc (e : L) := by
    rw [map_add, IsCMField.complexConj_apply_apply, add_comm]
  have hN : cc ((e : L) * cc (e : L)) = (e : L) * cc (e : L) := by
    rw [map_mul, IsCMField.complexConj_apply_apply, mul_comm]
  let T : maximalRealSubfield L := ⟨(e : L) + cc (e : L), (IsCMField.complexConj_eq_self_iff L _).1 hT⟩
  let N : maximalRealSubfield L := ⟨(e : L) * cc (e : L), (IsCMField.complexConj_eq_self_iff L _).1 hN⟩
  have hTL : algebraMap (maximalRealSubfield L) L T = (e : L) + cc (e : L) := rfl
  have hNL : algebraMap (maximalRealSubfield L) L N = (e : L) * cc (e : L) := rfl
  have hTv : algebraMap (maximalRealSubfield L) (s.v.adicCompletion (maximalRealSubfield L)) T = α + β := by
    rw [hα, hβ, ← map_add, ← hTL, AlgHom.commutes]
  have hNv : algebraMap (maximalRealSubfield L) (s.v.adicCompletion (maximalRealSubfield L)) N = α * β := by
    rw [hα, hβ, ← map_mul, ← hNL, AlgHom.commutes]
  set A : AFplus L := singleAt s.v a with hA
  set B : AFplus L := singleAt s.v b with hB
  let ι := (Algebra.TensorProduct.includeRight : AFplus L →ₐ[maximalRealSubfield L] AL L)
  have hι : ∀ x : AFplus L, ι x = (1 : L) ⊗ₜ x := fun x => rfl
  set E : AL L := (e : L) ⊗ₜ[maximalRealSubfield L] (1 : AFplus L) with hEdef
  have hinv : (α - β) * a = 1 := mul_inv_cancel₀ hne
  have hE : E * E = ι (algebraMap _ _ T) * E - ι (algebraMap _ _ N) := by
    rw [hι, hι, one_tmul_algebraMap, one_tmul_algebraMap, hEdef, hTL, hNL,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.sub_tmul]
    congr 1; ring
  have hcE : conjAL L E = ι (algebraMap _ _ T) - E := by
    rw [hι, one_tmul_algebraMap, hTL, hEdef, ← TensorProduct.sub_tmul, add_sub_cancel_left]
    simp [conjAL, Algebra.TensorProduct.map_tmul, hcc]
  have hcι : ∀ x : AFplus L, conjAL L (ι x) = ι x := by
    intro x; rw [hι]; simp [conjAL, Algebra.TensorProduct.map_tmul]

  have ext' : ∀ x y : AFplus L, (∀ w, x w = y w) → x = y := fun x y h => RestrictedProduct.ext _ _ h
  have comp : ∀ w, (A w = 0 ∧ B w = 0) ∨ (w = s.v) := by
    intro w; by_cases h : w = s.v
    · exact Or.inr h
    · exact Or.inl ⟨singleAt_ne a h, singleAt_ne b h⟩
  have hAv : A s.v = a := singleAt_self _ _
  have hBv : B s.v = b := singleAt_self _ _
  have hTw : (algebraMap (maximalRealSubfield L) (AFplus L) T) s.v = α + β := hTv
  have hNw : (algebraMap (maximalRealSubfield L) (AFplus L) N) s.v = α * β := hNv
  have hP : algebraMap _ _ T * A * A + (A * B + A * B) = A := by
    apply ext'; intro w
    rcases comp w with ⟨h1, h2⟩ | rfl
    · show _ * A w * A w + (A w * B w + A w * B w) = A w
      rw [h1, h2]; ring
    · show _ * A s.v * A s.v + (A s.v * B s.v + A s.v * B s.v) = A s.v
      rw [hAv, hBv, hb]; erw [hTw]
      linear_combination a * hinv
  have hQ : B * B - algebraMap _ _ N * A * A = B := by
    apply ext'; intro w
    rcases comp w with ⟨h1, h2⟩ | rfl
    · show B w * B w - _ * A w * A w = B w
      rw [h1, h2]; ring
    · show B s.v * B s.v - _ * A s.v * A s.v = B s.v
      rw [hAv, hBv, hb]; erw [hNw]
      linear_combination (-β * a) * hinv
  have hR : algebraMap _ _ N * A * A + algebraMap _ _ T * A * B + B * B = 0 := by
    apply ext'; intro w
    rcases comp w with ⟨h1, h2⟩ | rfl
    · show _ * A w * A w + _ * A w * B w + B w * B w = 0
      rw [h1, h2]; ring
    · show _ * A s.v * A s.v + _ * A s.v * B s.v + B s.v * B s.v = 0
      rw [hAv, hBv, hb]; erw [hNw, hTw]
      ring
  have hS : (algebraMap _ _ T * A + (B + B) : AFplus L) s.v = 1 := by
    show _ * A s.v + (B s.v + B s.v) = 1
    rw [hAv, hBv, hb]; erw [hTw]
    linear_combination hinv
  have hP' := congrArg ι hP
  have hQ' := congrArg ι hQ
  have hR' := congrArg ι hR
  simp only [map_add, map_mul, map_sub, map_zero] at hP' hQ' hR'
  have hpE : s.proj E = α := by
    rw [hEdef]; unfold SplitPlace.proj
    erw [Algebra.TensorProduct.lift_tmul]
    rw [map_one, mul_one]
  have hpι : ∀ x : AFplus L, s.proj (ι x) = x s.v := by
    intro x; rw [hι]; unfold SplitPlace.proj
    erw [Algebra.TensorProduct.lift_tmul]
    rw [map_one, one_mul]; rfl
  have hcomp : ∀ w (x : AFplus L), compAt L w (ι x) = (1 : L) ⊗ₜ (x w) := by
    intro w x; rw [hι]; unfold compAt
    erw [Algebra.TensorProduct.map_tmul]
    rfl
  have hconjε : conjAL L (E * ι A + ι B) = (ι (algebraMap _ _ T) - E) * ι A + ι B := by
    rw [map_add, map_mul, hcE, hcι, hcι]
  refine ⟨E * ι A + ι B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (ι A) ^ 2 * hE + E * hP' + hQ'
  · rw [hconjε]
    linear_combination (-(ι A) ^ 2) * hE + hR'
  · refine Subring.add_mem _ (Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨e, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨A, singleAt_int _ _ hva.le, rfl⟩)))
      (Subring.subset_closure (Or.inr ⟨B, singleAt_int _ _ hvb, rfl⟩))
  · rw [map_add, map_mul, hpE, hpι, hpι, hAv, hBv, hb]
    linear_combination hinv
  · have h : E * ι A + ι B + conjAL L (E * ι A + ι B) = ι (algebraMap _ _ T * A + (B + B)) := by
      rw [hconjε]; simp only [map_add, map_mul]; ring
    rw [h, hcomp, hS]; rfl
  · intro w hw
    rcases comp w with ⟨h1, h2⟩ | h
    · refine ⟨?_, ?_⟩
      · rw [map_add, map_mul, hcomp, hcomp, h1, h2]; simp
      · rw [hconjε, map_add, map_mul, hcomp, hcomp, h1, h2]; simp
    · exact absurd h hw
end GlobalTheory.SplitIdem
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
open NumberField IsDedekindDomain ReciprocityTheory.Aut
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (s : ReciprocityTheory.Aut.SplitPlace L), ∃ ε : ReciprocityTheory.Aut.AL L, ε * ε = ε ∧ ε * ReciprocityTheory.Aut.conjAL L ε = 0 ∧ ε ∈ ReciprocityTheory.Aut.ALint L ∧ s.proj ε = 1 ∧ ReciprocityTheory.Aut.compAt L s.v (ε + ReciprocityTheory.Aut.conjAL L ε) = 1 ∧ ∀ v, v ≠ s.v → ReciprocityTheory.Aut.compAt L v ε = 0 ∧ ReciprocityTheory.Aut.compAt L v (ReciprocityTheory.Aut.conjAL L ε) = 0 := by
  first | exact @GlobalTheory.SplitIdem.exists_idem | exact GlobalTheory.SplitIdem.exists_idem | (intros; apply GlobalTheory.SplitIdem.exists_idem <;> assumption)
