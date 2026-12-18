-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:04:46.041545+00:00
-- url     : https://prove2.me/submissions/66e65b70-eb79-4171-8f54-4a1ae4deee07

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor

open LabelSymmetricCollision215.Collision
open scoped ComplexConjugate

namespace L43

attribute [local instance] Classical.propDecidable

lemma mat_apply' {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℂ) (v : H κ) (i : ι) :
    mat a v i = ∑ j, a i j * v j := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

lemma mat_mul' {ι : Type} [Fintype ι] (a b : Matrix ι ι ℂ) (v : H ι) :
    mat (a * b) v = mat a (mat b v) := by
  apply PiLp.ext; intro i
  simp only [mat_apply', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The range of a reduced density matrix lies in the span of the slices of the purification. -/
lemma range_reduced_le {B I : Type} [Fintype B] [Fintype I] (ψ : H (B × I)) :
    (mat (reduced ψ)).toLinearMap.range ≤
      Submodule.span ℂ (Set.range (fun b : B => (WithLp.toLp 2 (fun f => ψ (b, f)) : H I))) := by
  rintro _ ⟨v, rfl⟩
  have e : (mat (reduced ψ)).toLinearMap v =
      ∑ b, (∑ g, conj (ψ (b, g)) * v g) • (WithLp.toLp 2 (fun f => ψ (b, f)) : H I) := by
    apply PiLp.ext; intro f
    simp only [ContinuousLinearMap.coe_coe, mat_apply', reduced, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ => ?_
    ring
  rw [e]
  exact Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self b))

end L43

open L43 in
theorem solution {M N T : ℕ} {W : Type} [Fintype W] [DecidableEq W] [NeZero N]
    (hM : 0 < M) (A : Alg M N T W) (S : ℝ) (hspace : UsesSpace M N W S)
    {G : Type} [Group G] [Fintype G]
    (π : G →* Matrix.unitaryGroup (Input M N) ℂ) (δ : PMF (Input M N))
    (hsym : ∀ t g, (π g : Matrix _ _ ℂ) * reduced (jointState A δ t) *
      star (π g : Matrix _ _ ℂ) = reduced (jointState A δ t))
    (t : Fin (T+1)) (β : H (Input M N))
    (hβ : β ∈ (mat (reduced (jointState A δ t))).toLinearMap.range) :
    (Module.finrank ℂ (orbitSpan (fun g => (mat (π g : Matrix _ _ ℂ)).toLinearMap) β) : ℝ)
      ≤ (2 : ℝ)^S := by
  classical
  set ρ := reduced (jointState A δ t) with hρ
  set R := (mat ρ).toLinearMap.range with hR
  -- the range is invariant under the symmetry
  have hcomm : ∀ g, (π g : Matrix _ _ ℂ) * ρ = ρ * (π g : Matrix _ _ ℂ) := by
    intro g
    have h := hsym t g
    have hu : star (π g : Matrix (Input M N) (Input M N) ℂ) *
        (π g : Matrix (Input M N) (Input M N) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (π g).2
    calc (π g : Matrix _ _ ℂ) * ρ = (π g : Matrix _ _ ℂ) * ρ *
          (star (π g : Matrix _ _ ℂ) * (π g : Matrix _ _ ℂ)) := by rw [hu, Matrix.mul_one]
      _ = ((π g : Matrix _ _ ℂ) * ρ * star (π g : Matrix _ _ ℂ)) * (π g : Matrix _ _ ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = ρ * (π g : Matrix _ _ ℂ) := by rw [h]
  have hinv : ∀ g, ∀ w ∈ R, (mat (π g : Matrix _ _ ℂ)) w ∈ R := by
    rintro g _ ⟨v, rfl⟩
    refine ⟨(mat (π g : Matrix _ _ ℂ)) v, ?_⟩
    simp only [ContinuousLinearMap.coe_coe]
    rw [← mat_mul', ← mat_mul', hcomm g]
  have horb : orbitSpan (fun g => (mat (π g : Matrix _ _ ℂ)).toLinearMap) β ≤ R := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact hinv g β hβ
  have h1 := Submodule.finrank_mono horb
  have h2 := Submodule.finrank_mono (range_reduced_le (jointState A δ t))
  have h3 := finrank_range_le_card (R := ℂ)
    (fun b : Reg M N W => (WithLp.toLp 2 (fun f => jointState A δ t (b, f)) : H (Input M N)))
  have h4 : (Module.finrank ℂ (orbitSpan (fun g => (mat (π g : Matrix _ _ ℂ)).toLinearMap) β) : ℝ)
      ≤ (Fintype.card (Reg M N W) : ℝ) := by
    exact_mod_cast h1.trans (h2.trans h3)
  exact h4.trans hspace
