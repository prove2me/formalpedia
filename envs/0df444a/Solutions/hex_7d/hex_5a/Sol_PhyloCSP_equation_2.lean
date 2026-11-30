-- Prove2me | solution 1 for PhyloCSP.equation_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:50:01.006639+00:00
-- url     : https://prove2.me/submissions/b3cd5fb3-933b-44bf-a800-b88c957f263b

import Mathlib
import Definitions.hex_35.hex_0c.Def_PhyloCSP_Consistent
import Definitions.hex_0e.hex_a0.Def_PhyloCSP_pPred

set_option autoImplicit false

open scoped ENNReal

namespace PhyloCSP.EQ2Aux

open PhyloCSP

theorem pmf_subsingleton {α : Type} [Subsingleton α] (p q : PMF α) : p = q := by
  have h1 : ∀ (r : PMF α) (a : α), r a = 1 := fun r a =>
    (tsum_eq_single a (fun b hb => absurd (Subsingleton.elim b a) hb)).symm.trans r.tsum_coe
  ext a
  rw [h1 p a, h1 q a]

theorem key (F : TreeTransformation) (hF : Consistent F) {k : ℕ} (S : Finset ℕ)
    (e : Fin k ≃ ↥S) (S' : Finset ℕ) (T : Pattern ↥S') (x : Fin k ↪ ↥S') :
    (F.law S' T).map (Pattern.comap x) =
      (F.law S ((T.comap x).relabel e)).map (Pattern.relabel e.symm) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Subsingleton (Pattern (Fin 0)) :=
      ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
    exact pmf_subsingleton _ _
  classical
  set A : Finset ℕ := Finset.univ.image (fun i => (x i).1) with hAdef
  have hmem : ∀ i, (x i).1 ∈ A := fun i => by simp [hAdef]
  have hA : A ⊆ S' := by
    intro a ha
    simp only [hAdef, Finset.mem_image, Finset.mem_univ, true_and] at ha
    obtain ⟨i, rfl⟩ := ha
    exact (x i).2
  have hAne : A.Nonempty := ⟨_, hmem ⟨0, hk⟩⟩
  let y : Fin k ≃ ↥A := Equiv.ofBijective (fun i => ⟨(x i).1, hmem i⟩) (by
    constructor
    · intro i j h
      have h' : (x i).1 = (x j).1 := congrArg (fun z : ↥A => z.1) h
      exact x.injective (Subtype.ext h')
    · rintro ⟨a, ha⟩
      simp only [hAdef, Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨i, rfl⟩ := ha
      exact ⟨i, rfl⟩)
  let U : Pattern ↥A := T.comap (inclEmb hA)
  let σ : ↥A ≃ ↥S := y.symm.trans e
  have hx : x = y.toEmbedding.trans (inclEmb hA) := by
    ext i; rfl
  have step1 : (F.law S' T).map (Pattern.comap x) = (F.law A U).map (Pattern.comap y.toEmbedding) := by
    rw [← hF S' T A hA hAne, PMF.map_comp, hx]
    rfl
  have step2 : (T.comap x).relabel e = U.relabel σ := by
    apply Subtype.ext
    funext a b c
    rfl
  rw [step1, step2, F.equivariant A S σ U, PMF.map_comp]
  congr 1
  funext W
  apply Subtype.ext
  funext a b c
  simp [Pattern.relabel, Pattern.comap, σ, Function.comp]

end PhyloCSP.EQ2Aux

open PhyloCSP in
theorem solution (F : TreeTransformation) (hF : Consistent F) {k : ℕ} (φ : Predicate k)
    (S : Finset ℕ) (e : Fin k ≃ ↥S) :
    pPred F φ = ⨅ P ∈ canonRelax φ,
      (F.law S (P.relabel e)).toOuterMeasure {Q | Q.relabel e.symm ∈ φ} := by
  have hterm : ∀ (S' : Finset ℕ) (T : Pattern ↥S') (x : Fin k ↪ ↥S'),
      (F.law S' T).toOuterMeasure {Q | Q.comap x ∈ φ} =
        (F.law S ((T.comap x).relabel e)).toOuterMeasure {Q | Q.relabel e.symm ∈ φ} := by
    intro S' T x
    calc (F.law S' T).toOuterMeasure {Q | Q.comap x ∈ φ}
        = ((F.law S' T).map (Pattern.comap x)).toOuterMeasure φ :=
          (PMF.toOuterMeasure_map_apply _ _ _).symm
      _ = ((F.law S ((T.comap x).relabel e)).map (Pattern.relabel e.symm)).toOuterMeasure φ := by
          rw [EQ2Aux.key F hF S e S' T x]
      _ = _ := PMF.toOuterMeasure_map_apply _ _ _
  unfold pPred
  apply le_antisymm
  · refine le_iInf₂ fun P hP => ?_
    have hc : (P.relabel e).comap e.toEmbedding = P := by
      apply Subtype.ext
      funext a b c
      simp [Pattern.relabel, Pattern.comap]
    refine iInf_le_of_le S (iInf_le_of_le (P.relabel e) (iInf_le_of_le e.toEmbedding
      (iInf_le_of_le (by rw [hc]; exact hP) ?_)))
    rw [hterm, hc]
  · refine le_iInf fun S' => le_iInf fun T => le_iInf fun x => le_iInf fun h => ?_
    rw [hterm]
    exact iInf₂_le (T.comap x) h
