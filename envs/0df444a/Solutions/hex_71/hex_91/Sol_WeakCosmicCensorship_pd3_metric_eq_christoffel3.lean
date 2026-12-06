-- Prove2me | solution 1 for WeakCosmicCensorship.pd3_metric_eq_christoffel3
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:20:33.063313+00:00
-- url     : https://prove2.me/submissions/3ae015fe-819f-4221-88a5-24bca2adc261

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

open WeakCosmicCensorship

/-- The derivative of the spatial metric is the symmetrised Christoffel contraction. -/
theorem solution (h : Field3) (x : Coords3) (hdet : IsUnit (h x).det)
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a b c : Fin 3) :
    pd3 a (fun z => h z b c) x
      = ∑ e : Fin 3, christoffel3 h e a b x * h x e c
        + ∑ e : Fin 3, christoffel3 h e a c x * h x b e := by
  have hsymm : ∀ u v : Fin 3, h x u v = h x v u := fun u v => hsym x u v
  have hginv : ∀ d e : Fin 3, ginv3 h x d e = ginv3 h x e d := by
    intro d e
    have hT : Matrix.transpose (h x) = h x := by
      ext u v
      exact hsymm v u
    calc ginv3 h x d e = ((h x)⁻¹) d e := rfl
      _ = (Matrix.transpose (h x))⁻¹ d e := by rw [hT]
      _ = Matrix.transpose ((h x)⁻¹) d e := by rw [Matrix.transpose_nonsing_inv]
      _ = ((h x)⁻¹) e d := rfl
      _ = ginv3 h x e d := rfl
  have hmul : ∀ d c : Fin 3, ∑ e : Fin 3, ginv3 h x d e * h x e c = if d = c then 1 else 0 := by
    intro d c
    have h' := Matrix.nonsing_inv_mul (h x) hdet
    have hdc := congrFun (congrFun h' d) c
    simpa [ginv3, Matrix.mul_apply, Matrix.one_apply] using hdc
  have hmul' : ∀ d c : Fin 3, ∑ e : Fin 3, ginv3 h x e d * h x e c = if d = c then 1 else 0 := by
    intro d c
    rw [← hmul d c]
    exact Finset.sum_congr rfl fun e _ => by rw [hginv e d]
  have hchr : ∀ p q r : Fin 3, ∑ e : Fin 3, christoffel3 h e p q x * h x e r
      = (1 / 2 : ℝ) * (pd3 p (fun z => h z r q) x + pd3 q (fun z => h z p r) x
          - pd3 r (fun z => h z p q) x) := by
    intro p q r
    calc ∑ e : Fin 3, christoffel3 h e p q x * h x e r
        = ∑ e : Fin 3, ∑ d : Fin 3, ((1 / 2 : ℝ) * ginv3 h x e d *
            (pd3 p (fun z => h z d q) x + pd3 q (fun z => h z p d) x
              - pd3 d (fun z => h z p q) x)) * h x e r := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [christoffel3, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => by ring
      _ = (1 / 2 : ℝ) * ∑ e : Fin 3, ∑ d : Fin 3, ginv3 h x e d * h x e r *
            (pd3 p (fun z => h z d q) x + pd3 q (fun z => h z p d) x
              - pd3 d (fun z => h z p q) x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by ring
      _ = (1 / 2 : ℝ) * ∑ d : Fin 3, (∑ e : Fin 3, ginv3 h x e d * h x e r) *
            (pd3 p (fun z => h z d q) x + pd3 q (fun z => h z p d) x
              - pd3 d (fun z => h z p q) x) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_mul]
      _ = (1 / 2 : ℝ) * (pd3 p (fun z => h z r q) x + pd3 q (fun z => h z p r) x
            - pd3 r (fun z => h z p q) x) := by
          simp only [hmul']
          simp
  have hbc : pd3 a (fun z => h z c b) x = pd3 a (fun z => h z b c) x := by
    congr 1
    funext z
    exact hsym z c b
  have h2 : ∑ e : Fin 3, christoffel3 h e a c x * h x b e
      = ∑ e : Fin 3, christoffel3 h e a c x * h x e b :=
    Finset.sum_congr rfl fun e _ => by rw [hsym x b e]
  rw [hchr a b c, h2, hchr a c b, hbc]
  ring

