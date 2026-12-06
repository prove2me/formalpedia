-- Prove2me | solution 1 for WeakCosmicCensorship.riemannLower_pair_exchange
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:23:30.123541+00:00
-- url     : https://prove2.me/submissions/70342ac9-5c9e-4c8f-90a2-da789d03993f

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

open WeakCosmicCensorship

/-- The lowered Riemann tensor is symmetric in its two pairs of indices. -/
theorem solution (g : MetricField)
    (hΓ : ∀ y : Coords, ∀ a b c : Fin 4, christoffel g a b c y = christoffel g a c b y)
    (hA1 : ∀ a b c d : Fin 4, ∀ x : Coords,
      riemannLower g a b c d x = - riemannLower g b a c d x)
    (a b c d : Fin 4) (x : Coords) :
    riemannLower g a b c d x = riemannLower g c d a b x := by
  have rla : ∀ a b c d : Fin 4,
      riemannLower g a b c d x = - riemannLower g a b d c x := by
    intro a b c d
    have alast : ∀ e b c d : Fin 4, riemann g e b c d x = - riemann g e b d c x := by
      intro e b c d
      simp only [riemann]
      ring
    simp only [riemannLower]
    calc ∑ e : Fin 4, g x a e * riemann g e b c d x
        = ∑ e : Fin 4, -(g x a e * riemann g e b d c x) :=
          Finset.sum_congr rfl fun e _ => by rw [alast e b c d, mul_neg]
      _ = - ∑ e : Fin 4, g x a e * riemann g e b d c x := by
          simp [Finset.sum_neg_distrib]
  have pair : ∀ (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ a b c d, R a b c d = -R b a c d) → (∀ a b c d, R a b c d = -R a b d c) →
      (∀ a b c d, R a b c d + R a c d b + R a d b c = 0) →
      ∀ a b c d, R a b c d = R c d a b := by
    intro R hA1 hA2 hB a b c d
    have b0 := hB a b c d
    have b1 := hB a b d c
    have b2 := hB a c b d
    have b3 := hB a c d b
    have b4 := hB a d b c
    have b5 := hB a d c b
    have b6 := hB b a c d
    have b7 := hB b a d c
    have b8 := hB b c a d
    have b9 := hB b c d a
    have b10 := hB b d a c
    have b11 := hB b d c a
    have b12 := hB c a b d
    have b13 := hB c a d b
    have b14 := hB c b a d
    have b15 := hB c b d a
    have b16 := hB c d a b
    have b17 := hB c d b a
    have b18 := hB d a b c
    have b19 := hB d a c b
    have b20 := hB d b a c
    have b21 := hB d b c a
    have b22 := hB d c a b
    have b23 := hB d c b a
    have A1_0 := hA1 a b c d
    have A1_1 := hA1 a b d c
    have A1_2 := hA1 a c b d
    have A1_3 := hA1 a c d b
    have A1_4 := hA1 a d b c
    have A1_5 := hA1 a d c b
    have A1_6 := hA1 b a c d
    have A1_7 := hA1 b a d c
    have A1_8 := hA1 b c a d
    have A1_9 := hA1 b c d a
    have A1_10 := hA1 b d a c
    have A1_11 := hA1 b d c a
    have A1_12 := hA1 c a b d
    have A1_13 := hA1 c a d b
    have A1_14 := hA1 c b a d
    have A1_15 := hA1 c b d a
    have A1_16 := hA1 c d a b
    have A1_17 := hA1 c d b a
    have A1_18 := hA1 d a b c
    have A1_19 := hA1 d a c b
    have A1_20 := hA1 d b a c
    have A1_21 := hA1 d b c a
    have A1_22 := hA1 d c a b
    have A1_23 := hA1 d c b a
    have A2_0 := hA2 a b c d
    have A2_1 := hA2 a b d c
    have A2_2 := hA2 a c b d
    have A2_3 := hA2 a c d b
    have A2_4 := hA2 a d b c
    have A2_5 := hA2 a d c b
    have A2_6 := hA2 b a c d
    have A2_7 := hA2 b a d c
    have A2_8 := hA2 b c a d
    have A2_9 := hA2 b c d a
    have A2_10 := hA2 b d a c
    have A2_11 := hA2 b d c a
    have A2_12 := hA2 c a b d
    have A2_13 := hA2 c a d b
    have A2_14 := hA2 c b a d
    have A2_15 := hA2 c b d a
    have A2_16 := hA2 c d a b
    have A2_17 := hA2 c d b a
    have A2_18 := hA2 d a b c
    have A2_19 := hA2 d a c b
    have A2_20 := hA2 d b a c
    have A2_21 := hA2 d b c a
    have A2_22 := hA2 d c a b
    have A2_23 := hA2 d c b a
    linarith
  have bianchi : ∀ a b c d : Fin 4,
      riemann g a b c d x + riemann g a c d b x + riemann g a d b c x = 0 := by
    intro a b c d
    have p1 : pd c (fun y => christoffel g a d b y) x
        = pd c (fun y => christoffel g a b d y) x := by
      congr 1
      funext y
      exact hΓ y a d b
    have p2 : pd d (fun y => christoffel g a c b y) x
        = pd d (fun y => christoffel g a b c y) x := by
      congr 1
      funext y
      exact hΓ y a c b
    have p3 : pd b (fun y => christoffel g a d c y) x
        = pd b (fun y => christoffel g a c d y) x := by
      congr 1
      funext y
      exact hΓ y a d c
    have e1 : (∑ e : Fin 4, christoffel g a c e x * christoffel g e d b x)
        = ∑ e : Fin 4, christoffel g a c e x * christoffel g e b d x :=
      Finset.sum_congr rfl fun e _ => by rw [hΓ x e d b]
    have e2 : (∑ e : Fin 4, christoffel g a d e x * christoffel g e c b x)
        = ∑ e : Fin 4, christoffel g a d e x * christoffel g e b c x :=
      Finset.sum_congr rfl fun e _ => by rw [hΓ x e c b]
    have e3 : (∑ e : Fin 4, christoffel g a b e x * christoffel g e d c x)
        = ∑ e : Fin 4, christoffel g a b e x * christoffel g e c d x :=
      Finset.sum_congr rfl fun e _ => by rw [hΓ x e d c]
    simp only [riemann, p1, p2, p3, e1, e2, e3]
    ring
  have rlb : ∀ a b c d : Fin 4,
      riemannLower g a b c d x + riemannLower g a c d b x + riemannLower g a d b c x = 0 := by
    intro a b c d
    simp only [riemannLower, Fin.sum_univ_four]
    have h0 := bianchi 0 b c d
    have h1 := bianchi 1 b c d
    have h2 := bianchi 2 b c d
    have h3 := bianchi 3 b c d
    linear_combination (g x a 0) * h0 + (g x a 1) * h1 + (g x a 2) * h2 + (g x a 3) * h3
  exact pair (fun a b c d => riemannLower g a b c d x) (fun a b c d => hA1 a b c d x)
    rla rlb a b c d

