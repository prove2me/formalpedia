-- Prove2me | solution 1 for WeakCosmicCensorship.riemann3_lowered_firstKind
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T10:55:35.996723+00:00
-- url     : https://prove2.me/submissions/a967a44e-6190-4732-92dd-84d6d63dc0b0

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime
open Set StrongCosmicCensorship
namespace WeakCosmicCensorship

/-- The symbol of the first kind: the Christoffel symbol of the induced metric contracted
with that metric. -/
noncomputable def firstKind_aux (h : Field3) (x : Coords3) (p q r : Fin 3) : ℝ :=
  ∑ e : Fin 3, christoffel3 h e p q x * h x e r

/-- The three-dimensional Christoffel symbol is symmetric in its two lower indices when the
metric is symmetric as a function of the point. -/
lemma christoffel3_symm_aux {h : Field3} {x : Coords3}
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a b c : Fin 3) :
    christoffel3 h a b c x = christoffel3 h a c b x := by
  simp only [christoffel3]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : pd3 b (fun z => h z d c) x = pd3 b (fun z => h z c d) x := by
    rw [funext (fun z => hsym z d c)]
  have h2 : pd3 c (fun z => h z b d) x = pd3 c (fun z => h z d b) x := by
    rw [funext (fun z => hsym z b d)]
  have h3 : pd3 d (fun z => h z b c) x = pd3 d (fun z => h z c b) x := by
    rw [funext (fun z => hsym z b c)]
  rw [h1, h2, h3]
  ring

/-- The symbol of the first kind is symmetric in its first two indices. -/
lemma firstKind_aux_symm_aux {h : Field3} {x : Coords3}
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (p q r : Fin 3) :
    firstKind_aux h x p q r = firstKind_aux h x q p r := by
  simp only [firstKind_aux]
  exact Finset.sum_congr rfl fun e _ => by rw [christoffel3_symm_aux hsym e p q]

/-- The quadratic term of the lowered Riemann tensor, with the metric absorbed into the
symbol of the first kind. -/
private lemma gauss_quad_aux {h : Field3} {x : Coords3}
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a b c d : Fin 3) :
    ∑ e : Fin 3, h x a e * (∑ f : Fin 3,
        christoffel3 h e c f x * christoffel3 h f d b x)
      = ∑ e : Fin 3, firstKind_aux h x e c a * christoffel3 h e b d x := by
  have h1 : ∀ e : Fin 3, h x a e * (∑ f : Fin 3,
        christoffel3 h e c f x * christoffel3 h f d b x)
      = ∑ f : Fin 3, (christoffel3 h e c f x * h x e a) * christoffel3 h f d b x := by
    intro e
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hsym x a e]
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ f : Fin 3, (∑ e : Fin 3, (christoffel3 h e c f x * h x e a)
        * christoffel3 h f d b x)
      = firstKind_aux h x c f a * christoffel3 h f d b x := by
    intro f
    rw [← Finset.sum_mul]
    rfl
  simp only [h2]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [firstKind_aux_symm_aux hsym c f a, christoffel3_symm_aux hsym f d b]

/-- The lowered three-dimensional Riemann tensor in terms of the symbol of the first kind:
`h_ae R^e{}_{bcd} = h_ae (∂_c Γ^e_bd − ∂_d Γ^e_bc) + Γ_eca Γ^e_bd − Γ_eda Γ^e_bc`. -/
lemma riemann3_lowered_firstKind_aux {h : Field3} {x : Coords3}
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a b c d : Fin 3) :
    ∑ e : Fin 3, h x a e * riemann3 h e b c d x
      = ∑ e : Fin 3,
          h x a e * (pd3 c (christoffel3 h e b d) x - pd3 d (christoffel3 h e b c) x)
        + ∑ e : Fin 3, firstKind_aux h x e c a * christoffel3 h e b d x
        - ∑ e : Fin 3, firstKind_aux h x e d a * christoffel3 h e b c x := by
  have hd1 : ∀ e : Fin 3,
      pd3 c (christoffel3 h e d b) x = pd3 c (christoffel3 h e b d) x := by
    intro e
    have hfun : christoffel3 h e d b = christoffel3 h e b d := by
      funext y
      exact christoffel3_symm_aux hsym e d b
    rw [hfun]
  have hd2 : ∀ e : Fin 3,
      pd3 d (christoffel3 h e c b) x = pd3 d (christoffel3 h e b c) x := by
    intro e
    have hfun : christoffel3 h e c b = christoffel3 h e b c := by
      funext y
      exact christoffel3_symm_aux hsym e c b
    rw [hfun]
  have hexp : ∀ e : Fin 3, h x a e * riemann3 h e b c d x
      = h x a e * (pd3 c (christoffel3 h e b d) x - pd3 d (christoffel3 h e b c) x)
        + h x a e * (∑ f : Fin 3, christoffel3 h e c f x * christoffel3 h f d b x)
        - h x a e * (∑ f : Fin 3, christoffel3 h e d f x * christoffel3 h f c b x) := by
    intro e
    rw [riemann3, hd1 e, hd2 e]
    ring
  simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [gauss_quad_aux hsym a b c d, gauss_quad_aux hsym a b d c]

/-- The lowered three-dimensional Riemann tensor in terms of the symbol of the first kind. -/
theorem _root_.solution (h : Field3) (x : Coords3)
    (hsym : ∀ z : Coords3, ∀ a b : Fin 3, h z a b = h z b a) (a b c d : Fin 3) :
    ∑ e : Fin 3, h x a e * riemann3 h e b c d x
      = ∑ e : Fin 3,
          h x a e * (pd3 c (christoffel3 h e b d) x - pd3 d (christoffel3 h e b c) x)
        + ∑ e : Fin 3, (∑ f : Fin 3, christoffel3 h f e c x * h x f a)
            * christoffel3 h e b d x
        - ∑ e : Fin 3, (∑ f : Fin 3, christoffel3 h f e d x * h x f a)
            * christoffel3 h e b c x := by
  simpa only [firstKind_aux] using
    riemann3_lowered_firstKind_aux (h := h) (x := x) hsym a b c d

end WeakCosmicCensorship

#print axioms solution
