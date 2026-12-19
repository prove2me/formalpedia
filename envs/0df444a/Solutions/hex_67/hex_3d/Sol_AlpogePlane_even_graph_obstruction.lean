-- Prove2me | solution 1 for AlpogePlane.even_graph_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T16:04:34.386029+00:00
-- url     : https://prove2.me/submissions/59c0cf0e-cda0-43cf-b809-b58f85a0e4df

import Definitions.hex_8c.hex_3c.Def_AlpogePlane
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace AlpogePlane
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace E
/-- At each point, one gradient acts on every input direction. -/
theorem linear (p : E) (u : V) : ∃ l : V, ∀ v, D u v p = dot l v := by
  induction p with
  | X => exact ⟨⟨1,0,0⟩,by simp [D,dot]⟩
  | Y => exact ⟨⟨0,1,0⟩,by simp [D,dot]⟩
  | Z => exact ⟨⟨0,0,1⟩,by simp [D,dot]⟩
  | C a => exact ⟨⟨0,0,0⟩,by simp [D,dot]⟩
  | plus p q hp hq =>
    obtain ⟨l,hl⟩ := hp
    obtain ⟨r,hr⟩ := hq
    refine ⟨⟨l.x+r.x,l.y+r.y,l.z+r.z⟩,fun v => ?_⟩
    rw [D,hl,hr]
    simp only [dot]
    ring
  | times p q hp hq =>
    obtain ⟨l,hl⟩ := hp
    obtain ⟨r,hr⟩ := hq
    refine ⟨⟨l.x*val u q+val u p*r.x,l.y*val u q+val u p*r.y,
      l.z*val u q+val u p*r.z⟩,fun v => ?_⟩
    rw [D,hl,hr]
    simp only [dot]
    ring
end E
open E
theorem eval_comp (f : Map3) (u : V) (p : E) :
    val u (comp f p) = val (image f u) p := by
  induction p <;> simp_all [comp,val,image]

theorem chain (f : Map3) (u v : V) (p : E) :
    D u v (comp f p) = D (image f u) (tangent f u v) p := by
  induction p with
  | X | Y | Z | C => rfl
  | plus p q hp hq => simp only [comp,D,hp,hq]
  | times p q hp hq => simp only [comp,D,hp,hq,eval_comp]

theorem addE (p q : E) : p + q = plus p q := rfl
theorem mulE (p q : E) : p * q = times p q := rfl

theorem collide : image F O = W ∧ image F A = W ∧ image F B = W := by
  unfold image F O A B W
  simp only [addE,mulE,val]
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> ring

/-- The three determinants are dependent for any two output gradients. -/
theorem row_relation (l r : V) (d : ℂ) :
    J l r A d + J l r B (-d) + (4*d+52)*J l r O 0 = 0 := by
  have jo : tangent F O (dir 0) = ⟨0,-3/4,2⟩ ∧ tangent F O ey = ⟨0,1,0⟩ := by
    simp only [tangent,F,addE,mulE,O,dir,ey,D,val]
    constructor <;> congr 1 <;> ring
  have ja : tangent F A (dir d) = ⟨-d/8-9/16,3*d/4+3/8,-d-17/2⟩ ∧
      tangent F A ey = ⟨-3/8,25/4,-3⟩ := by
    simp only [tangent,F,addE,mulE,A,dir,ey,D,val]
    constructor <;> congr 1 <;> ring
  have jb : tangent F B (dir (-d)) = ⟨d/8+9/16,3*d/4+3/8,-d-17/2⟩ ∧
      tangent F B ey = ⟨3/8,25/4,-3⟩ := by
    simp only [tangent,F,addE,mulE,B,dir,ey,D,val]
    constructor <;> congr 1 <;> ring
  simp only [J,jo.1,jo.2,ja.1,ja.2,jb.1,jb.2,area,dot]
  ring

theorem dy_zero (g : E) (x : ℂ) : D (base x) ⟨0,0,0⟩ g = 0 := by
  obtain ⟨l,h⟩ := linear g (base x)
  rw [h]
  simp [dot]

theorem local_jac (g p q : E) (l r : V)
    (hl : ∀ v, D W v p = dot l v) (hr : ∀ v, D W v q = dot r v)
    (x y z : ℂ) (hz : val (base x) g = z) (hw : image F ⟨x,y,z⟩ = W) :
    jac (output g p) (output g q) x y = J l r ⟨x,y,z⟩ (D (base x) ex g) := by
  have hg : image (graph g) (at2 x y) = ⟨x,y,z⟩ := by
    simp only [image,graph,eval_comp,val,at2]
    rw [← hz]; rfl
  have hx : tangent (graph g) (at2 x y) ex = dir (D (base x) ex g) := by
    simp only [tangent,graph,chain]; rfl
  have hy : tangent (graph g) (at2 x y) ey = ey := by
    simp only [tangent,graph,chain]
    change V.mk 0 1 (D (base x) ⟨0,0,0⟩ g) = ey
    rw [dy_zero]; rfl
  simp only [jac,output,chain,hg,hx,hy,hw,hl,hr,J,area]

/-- Only the values and first derivatives at the three points are required. -/
theorem slope (g p q : E)
    (h0 : val (base 0) g = -1/4) (ha : val (base 1) g = 13/2)
    (hb : val (base (-1)) g = 13/2)
    (hz : D (base 0) ex g = 0)
    (hs : D (base (-1)) ex g = -D (base 1) ex g)
    (hk : Keller g p q) : D (base 1) ex g = -27/2 := by
  obtain ⟨k,hk,h⟩ := hk
  obtain ⟨l,hl⟩ := linear p W
  obtain ⟨r,hr⟩ := linear q W
  have jo := local_jac g p q l r hl hr 0 0 _ h0 collide.1
  have ja := local_jac g p q l r hl hr 1 (-3/2) _ ha collide.2.1
  have jb := local_jac g p q l r hl hr (-1) (3/2) _ hb collide.2.2
  rw [h,hz] at jo
  rw [h] at ja
  rw [h,hs] at jb
  have e := row_relation l r (D (base 1) ex g)
  unfold A B O at e
  rw [← ja,← jb,← jo] at e
  have factor : (D (base 1) ex g + 27/2)*k = 0 := by
    linear_combination e / 4
  have z := (mul_eq_zero.mp factor).resolve_right hk
  linear_combination z

theorem even_slope (h p q : E) (ho : val (base 0) h = -1/4)
    (ha : val (base 1) h = 13/2) (hk : Keller (evenGraph h) p q) :
    D (base 1) ex (evenGraph h) = -27/2 := by
  have e : ∀ x, val (base x) (evenGraph h) = val (base (x*x)) h := by
    intro x
    rw [evenGraph, eval_comp]; rfl
  have f : ∀ x, D (base x) ex (evenGraph h) = D (base (x*x)) ⟨1*x+x*1,0,0⟩ h := by
    intro x
    rw [evenGraph,chain]; rfl
  apply slope _ p q _ _ _ _ _ hk
  · simpa only [e,zero_mul] using ho
  · simpa only [e,one_mul] using ha
  · rw [e,neg_mul_neg,one_mul,ha]
  · simp only [f,zero_mul,mul_zero,zero_add,dy_zero]
  · obtain ⟨l,hl⟩ := linear h (base 1)
    simp only [f,neg_mul_neg,one_mul,mul_one,hl,dot]
    ring

theorem quartic_necessary (a b : ℂ) (p q : E)
    (ha : val (base 1) (quartic a b) = 13/2)
    (hk : Keller (quartic a b) p q) : a = 81/4 ∧ b = -27/2 := by
  have h := slope (quartic a b) p q (by
      simp only [quartic,addE,mulE,val,base]; ring) ha (by
      simp only [quartic,addE,mulE,val,base] at ha ⊢
      linear_combination ha) (by
      simp only [quartic,addE,mulE,D,val,base,ex]; ring) (by
      simp only [quartic,addE,mulE,D,val,base,ex]; ring) hk
  simp only [quartic,addE,mulE,val,D,base,ex] at ha h
  constructor
  · linear_combination 2*ha - h/2
  · linear_combination h/2 - ha

theorem quadratic_impossible (p q : E) : ¬ Keller (quartic (27/4) 0) p q := by
  intro hk
  have h := quartic_necessary (27/4) 0 p q (by
    simp only [quartic,addE,mulE,val,base]; ring) hk
  exact (by norm_num : (0 : ℂ) ≠ -27/2) h.2

end AlpogePlane

open AlpogePlane
theorem solution :
    (∀ h p q : AlpogePlane.E, AlpogePlane.E.val (base 0) h = -1/4 → AlpogePlane.E.val (base 1) h = 13/2 →
      Keller (evenGraph h) p q → AlpogePlane.E.D (base 1) ex (evenGraph h) = -27/2) ∧
    (∀ (a b : ℂ) (p q : AlpogePlane.E), AlpogePlane.E.val (base 1) (quartic a b) = 13/2 →
      Keller (quartic a b) p q → a = 81/4 ∧ b = -27/2) ∧
    (∀ p q : AlpogePlane.E, ¬ Keller (quartic (27/4) 0) p q) := by
  exact ⟨even_slope, quartic_necessary, quadratic_impossible⟩
end
