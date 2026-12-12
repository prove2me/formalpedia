-- Prove2me | solution 1 for NonAbelianSidonDichotomy.dic_universal_qsidon_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:13:28.545531+00:00
-- url     : https://prove2.me/submissions/f7b7be11-78bd-4162-a090-6d0affd7e0bf

import Mathlib
import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {H : Type} (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) (hz1 : z ≠ Hops.one) (U : H → Prop)
    (hU : IsLSidon Hops.toGroupOps U) :
    IsLSidon (dicGenOps Hops z hz2) (fun p => if p.2 then p.1 = Hops.one else U p.1) := by
  let inst : CommGroup H :=
    { mul := Hops.mul, one := Hops.one, inv := Hops.inv
      mul_assoc := Hops.mul_assoc, one_mul := Hops.one_mul, mul_one := Hops.mul_one
      inv_mul_cancel := Hops.inv_mul, mul_comm := Hops.mul_comm }
  have em : ∀ x y : H, Hops.mul x y = x * y := fun _ _ => rfl
  have ei : ∀ x : H, Hops.inv x = x⁻¹ := fun _ => rfl
  have e1 : Hops.one = (1 : H) := rfl
  have hU' : ∀ a b c d : H, U a → U b → U c → U d → a ≠ b → c ≠ d →
      a * b⁻¹ = c * d⁻¹ → a = c ∧ b = d := fun a b c d => hU a b c d
  have hzz : z * z = 1 := hz2
  have hz1' : z ≠ 1 := hz1
  have key : ∀ x y : H, U x → U y → x * z = y → False := by
    intro x y hx hy hxy
    subst hxy
    have hne : x * z ≠ x := by intro h; apply hz1'; simpa using h
    have := hU' (x * z) x x (x * z) hy hx hx hy hne (Ne.symm hne) (by
      have : z⁻¹ = z := by rw [inv_eq_iff_mul_eq_one]; exact hzz
      simp only [mul_inv_rev, this]; rw [mul_comm x z]; simp [mul_assoc])
    exact hne this.1
  rintro ⟨a, ba⟩ ⟨b, bb⟩ ⟨c, bc⟩ ⟨d, bd⟩ ha hb hc hd hab hcd h
  cases ba <;> cases bb <;> cases bc <;> cases bd <;>
    simp [dicGenOps] at ha hb hc hd hab hcd h ⊢
  all_goals simp only [em, ei, e1] at *
  · exact hU' a b c d ha hb hc hd hab hcd h
  · exact absurd (hc.trans hd.symm) hcd
  · subst hb hd
    refine ⟨?_, rfl⟩
    simp only [one_mul] at h
    exact mul_right_cancel h
  · subst hb hc
    simp only [one_mul, inv_inv] at h
    exact (key a d ha hd h).elim
  · subst ha hd
    simp only [one_mul, inv_inv] at h
    exact (key c b hc hb h.symm).elim
  · subst ha hc
    simp only [one_mul, inv_inv] at h
    exact ⟨rfl, h⟩
  · exact absurd (ha.trans hb.symm) hab
  · exact absurd (ha.trans hb.symm) hab
