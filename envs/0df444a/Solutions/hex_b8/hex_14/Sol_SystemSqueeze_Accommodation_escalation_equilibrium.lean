-- Prove2me | solution 1 for SystemSqueeze.Accommodation.escalation_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:37:32.371561+00:00
-- url     : https://prove2.me/submissions/84c1b83c-92c5-4c54-a201-3d8cf3608add

import Definitions.hex_41.hex_39.Def_SystemSqueeze_Accommodation_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SystemSqueeze.Accommodation

/-- §4.2 C, pp. 12–13: the unique price equilibrium of the escalation subgame is symmetric,
`P_{C_A} = P_{C_B} = UC/3 − γUI/(3(2−γ))` and `P_{I_A} = P_{I_B} = UI(1−γ)/(2−γ)`, and each
firm earns (gross of `K`)
`(UC(2−γ) − γUI)(UC(1+γ) − 2γUI)/(9(1+2γ)(2−γ)(1−γ)) + UI(UI(3−2γ²) − γUC(2−γ))/(3(1+2γ)(2−γ)²)`. -/
theorem _root_.solution (UC UI γ : ℝ) (h : Standing UC UI γ) (p : EscPrices) :
    (IsEscEq UC UI γ p ↔
      p.pCA = UC / 3 - γ * UI / (3 * (2 - γ)) ∧ p.pCB = UC / 3 - γ * UI / (3 * (2 - γ)) ∧
        p.pIA = UI * (1 - γ) / (2 - γ) ∧ p.pIB = UI * (1 - γ) / (2 - γ)) ∧
    (IsEscEq UC UI γ p →
      profitA2 UC UI γ p =
          (UC * (2 - γ) - γ * UI) * (UC * (1 + γ) - 2 * γ * UI) /
              (9 * (1 + 2 * γ) * (2 - γ) * (1 - γ)) +
            UI * (UI * (3 - 2 * γ ^ 2) - γ * UC * (2 - γ)) / (3 * (1 + 2 * γ) * (2 - γ) ^ 2) ∧
        profitB2 UC UI γ p =
          (UC * (2 - γ) - γ * UI) * (UC * (1 + γ) - 2 * γ * UI) /
              (9 * (1 + 2 * γ) * (2 - γ) * (1 - γ)) +
            UI * (UI * (3 - 2 * γ ^ 2) - γ * UC * (2 - γ)) / (3 * (1 + 2 * γ) * (2 - γ) ^ 2)) := by
  classical
  have hg := h.2.2.1
  have hlt := h.2.2.2.1
  let D : ℝ := (1+2*γ)*(1-γ)
  have hD : 0 < D := mul_pos (by linarith) (by linarith)
  have ha : 0 < 1+γ := by linarith
  have hk : 0 < 2-γ := by linarith
  let x := p.pCA
  let y := p.pIA
  let z := p.pCB
  let w := p.pIB
  let f1 : ℝ := (UC-2*x-z)*(1+γ)-γ*(2*UI-2*y-w)
  let f2 : ℝ := UI-2*y*(1+γ)+γ*w-γ*(UC-2*x-z)
  let f3 : ℝ := (UC-2*z-x)*(1+γ)-γ*(2*UI-2*w-y)
  let f4 : ℝ := UI-2*w*(1+γ)+γ*y-γ*(UC-2*z-x)
  have A (s t : ℝ) :
      profitA2 UC UI γ { p with pCA := x+s, pIA := y+t } =
      profitA2 UC UI γ p + (f1*s+f2*t-s^2-t^2-γ*(s-t)^2)/D := by
    dsimp [profitA2,qC2,qIA2,f1,f2,x,y,z,w,D]
    ring
  have B (s t : ℝ) :
      profitB2 UC UI γ { p with pCB := z+s, pIB := w+t } =
      profitB2 UC UI γ p + (f3*s+f4*t-s^2-t^2-γ*(s-t)^2)/D := by
    dsimp [profitB2,qC2,qIB2,f3,f4,x,y,z,w,D]
    ring
  have divnp (n d : ℝ) (hd : 0 < d) : n/d ≤ 0 ↔ n ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ hd : n/d ≤ 0 ↔ n ≤ 0*d)
  have zero (r : ℝ) (hr : ∀ s : ℝ, r*s-(1+γ)*s^2 ≤ 0) : r = 0 := by
    have hh := hr (r/(2*(1+γ)))
    have hd : 0 < 4*(1+γ) := by linarith
    have he : r*(r/(2*(1+γ)))-(1+γ)*(r/(2*(1+γ)))^2 = r^2/(4*(1+γ)) := by
      field_simp [ha.ne'] <;> ring
    rw [he] at hh
    nlinarith only [(divnp _ _ hd).mp hh,sq_nonneg r]
  have opt : IsEscEq UC UI γ p ↔ f1 = 0 ∧ f2 = 0 ∧ f3 = 0 ∧ f4 = 0 := by
    constructor
    · rintro ⟨PA,PB⟩
      refine ⟨zero _ ?_, zero _ ?_, zero _ ?_, zero _ ?_⟩
      · intro s
        have h0 := PA (x+s) (y+0)
        rw [A s 0] at h0
        have h1 : (f1*s+f2*0-s^2-(0:ℝ)^2-γ*(s-0)^2)/D ≤ 0 := by linarith only [h0]
        have h2 := (divnp _ _ hD).mp h1
        nlinarith only [h2]
      · intro s
        have h0 := PA (x+0) (y+s)
        rw [A 0 s] at h0
        have h1 : (f1*0+f2*s-(0:ℝ)^2-s^2-γ*(0-s)^2)/D ≤ 0 := by linarith only [h0]
        have h2 := (divnp _ _ hD).mp h1
        nlinarith only [h2]
      · intro s
        have h0 := PB (z+s) (w+0)
        rw [B s 0] at h0
        have h1 : (f3*s+f4*0-s^2-(0:ℝ)^2-γ*(s-0)^2)/D ≤ 0 := by linarith only [h0]
        have h2 := (divnp _ _ hD).mp h1
        nlinarith only [h2]
      · intro s
        have h0 := PB (z+0) (w+s)
        rw [B 0 s] at h0
        have h1 : (f3*0+f4*s-(0:ℝ)^2-s^2-γ*(0-s)^2)/D ≤ 0 := by linarith only [h0]
        have h2 := (divnp _ _ hD).mp h1
        nlinarith only [h2]
    · rintro ⟨h1,h2,h3,h4⟩
      constructor
      · intro a b
        have hh := A (a-x) (b-y)
        have ea : x+(a-x) = a := by ring
        have eb : y+(b-y) = b := by ring
        rw [ea,eb,h1,h2] at hh
        rw [hh]
        apply add_le_of_nonpos_right
        apply (divnp _ _ hD).mpr
        have hs := mul_nonneg hg.le (sq_nonneg ((a-x)-(b-y)))
        linarith only [hs,sq_nonneg (a-x),sq_nonneg (b-y)]
      · intro a b
        have hh := B (a-z) (b-w)
        have ea : z+(a-z) = a := by ring
        have eb : w+(b-w) = b := by ring
        rw [ea,eb,h3,h4] at hh
        rw [hh]
        apply add_le_of_nonpos_right
        apply (divnp _ _ hD).mpr
        have hs := mul_nonneg hg.le (sq_nonneg ((a-z)-(b-w)))
        linarith only [hs,sq_nonneg (a-z),sq_nonneg (b-w)]
  have eqs : IsEscEq UC UI γ p ↔
      x = UC/3-γ*UI/(3*(2-γ)) ∧ z = UC/3-γ*UI/(3*(2-γ)) ∧
        y = UI*(1-γ)/(2-γ) ∧ w = UI*(1-γ)/(2-γ) := by
    rw [opt]
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      change (UC-2*x-z)*(1+γ)-γ*(2*UI-2*y-w) = 0 at h1
      change UI-2*y*(1+γ)+γ*w-γ*(UC-2*x-z) = 0 at h2
      change (UC-2*z-x)*(1+γ)-γ*(2*UI-2*w-y) = 0 at h3
      change UI-2*w*(1+γ)+γ*y-γ*(UC-2*z-x) = 0 at h4
      have hh : (2+5*γ+2*γ^2)*(y-w) = 0 := by
        linear_combination -(1+γ)*(h2-h4)-γ*(h1-h3)
      have hpos : 0 < 2+5*γ+2*γ^2 := by positivity
      have yw : y = w := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hpos.ne')
      rw [← yw] at h1 h2 h3 h4
      have hh' : (1+γ)*(x-z) = 0 := by linear_combination h3-h1
      have xz : x = z := sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left ha.ne')
      rw [← xz] at h1 h2
      have yy : (1+2*γ)*(UI*(1-γ)-(2-γ)*y) = 0 := by
        linear_combination (1+γ)*h2+γ*h1
      have hy : UI*(1-γ)-(2-γ)*y = 0 :=
        (mul_eq_zero.mp yy).resolve_left (show 1+2*γ ≠ 0 by linarith)
      have hyy : y = UI*(1-γ)/(2-γ) :=
        (eq_div_iff hk.ne').mpr (by linear_combination -hy)
      have xx : (1+γ)*(3*(2-γ)*x-UC*(2-γ)+γ*UI) = 0 := by
        linear_combination -(2-γ)*h1-3*γ*hy
      have hx : 3*(2-γ)*x-UC*(2-γ)+γ*UI = 0 :=
        (mul_eq_zero.mp xx).resolve_left ha.ne'
      have hxx : x = UC/3-γ*UI/(3*(2-γ)) := by
        apply (sub_eq_zero.mp : x-(UC/3-γ*UI/(3*(2-γ))) = 0 → _)
        field_simp [hk.ne']
        nlinarith only [hx]
      exact ⟨hxx,xz.symm.trans hxx,hyy,yw.symm.trans hyy⟩
    · rintro ⟨hx,hz,hy,hw⟩
      dsimp only [f1,f2,f3,f4]
      rw [hx,hz,hy,hw]
      exact ⟨by field_simp [hk.ne'] <;> ring,by field_simp [hk.ne'] <;> ring,
        by field_simp [hk.ne'] <;> ring,by field_simp [hk.ne'] <;> ring⟩
  refine ⟨eqs,?_⟩
  intro hp
  obtain ⟨hx,hz,hy,hw⟩ := eqs.mp hp
  change p.pCA = _ at hx
  change p.pCB = _ at hz
  change p.pIA = _ at hy
  change p.pIB = _ at hw
  have hd1 : 1+2*γ ≠ 0 := by linarith
  have hd2 : 1-γ ≠ 0 := by linarith
  constructor <;> simp only [profitA2,profitB2,qC2,qIA2,qIB2,hx,hz,hy,hw] <;>
    field_simp [hk.ne',hd1,hd2] <;> ring


end SystemSqueeze.Accommodation
