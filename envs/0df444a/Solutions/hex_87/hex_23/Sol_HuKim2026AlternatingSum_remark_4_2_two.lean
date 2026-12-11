-- Prove2me | solution 1 for HuKim2026AlternatingSum.remark_4_2_two
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:07:42.031194+00:00
-- url     : https://prove2.me/submissions/264c180d-b4e8-44a9-8016-cc1e7b7e25b0

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Theorems.hex_30.hex_e7.Thm_HuKim2026AlternatingSum_branches
import Mathlib

open Polynomial Filter Topology HuKim2026AlternatingSum

namespace HuKimPadicAux_remark_4_2_two

theorem cast_eval (p : ℕ) [Fact p.Prime] (g : ℚ[X]) (x : ℚ) :
    ((g.eval x : ℚ) : ℚ_[p]) = (g.map (Rat.castHom ℚ_[p])).eval (x : ℚ_[p]) := by
  rw [eval_map, ← eq_ratCast (Rat.castHom ℚ_[p]) x, eval₂_at_apply]
  exact (eq_ratCast _ _).symm

theorem tendsto_cast_eval (p : ℕ) [Fact p.Prime] (g : ℚ[X]) (m : ℕ → ℕ)
    (hm : Tendsto (fun j => ((m j : ℕ) : ℚ_[p])) atTop (𝓝 0)) :
    Tendsto (fun j => ((g.eval ((m j : ℕ) : ℚ) : ℚ) : ℚ_[p])) atTop
      (𝓝 ((g.eval 0 : ℚ) : ℚ_[p])) := by
  have hc := (g.map (Rat.castHom ℚ_[p])).continuous
  have h := (hc.tendsto 0).comp hm
  have e0 : ((g.eval 0 : ℚ) : ℚ_[p]) = (g.map (Rat.castHom ℚ_[p])).eval 0 := by
    rw [cast_eval, Rat.cast_zero]
  rw [e0]
  refine h.congr fun j => ?_
  rw [Function.comp_apply, cast_eval, Rat.cast_natCast]

theorem cast_S_odd (p : ℕ) [Fact p.Prime] (f : ℚ[X]) (m : ℕ) (hm : Odd m) :
    ((S m f : ℚ) : ℚ_[p]) =
      (((Lam f : ℚ) : ℚ_[p]) + (((avgInv f).eval (m : ℚ) : ℚ) : ℚ_[p])) / 2 := by
  have h := (branches f m).2 hm
  have h' : S m f = (Lam f + (avgInv f).eval (m : ℚ)) / 2 := by linarith
  rw [h']
  push_cast
  ring

theorem cast_S_even (p : ℕ) [Fact p.Prime] (f : ℚ[X]) (m : ℕ) (hm : Even m) :
    ((S m f : ℚ) : ℚ_[p]) =
      (((Lam f : ℚ) : ℚ_[p]) - (((avgInv f).eval (m : ℚ) : ℚ) : ℚ_[p])) / 2 := by
  have h := (branches f m).1 hm
  have h' : S m f = (Lam f - (avgInv f).eval (m : ℚ)) / 2 := by linarith
  rw [h']
  push_cast
  ring

theorem tendsto_S_of_odd (p : ℕ) [Fact p.Prime] (f : ℚ[X]) (m : ℕ → ℕ)
    (hm : Tendsto (fun j => ((m j : ℕ) : ℚ_[p])) atTop (𝓝 0))
    (hodd : ∀ᶠ j in atTop, Odd (m j)) :
    Tendsto (fun j => ((S (m j) f : ℚ) : ℚ_[p])) atTop (𝓝 ((Lam f : ℚ) : ℚ_[p])) := by
  have hg := tendsto_cast_eval p (avgInv f) m hm
  have h1 : Tendsto (fun j => (((Lam f : ℚ) : ℚ_[p]) +
      (((avgInv f).eval ((m j : ℕ) : ℚ) : ℚ) : ℚ_[p])) / 2) atTop
      (𝓝 ((((Lam f : ℚ) : ℚ_[p]) + (((avgInv f).eval 0 : ℚ) : ℚ_[p])) / 2)) :=
    (tendsto_const_nhds.add hg).div_const 2
  have e : (((Lam f : ℚ) : ℚ_[p]) + (((avgInv f).eval 0 : ℚ) : ℚ_[p])) / 2
      = ((Lam f : ℚ) : ℚ_[p]) := by
    have : (avgInv f).eval 0 = Lam f := rfl
    rw [this, add_self_div_two]
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [hodd] with j hj
  exact (cast_S_odd p f (m j) hj).symm

theorem tendsto_S_of_even (p : ℕ) [Fact p.Prime] (f : ℚ[X]) (m : ℕ → ℕ)
    (hm : Tendsto (fun j => ((m j : ℕ) : ℚ_[p])) atTop (𝓝 0))
    (hev : ∀ᶠ j in atTop, Even (m j)) :
    Tendsto (fun j => ((S (m j) f : ℚ) : ℚ_[p])) atTop (𝓝 0) := by
  have hg := tendsto_cast_eval p (avgInv f) m hm
  have h1 : Tendsto (fun j => (((Lam f : ℚ) : ℚ_[p]) -
      (((avgInv f).eval ((m j : ℕ) : ℚ) : ℚ) : ℚ_[p])) / 2) atTop
      (𝓝 ((((Lam f : ℚ) : ℚ_[p]) - (((avgInv f).eval 0 : ℚ) : ℚ_[p])) / 2)) :=
    (tendsto_const_nhds.sub hg).div_const 2
  have e : (((Lam f : ℚ) : ℚ_[p]) - (((avgInv f).eval 0 : ℚ) : ℚ_[p])) / 2 = 0 := by
    have : (avgInv f).eval 0 = Lam f := rfl
    rw [this, sub_self, zero_div]
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [hev] with j hj
  exact (cast_S_even p f (m j) hj).symm

theorem freq_zero (p : ℕ) [Fact p.Prime] (u : ℕ → ℚ_[p]) (c : ℚ_[p])
    (hu : Tendsto u atTop (𝓝 c)) (hfreq : ∃ᶠ j in atTop, u j = 0) : c = 0 := by
  by_contra hc
  have h := hu.eventually_ne hc
  exact (hfreq.and_eventually h).exists.elim fun j hj => hj.2 hj.1

end HuKimPadicAux_remark_4_2_two

open HuKimPadicAux_remark_4_2_two

theorem solution (f : ℚ[X]) (m : ℕ → ℕ)
    (hm : Tendsto (fun j => ((m j : ℕ) : ℚ_[2])) atTop (𝓝 0)) :
    (∀ᶠ j in atTop, Even (m j)) ∧ Tendsto (fun j => ((S (m j) f : ℚ) : ℚ_[2])) atTop (𝓝 0) := by
  have hev : ∀ᶠ j in atTop, Even (m j) := by
    have h1 : ∀ᶠ j in atTop, ‖((m j : ℕ) : ℚ_[2])‖ < 1 :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hm).eventually (gt_mem_nhds one_pos)
    filter_upwards [h1] with j hj
    rw [Padic.norm_natCast_lt_one_iff] at hj
    exact even_iff_two_dvd.mpr hj
  exact ⟨hev, tendsto_S_of_even 2 f m hm hev⟩
