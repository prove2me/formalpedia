-- Prove2me | solution 1 for ssc_d1_packet_traversal
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:37.272364+00:00
-- url     : https://prove2.me/submissions/de9ec8f9-1a98-40fa-8ad7-4a629204b221

import Definitions.hex_d6.hex_39.Def_SscModeEnumeration
import Theorems.hex_cb.hex_23.Thm_ssc_d1_traversal_size
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


theorem solution (v levels packets i a m u p : ℕ) (hp : 0<p) (hu : 0<u) (hk : 0<packets) (ia : i ≤ a)
    (tier : Fin v → Fin levels) (atTile : Fin v → Fin packets × Fin (2^(i+1)))
    (unique : Function.Injective (fun z => (tier z,atTile z)))
    (packing : packets*2^a≤3*m) (precision : u*p≤41*m*2^(a-i)) :
    (Ssc.D1.prefixCount (List.ofFn (fun j => (tier j).val)) (p-1) : ℝ) ≤
      ((v:ℝ)+1)*Real.exp ((1+∑' h : ℕ, 1/((h:ℝ)+1)^2)*(16*(m:ℝ)/Real.sqrt u)) := by
  classical
  let g := packets*2^(i+1)
  let D := (2:ℕ)^(a-i)
  have gp : 0<g := Nat.mul_pos hk (Nat.two_pow_pos _)
  have mult (j : Fin levels) : (Finset.univ.filter (fun z => tier z=j)).card ≤ g := by
    let S := Finset.univ.filter (fun z => tier z=j)
    let f := fun z : S => atTile z.val
    have injective : Function.Injective f := by
      intro x y eq
      apply Subtype.ext
      apply unique
      exact Prod.ext ((Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp y.property).2.symm) eq
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,S,g] using Fintype.card_le_of_injective f injective
  have bound := ssc_d1_traversal_size v levels g p gp hp tier mult
  have slots : g*D≤6*m := by
    calc
      _ = 2*(packets*2^a) := by
        dsimp [g,D]
        rw [mul_assoc,←pow_add,show i+1+(a-i)=a+1 by omega,pow_succ]
        ring
      _ ≤ 2*(3*m) := Nat.mul_le_mul_left _ packing
      _ = _ := by ring
  have product : (g*p*u)*D ≤ (246*m^2)*D := by
    calc
      _ = (g*D)*(u*p) := by ring
      _ ≤ (6*m)*(41*m*D) := Nat.mul_le_mul slots precision
      _ = _ := by ring
  have bitbound : (g:ℝ)*p*u≤246*(m:ℝ)^2 := by
    exact_mod_cast (Nat.le_of_mul_le_mul_right product (show 0<D by dsimp [D];positivity))
  have up : 0<(u:ℝ) := by exact_mod_cast hu
  have rad : 0≤(g:ℝ)*p := by positivity
  have roots : Real.sqrt ((g:ℝ)*p) ≤ 16*m/Real.sqrt u := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr up)).mpr
    rw [←Real.sqrt_mul rad]
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (m:ℝ)]
  exact bound.trans (by gcongr)
