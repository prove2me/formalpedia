-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.X_sub_X_mul_divDiff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:01:56.468625+00:00
-- url     : https://prove2.me/submissions/a6505389-8fb9-453f-8315-29471e667ca5

import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries

namespace FG
open GroundTheory.Arith.Abelian PowerSeries
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
lemma fixV : vStep W (formalV W) = formalV W := (existsUnique_vStep W).exists.choose_spec
lemma zwf : zwPoly (W.map C) PowerSeries.X (formalW W) = 0 := by
  have h : zwPoly (W.map C) PowerSeries.X (formalW W) = PowerSeries.X ^ 3 * (vStep W (formalV W) - formalV W) := by
    unfold zwPoly formalW vStep
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
    ring
  rw [h, fixV, sub_self, mul_zero]
lemma mapW {S : Type*} [CommRing S] (f : R →+* S) : PowerSeries.map f (formalW W) = formalW (W.map f) := by
  have hv : PowerSeries.map f (formalV W) = formalV (W.map f) := by
    have h1 : vStep (W.map f) (PowerSeries.map f (formalV W)) = PowerSeries.map f (formalV W) := by
      conv_rhs => rw [← fixV W]
      unfold vStep
      simp [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
    exact (existsUnique_vStep (W.map f)).unique h1 (fixV _)
  unfold formalW
  rw [map_mul, map_pow, PowerSeries.map_X, hv]
lemma cW : PowerSeries.constantCoeff (formalW W) = 0 := by
  simp [formalW]
lemma c1W : PowerSeries.coeff 1 (formalW W) = 0 := by
  unfold formalW
  rw [PowerSeries.coeff_X_pow_mul']
  simp
lemma cslope : MvPowerSeries.constantCoeff (addSlope W) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact c1W W
lemma XXdd (f : PowerSeries R) : (MvPowerSeries.X 1 - MvPowerSeries.X 0) * divDiff f = PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) f - PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) f := by
  classical
  have hs : ∀ (i : Fin 2) (d : Fin 2 →₀ ℕ), MvPowerSeries.coeff d (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) f) =
      if d = Finsupp.single i (d i) then PowerSeries.coeff (d i) f else 0 := by
    intro i d
    rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X i)]
    have : ∀ n : ℕ, PowerSeries.coeff n f • MvPowerSeries.coeff d ((MvPowerSeries.X i : MvPowerSeries (Fin 2) R) ^ n) =
        if d = Finsupp.single i n then PowerSeries.coeff n f else 0 := by
      intro n
      rw [MvPowerSeries.coeff_X_pow]; split <;> simp
    simp only [this]
    rw [finsum_eq_single _ (d i)]
    intro n hn
    rw [if_neg]
    intro h
    apply hn
    rw [h]; simp
  have hdd : ∀ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d (divDiff f) = PowerSeries.coeff (d 0 + d 1 + 1) f := fun d => rfl
  have hX : ∀ (i : Fin 2) (d : Fin 2 →₀ ℕ), MvPowerSeries.coeff d (MvPowerSeries.X i * divDiff f) =
      if d i = 0 then 0 else PowerSeries.coeff (d 0 + d 1) f := by
    intro i d
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    by_cases h : d i = 0
    · rw [if_pos h, if_neg]
      rw [Finsupp.single_le_iff]; omega
    · rw [if_neg h, if_pos (by rw [Finsupp.single_le_iff]; omega), one_mul, hdd]
      congr 2
      fin_cases i <;> simp at h ⊢ <;> omega
  have e1 : ∀ d : Fin 2 →₀ ℕ, d = Finsupp.single 1 (d 1) ↔ d 0 = 0 := by
    intro d
    constructor
    · intro h; rw [h]; simp
    · intro h; ext j; fin_cases j <;> simp [h]
  have e0 : ∀ d : Fin 2 →₀ ℕ, d = Finsupp.single 0 (d 0) ↔ d 1 = 0 := by
    intro d
    constructor
    · intro h; rw [h]; simp
    · intro h; ext j; fin_cases j <;> simp [h]
  ext d
  rw [sub_mul, map_sub, map_sub, hX, hX, hs, hs]
  simp only [e0, e1]
  by_cases h0 : d 0 = 0 <;> by_cases h1 : d 1 = 0 <;> simp [h0, h1]
lemma wX1 : wAt W (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = addSlope W * MvPowerSeries.X 1 + addIntercept W := by
  have h := XXdd (formalW W)
  unfold addIntercept addSlope wAt
  linear_combination -h
lemma wc {τ : Type*} {u : MvPowerSeries τ R} (hu : MvPowerSeries.constantCoeff u = 0) : MvPowerSeries.constantCoeff (wAt W u) = 0 := by
  unfold wAt formalW
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hu
  rw [← PowerSeries.coe_substAlgHom hs, map_mul, map_pow, PowerSeries.substAlgHom_X, map_mul, map_pow, hu]
  simp
lemma cint : MvPowerSeries.constantCoeff (addIntercept W) = 0 := by
  unfold addIntercept
  rw [map_sub, map_mul, wc W (MvPowerSeries.constantCoeff_X 0), MvPowerSeries.constantCoeff_X, mul_zero, sub_zero]
lemma csB : MvPowerSeries.constantCoeff (secantB (W.map MvPowerSeries.C) (addSlope W)) = 1 := by
  unfold secantB
  simp [cslope]
lemma cZ : MvPowerSeries.constantCoeff (thirdZ W) = 0 := by
  unfold thirdZ secantA
  simp [cslope, cint, MvPowerSeries.constantCoeff_X]
lemma cTW : MvPowerSeries.constantCoeff (thirdW W) = 0 := by
  unfold thirdW; simp [cslope, cint]
lemma cnd : MvPowerSeries.constantCoeff (negDen W) = 1 := by
  unfold negDen; simp [cZ, cTW]
lemma zwAt {τ : Type*} {u : MvPowerSeries τ R} (hu : MvPowerSeries.constantCoeff u = 0) : zwPoly (W.map MvPowerSeries.C) u (wAt W u) = 0 := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hu
  have h := congrArg (PowerSeries.substAlgHom hs) (zwf W)
  have hC : ∀ r : R, PowerSeries.substAlgHom hs (PowerSeries.C r) = MvPowerSeries.C r := by
    intro r
    have := (PowerSeries.substAlgHom hs).commutes r
    simpa [MvPowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply] using this
  rw [map_zero] at h
  rw [← h]
  unfold zwPoly wAt
  rw [← PowerSeries.coe_substAlgHom hs]
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_sub, map_add, map_mul, map_pow, hC, PowerSeries.substAlgHom_X]
section
variable {S : Type*} [CommRing S] (f : R →+* S)
lemma mapSlope : MvPowerSeries.map f (addSlope W) = addSlope (W.map f) := by
  ext d
  rw [MvPowerSeries.coeff_map]
  change f (PowerSeries.coeff (d 0 + d 1 + 1) (formalW W)) = PowerSeries.coeff (d 0 + d 1 + 1) (formalW (W.map f))
  rw [← mapW, PowerSeries.coeff_map]
lemma mapwAt (i : Fin 2) : MvPowerSeries.map f (wAt W (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) = wAt (W.map f) (MvPowerSeries.X i) := by
  unfold wAt
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.X i), MvPowerSeries.map_X, mapW]
lemma mapInt : MvPowerSeries.map f (addIntercept W) = addIntercept (W.map f) := by
  unfold addIntercept
  rw [map_sub, map_mul, mapSlope, mapwAt, MvPowerSeries.map_X]
lemma mapInv {τ : Type*} (φ : MvPowerSeries τ R) (h : MvPowerSeries.constantCoeff φ = 1) :
    MvPowerSeries.map f (MvPowerSeries.invOfUnit φ 1) = MvPowerSeries.invOfUnit (MvPowerSeries.map f φ) 1 := by
  have h' : MvPowerSeries.constantCoeff (MvPowerSeries.map f φ) = 1 := by
    rw [MvPowerSeries.constantCoeff_map, h, map_one]
  have a := MvPowerSeries.mul_invOfUnit φ 1 (by simpa using h)
  have b := MvPowerSeries.mul_invOfUnit (MvPowerSeries.map f φ) 1 (by simpa using h')
  have a' := congrArg (MvPowerSeries.map f) a
  rw [map_mul, map_one] at a'
  calc MvPowerSeries.map f (MvPowerSeries.invOfUnit φ 1)
      = (MvPowerSeries.map f φ * MvPowerSeries.invOfUnit (MvPowerSeries.map f φ) 1) * MvPowerSeries.map f (MvPowerSeries.invOfUnit φ 1) := by rw [b, one_mul]
    _ = (MvPowerSeries.map f φ * MvPowerSeries.map f (MvPowerSeries.invOfUnit φ 1)) * MvPowerSeries.invOfUnit (MvPowerSeries.map f φ) 1 := by ring
    _ = _ := by rw [a', one_mul]
lemma mapsec : (W.map (MvPowerSeries.C : R →+* MvPowerSeries (Fin 2) R)).map (MvPowerSeries.map f) = (W.map f).map MvPowerSeries.C := by
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  ext1 r
  simp
lemma mapB : MvPowerSeries.map f (secantB (W.map MvPowerSeries.C) (addSlope W)) = secantB ((W.map f).map MvPowerSeries.C) (addSlope (W.map f)) := by
  rw [← mapsec, ← mapSlope]
  unfold secantB
  simp only [WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_add, map_mul, map_pow, map_one]
lemma mapA : MvPowerSeries.map f (secantA (W.map MvPowerSeries.C) (addSlope W) (addIntercept W)) = secantA ((W.map f).map MvPowerSeries.C) (addSlope (W.map f)) (addIntercept (W.map f)) := by
  rw [← mapsec, ← mapSlope, ← mapInt]
  unfold secantA
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_add, map_mul, map_pow, map_ofNat]
lemma mapZ : MvPowerSeries.map f (thirdZ W) = thirdZ (W.map f) := by
  unfold thirdZ
  rw [map_sub, map_sub, map_neg, map_mul, mapInv f _ (csB W), mapA, mapB, MvPowerSeries.map_X, MvPowerSeries.map_X]
lemma mapTW : MvPowerSeries.map f (thirdW W) = thirdW (W.map f) := by
  unfold thirdW
  rw [map_add, map_mul, mapSlope, mapZ, mapInt]
lemma mapnd : MvPowerSeries.map f (negDen W) = negDen (W.map f) := by
  unfold negDen
  simp only [map_sub, map_one, map_mul, mapZ, mapTW, MvPowerSeries.map_C, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
lemma mapS : MvPowerSeries.map f (addSeries W) = addSeries (W.map f) := by
  unfold addSeries
  rw [map_mul, map_neg, mapZ, mapInv f _ (cnd W), mapnd]
end
end FG
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
theorem _root_.solution (f : PowerSeries R) :
    (MvPowerSeries.X 1 - MvPowerSeries.X 0) * divDiff f =
      PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) f -
        PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) f  := by
  exact FG.XXdd f
