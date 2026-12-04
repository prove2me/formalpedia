-- Prove2me | solution 1 for GlobalTheory.ValConstOfPowEq.val_of_isCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:31:35.616421+00:00
-- url     : https://prove2.me/submissions/14d23f1b-5b36-43a7-80a5-2a565def385e

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_db.hex_a5.Thm_P2M_GlobalTheory_ValConstOfPowEq_res_pullU_res__21de8be184cf
import Theorems.hex_72.hex_30.Thm_GlobalTheory_ValConstOfPowEq_res_pullU_comp
import Theorems.hex_6a.hex_62.Thm_GlobalTheory_ValConstOfPowEq_res_pullU_congr
import Theorems.hex_46.hex_80.Thm_GlobalTheory_ValConstOfPowEq_wchart_pull_top
import Theorems.hex_8a.hex_71.Thm_GlobalTheory_ValConstOfPowEq_top_le_special
import Theorems.hex_c1.hex_70.Thm_GlobalTheory_ValConstOfPowEq_val_pull_unit
import Theorems.hex_4d.hex_35.Thm_GlobalTheory_ValConstOfPowEq_eval_constUnit
import Theorems.hex_3b.hex_e7.Thm_GlobalTheory_ValConstOfPowEq_eval_constUnit_id
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Z : Scheme.{0}} {f : Z ⟶ Spec (.of O)}
namespace GlobalTheory.ValConstOfPowEq
theorem _root_.solution {R C Γ₀ : Type} [CommRing R] [Field C] [Algebra R C]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation C Γ₀} (hv : v.Integers R)
    (ϖ : O) (hϖ : Irreducible ϖ) (D : LB Z) (sig : (D.pull (genericι f)).Gen)
    (M : ℕ) (n : ℤ) (gen : (lbPow D M).Gen) (hpow : PowEq f ϖ hϖ D sig M n gen)
    (φ : O →+* R) (ybar : Spec (.of R) ⟶ Z) (hf : ybar ≫ f = Spec.map (CommRingCat.ofHom φ))
    (y : Spec (.of C) ⟶ genericFibre f)
    (hy : y ≫ genericι f = Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ ybar)
    (j₀ : D.ι) (hj₀ : ybar ⁻¹ᵁ D.U j₀ = ⊤) (e : (D.pull ybar).Gen) (c : Cˣ)
    (hc : IsCoord f D sig ybar y e c) :
    v (c : C) ^ M = v (algebraMap R C (φ ϖ)) ^ n := by
  have htopY := top_le_generic D ybar y hy j₀ hj₀
  have htopS := top_le_special (C := C) D ybar j₀ hj₀
  have h1 := hc (fun _ => j₀) ⊤ htopY htopS
  let Φ := (res htopY).comp (pullU y ((D.pull (genericι f)).U (fun _ => j₀)))
  have h2 := (map_pow Φ _ M).symm.trans ((congrArg Φ (hpow (fun _ => j₀))).trans
    ((map_mul Φ _ _).trans (congrArg (· * _) (map_zpow Φ _ n))))
  rw [show Φ (sig.s (fun _ => j₀)) = _ from h1] at h2
  let w : Γ(Spec (.of C), ⊤)ˣ →* Γ₀ˣ :=
    Units.map (v.toMonoidWithZeroHom.toMonoidHom.comp (Scheme.ΓSpecIso (.of C)).hom.hom.toMonoidHom)
  have h3 := congrArg w h2
  rw [map_mul, map_pow, map_mul, map_zpow] at h3
  have hw1 : w (res htopS (pullU (Spec.map (CommRingCat.ofHom (algebraMap R C))) _
      (e.s (fun _ => j₀)))) = 1 :=
    Units.ext (val_pull_unit hv (wchart_pull_top D ybar j₀ hj₀) htopS (e.s (fun _ => j₀)))
  have hD' : ⊤ ≤ (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ ybar) ⁻¹ᵁ D.U j₀ := fun p _ =>
    show (Spec.map (CommRingCat.ofHom (algebraMap R C))).base p ∈ ybar ⁻¹ᵁ D.U j₀ by rw [hj₀]; trivial
  have hw2 : w (Φ (res (LB.wchart_le D (fun _ : PUnit => genericι f) (fun _ => j₀) PUnit.unit)
      (pullU (genericι f) (D.U j₀) (gen.s j₀)))) = 1 := by
    have q1 : Φ (res (LB.wchart_le D (fun _ : PUnit => genericι f) (fun _ => j₀) PUnit.unit)
        (pullU (genericι f) (D.U j₀) (gen.s j₀))) =
        res hD' (pullU (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ ybar) (D.U j₀) (gen.s j₀)) :=
      (res_pullU_res' _ _ _ _).trans ((res_pullU_comp _ _ _ _ _).trans (res_pullU_congr hy _ _ hD' _))
    rw [q1]
    exact Units.ext (val_pull_unit hv hj₀.ge hD' (pullU ybar (D.U j₀) (gen.s j₀)))
  have hw3 : (w (Φ (res le_top (constUnit (genericStr f) (unifUnit ϖ hϖ)))) : Γ₀) =
      v (algebraMap R C (φ ϖ)) := by
    have q1 : Φ (res le_top (constUnit (genericStr f) (unifUnit ϖ hϖ))) =
        res (le_top : ⊤ ≤ y ⁻¹ᵁ ⊤) (pullU y ⊤ (constUnit (genericStr f) (unifUnit ϖ hϖ))) :=
      res_pullU_res' _ _ _ _
    rw [q1]
    exact congrArg v (eval_constUnit ϖ hϖ φ ybar hf y hy le_top)
  have hw4 : (w (res le_top (constUnit (𝟙 (Spec (.of C))) c)) : Γ₀) = v (c : C) :=
    congrArg v (eval_constUnit_id c)
  rw [hw1, hw2, mul_one, mul_one] at h3
  have h4 := congrArg Units.val h3
  rw [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, hw4] at h4
  exact h4.trans (congrArg (· ^ n) hw3)
end GlobalTheory.ValConstOfPowEq
