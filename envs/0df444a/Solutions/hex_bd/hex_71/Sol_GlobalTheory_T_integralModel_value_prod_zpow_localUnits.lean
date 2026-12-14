-- Prove2me | solution 1 for GlobalTheory.T.integralModel_value_prod_zpow_localUnits
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:48:11.744749+00:00
-- url     : https://prove2.me/submissions/a7bf165f-1826-4457-afcb-a17596ae6941

import Mathlib
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelValueProdZpowLocalUnits
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_93.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelValueProdZpowLocalUnitsStatement
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000

theorem solution : ∀ {o' Ω : Type} [CommRing o'] [Field Ω] [Algebra o' Ω] (M : RatModel o' Ω) {K : Type} [Field K] (y : Sp K ⟶ M.Z) (z : M.Z), (∀ w, y w ⤳ z) → ∀ {ι : Type} (s : Finset ι) (f : ι → Ω) (m : ι → ℤ), (∀ i, f i ≠ 0 ∧ f i ∈ M.O z ∧ (f i)⁻¹ ∈ M.O z) → M.val y (∏ i ∈ s, f i ^ m i) = ∏ i ∈ s, M.val y (f i) ^ m i := by
  intro o' Ω _ _ _ M K _ y z hyz ι s f m hf
  let u : ι → (M.O z)ˣ := fun i =>
    { val := ⟨f i, (hf i).2.1⟩
      inv := ⟨(f i)⁻¹, (hf i).2.2⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ (hf i).1)
      inv_val := Subtype.ext (inv_mul_cancel₀ (hf i).1) }
  let ψ : (M.O z)ˣ →* Ωˣ := Units.map (M.O z).val.toRingHom.toMonoidHom
  have hψ : ∀ v : (M.O z)ˣ, ((ψ v : Ωˣ) : Ω) = ((v : M.O z) : Ω) := fun v => rfl
  have hu : ∀ i, ((u i : M.O z) : Ω) = f i := fun i => rfl
  have h1 : ∏ i ∈ s, f i ^ m i = (((∏ i ∈ s, u i ^ m i : (M.O z)ˣ) : M.O z) : Ω) := by
    rw [← hψ, map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, Units.val_zpow_eq_zpow_val, hψ, hu]
  rw [h1, ← GlobalTheory.ZH.RatModel.valHomOf_apply y z hyz]
  have h2 : ∀ v : (M.O z)ˣ, (GlobalTheory.ZH.RatModel.valHomOf y z hyz (v : M.O z) : K) =
      ((Units.map (GlobalTheory.ZH.RatModel.valHomOf y z hyz).toMonoidHom v : Kˣ) : K) := fun v => rfl
  rw [h2, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  show (GlobalTheory.ZH.RatModel.valHomOf y z hyz (u i : M.O z)) ^ m i = M.val y (f i) ^ m i
  rw [GlobalTheory.ZH.RatModel.valHomOf_apply]
