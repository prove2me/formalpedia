-- Prove2me | solution 1 for GlobalTheory.SW.DblVac.ip_dbl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:39:51.87206+00:00
-- url     : https://prove2.me/submissions/4369d575-0f92-401d-936b-86bf3ceba7e7

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_e0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RelIndexDualSubmoduleInfOfSelfDual
import Definitions.hex_9e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBounds
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNormStatement
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Theorems.hex_8a.hex_f2.Thm_GlobalTheory_SW_DblVac_eq_zero_of_diag
import Theorems.hex_74.hex_d1.Thm_GlobalTheory_SW_DblVac_sb_add
import Theorems.hex_b0.hex_a2.Thm_GlobalTheory_SW_DblVac_sb_smul
import Theorems.hex_49.hex_70.Thm_GlobalTheory_SW_DblVac_ip_add_left
import Theorems.hex_c6.hex_a8.Thm_GlobalTheory_SW_DblVac_ip_add_right
import Theorems.hex_7b.hex_b4.Thm_GlobalTheory_SW_DblVac_ip_smul
import Theorems.hex_55.hex_31.Thm_GlobalTheory_SW_DblZero_ip_add_left
import Theorems.hex_a9.hex_70.Thm_GlobalTheory_SW_DblZero_ip_add_right
import Theorems.hex_31.hex_2e.Thm_GlobalTheory_SW_DblZero_ip_smul
import Theorems.hex_04.hex_08.Thm_GlobalTheory_SW_TensVac_ip_add_left
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_7c.hex_e1.Thm_GlobalTheory_SW_WeilAct_ip_smul
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_T_doubledHermitianTestFunction_spec
import Theorems.hex_3a.hex_0f.Thm_GlobalTheory_T_doubledThetaTestFunction_sesquilinear_heisenberg
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.SW.DblVac
theorem _root_.solution (hs : IsSympl X bas) (hn : Even n) {b : ℂ}
    (hb : ∀ φ₁ φ₂ : TF n g, IsSB φ₁ → IsSB φ₂ →
      ip (dbl X bas idx φ₁ φ₂) (dbl X bas idx φ₁ φ₂) = b * (ip φ₁ φ₁ * ip φ₂ φ₂))
    {φ₁ φ₂ ψ₁ ψ₂ : TF n g} (h₁ : IsSB φ₁) (h₂ : IsSB φ₂) (k₁ : IsSB ψ₁) (k₂ : IsSB ψ₂) :
    ip (dbl X bas idx φ₁ φ₂) (dbl X bas idx ψ₁ ψ₂) = b * (ip φ₁ ψ₁ * ip ψ₂ φ₂) := by
  have sbD : ∀ x y : TF n g, IsSB x → IsSB y → IsSB (dbl X bas idx x y) :=
    fun x y hx hy => (GlobalTheory.T.doubledHermitianTestFunction_spec E r X g bas idx n hs hn x y hx hy).1
  have addL : ∀ x x' y : TF n g, IsSB x → IsSB x' → IsSB y →
      dbl X bas idx (x + x') y = dbl X bas idx x y + dbl X bas idx x' y :=
    fun x x' y hx hx' hy => ((GlobalTheory.T.doubledThetaTestFunction_sesquilinear_heisenberg E r X g bas idx n hs hn x y hx hy).1 x' hx').1
  have addR : ∀ x y y' : TF n g, IsSB x → IsSB y → IsSB y' →
      dbl X bas idx x (y + y') = dbl X bas idx x y + dbl X bas idx x y' :=
    fun x y y' hx hy hy' => ((GlobalTheory.T.doubledThetaTestFunction_sesquilinear_heisenberg E r X g bas idx n hs hn x y hx hy).1 y' hy').2
  have smulD : ∀ (x y : TF n g) (a c : ℂ), IsSB x → IsSB y →
      dbl X bas idx (a • x) (c • y) = (a * conj c) • dbl X bas idx x y :=
    fun x y a c hx hy => (GlobalTheory.T.doubledThetaTestFunction_sesquilinear_heisenberg E r X g bas idx n hs hn x y hx hy).2.1 a c
  have smulL : ∀ (x y : TF n g) (a : ℂ), IsSB x → IsSB y →
      dbl X bas idx (a • x) y = a • dbl X bas idx x y := by
    intro x y a hx hy
    have h' := smulD x y a 1 hx hy
    rwa [one_smul, map_one, mul_one] at h'
  have smulR : ∀ (x y : TF n g) (c : ℂ), IsSB x → IsSB y →
      dbl X bas idx x (c • y) = conj c • dbl X bas idx x y := by
    intro x y c hx hy
    have h' := smulD x y 1 c hx hy
    rwa [one_smul, one_mul] at h'

  have step1 : ∀ χ x y : TF n g, IsSB χ → IsSB x → IsSB y →
      ip (dbl X bas idx x χ) (dbl X bas idx y χ) - b * (ip x y * ip χ χ) = 0 := by
    intro χ x y hχ hx hy
    refine GlobalTheory.SW.DblVac.eq_zero_of_diag IsSB (fun u v hu hv => GlobalTheory.SW.DblVac.sb_add hu hv)
      (fun c u hu => GlobalTheory.SW.DblVac.sb_smul c hu)
      (fun u v => ip (dbl X bas idx u χ) (dbl X bas idx v χ) - b * (ip u v * ip χ χ))
      ?_ ?_ ?_ ?_ hx hy
    · intro u u' v hu hu' hv
      rw [addL u u' χ hu hu' hχ,
        GlobalTheory.SW.DblVac.ip_add_left (sbD u χ hu hχ) (sbD u' χ hu' hχ) (sbD v χ hv hχ),
        GlobalTheory.SW.DblVac.ip_add_left hu hu' hv]
      ring
    · intro u v v' hu hv hv'
      rw [addL v v' χ hv hv' hχ,
        GlobalTheory.SW.DblVac.ip_add_right (sbD u χ hu hχ) (sbD v χ hv hχ) (sbD v' χ hv' hχ),
        GlobalTheory.SW.DblVac.ip_add_right hu hv hv']
      ring
    · intro a c u v hu hv
      rw [smulL u χ a hu hχ, smulL v χ c hv hχ,
        GlobalTheory.SW.DblVac.ip_smul (sbD u χ hu hχ) (sbD v χ hv hχ), GlobalTheory.SW.DblVac.ip_smul hu hv]
      ring
    · intro u hu
      rw [hb u χ hu hχ]
      ring

  have key : ip (dbl X bas idx φ₁ φ₂) (dbl X bas idx ψ₁ ψ₂) - b * (ip φ₁ ψ₁ * ip ψ₂ φ₂) = 0 := by
    refine GlobalTheory.SW.DblVac.eq_zero_of_diag IsSB (fun u v hu hv => GlobalTheory.SW.DblVac.sb_add hu hv)
      (fun c u hu => GlobalTheory.SW.DblVac.sb_smul c hu)
      (fun u v => ip (dbl X bas idx φ₁ v) (dbl X bas idx ψ₁ u) - b * (ip φ₁ ψ₁ * ip u v))
      ?_ ?_ ?_ ?_ k₂ h₂
    · intro u u' v hu hu' hv
      rw [addR ψ₁ u u' k₁ hu hu',
        GlobalTheory.SW.DblVac.ip_add_right (sbD φ₁ v h₁ hv) (sbD ψ₁ u k₁ hu) (sbD ψ₁ u' k₁ hu'),
        GlobalTheory.SW.DblVac.ip_add_left hu hu' hv]
      ring
    · intro u v v' hu hv hv'
      rw [addR φ₁ v v' h₁ hv hv',
        GlobalTheory.SW.DblVac.ip_add_left (sbD φ₁ v h₁ hv) (sbD φ₁ v' h₁ hv') (sbD ψ₁ u k₁ hu),
        GlobalTheory.SW.DblVac.ip_add_right hu hv hv']
      ring
    · intro a c u v hu hv
      rw [smulR φ₁ v c h₁ hv, smulR ψ₁ u a k₁ hu,
        GlobalTheory.SW.DblVac.ip_smul (sbD φ₁ v h₁ hv) (sbD ψ₁ u k₁ hu), GlobalTheory.SW.DblVac.ip_smul hu hv,
        Complex.conj_conj]
      ring
    · intro u hu
      exact step1 u φ₁ ψ₁ hu h₁ k₁
  exact sub_eq_zero.mp key
end GlobalTheory.SW.DblVac
