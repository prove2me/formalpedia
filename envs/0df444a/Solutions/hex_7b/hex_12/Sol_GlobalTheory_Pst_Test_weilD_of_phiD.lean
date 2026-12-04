-- Prove2me | solution 1 for GlobalTheory.Pst.Test.weilD_of_phiD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:48:47.132932+00:00
-- url     : https://prove2.me/submissions/1c3fe33c-10e0-430a-88a9-462d063ede77

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKurOfActStFixed
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdPstCycRepNeTrivWD
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a0.hex_87.Thm_GlobalTheory_Pst_Induces_mem_placesOver
import Theorems.hex_58.hex_d9.Thm_GlobalTheory_Pst_normV_eq_pow
import Theorems.hex_fb.hex_fb.Thm_GlobalTheory_Pst_weilD_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.Test
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [IsAlgClosure E Ω] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) (LL : FinExt l)
variable {LL} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK Bw.Kw) V) (x : ↥(Dpst P ρ))
namespace GlobalTheory.Pst.Test
theorem _root_.solution [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ)] (hj : Induces Bw)
    (hx : ∀ g, actD P ρ g x = x) (hφ : ∀ n : ℕ, (phiD P ρ ^ n) x = ((l : ↥LL.1)⁻¹ ^ n) • x)
    (σ : ↥(Weil h)) (hσ : deg σ = 1) :
    weilD Bw h P ρ σ x = ((normV w : ℕ) : ↥LL.1) • x := by
  have : CharZero ↥LL.1 := charZero_of_injective_algebraMap (algebraMap ℚ_[l] ↥LL.1).injective
  have hl : (l : ↥LL.1) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  have h3 : x = ((phiU P ρ ^ resDeg l w : (End ↥LL.1 ↥(Dpst P ρ))ˣ) : End ↥LL.1 ↥(Dpst P ρ))
      (((normV w : ℕ) : ↥LL.1) • x) := by
    rw [Units.val_pow_eq_pow_val, coe_phiU, map_smul, hφ, smul_smul, normV_eq_pow (hj.mem_placesOver h),
      Nat.cast_pow, ← mul_pow, mul_inv_cancel₀ hl, one_pow, one_smul]
  have h4 := congrArg (((phiU P ρ ^ resDeg l w)⁻¹ : (End ↥LL.1 ↥(Dpst P ρ))ˣ) : End ↥LL.1 ↥(Dpst P ρ)) h3
  rw [← End.mul_apply, Units.inv_mul, End.one_apply] at h4
  rw [weilD_apply, alpha, hσ, mul_one, zpow_neg, zpow_natCast, End.mul_apply, h4, map_smul, hx]
end GlobalTheory.Pst.Test
