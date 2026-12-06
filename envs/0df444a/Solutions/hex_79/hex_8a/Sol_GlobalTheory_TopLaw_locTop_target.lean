-- Prove2me | solution 1 for GlobalTheory.TopLaw.locTop_target
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:51:59.815681+00:00
-- url     : https://prove2.me/submissions/730fa124-68b3-4473-bcb5-00dc8088a5e5

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistedStartColumnReading
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_6e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomConjEquivMemHomAt
import Definitions.hex_b3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopInvariant
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtFormOfMemStdAt
import Definitions.hex_ab.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopSource
import Definitions.hex_62.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetGen
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetSym
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Theorems.hex_97.hex_b1.Thm_Formalism_L2_Col_diagEmb_injective
import Theorems.hex_6d.hex_b5.Thm_GlobalTheory_Mem_Col2_redGL_surjective
import Theorems.hex_e1.hex_4d.Thm_GlobalTheory_TopLaw_locTop_extI
import Theorems.hex_2f.hex_31.Thm_GlobalTheory_TopLaw_phiTop_target_twist
import Theorems.hex_9d.hex_ce.Thm_GlobalTheory_TopLaw_unitV_det_ext
import Theorems.hex_aa.hex_c2.Thm_GlobalTheory_TopLawSym_phiTop_target_sym
import Theorems.hex_2d.hex_82.Thm_GlobalTheory_TopStep_Model_locTop_invQ
import Theorems.hex_50.hex_96.Thm_GlobalTheory_TopStep_locTop_inv
import Theorems.hex_6d.hex_6b.Thm_GlobalTheory_TopStep_mem_levExt
import Theorems.hex_95.hex_98.Thm_GlobalTheory_TopStep_redGL_extI
import Theorems.hex_57.hex_16.Thm_GlobalTheory_TopStep_redGL_of_prinCong
import Theorems.hex_1d.hex_cb.Thm_GlobalTheory_TopTargetGen_phiTop_target_gen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.BasicNotions
open NumberField
end Formalism.BasicNotions
end
end
section
open NumberField IsDedekindDomain Module MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
end Formalism.L2.Col
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep
section Lev
variable {κ K : Type} [CommRing κ] [Field K] {n N : ℕ} (h : n ≤ N) (l : Lev κ K n)
end Lev
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep
section K1
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n) (c : ℕ)
end K1
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep
section Lev
variable {κ K : Type} [CommRing κ] [Field K] {n N : ℕ} (h : n ≤ N) (l : Lev κ K n)
end Lev
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep
section K1
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n) (c : ℕ)
variable {c} (hc : 0 < c)
include hc
end K1
end GlobalTheory.TopStep
end
end
section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep
section K1
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n) (c : ℕ)
variable {c} (hc : 0 < c)
include hc
end K1
end GlobalTheory.TopStep
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep
noncomputable section
open GlobalTheory GlobalTheory.TopLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
theorem solution (hm : R.m = m2 + 2) (hc : cst.Ok) {P : rowSG Pr sel mu} (hq : ((qOf P.1 : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal ^ 2)
    (hD : P.1 ∉ Pr.vGs → 2 * cst.M ≤ cst.D P) {Pl : LevFam X.E X.K R.r Pr.vGs}
    (hlev : (cst.sharp = false ∧ Pl = rP0 Ch) ∨ (cst.sharp = true ∧ Pl = rPsymF Ch)) (c : TopDepth R cst.M)
    {k : GLint X.E (R.N R.m) P.1} {a : X.Kˣ} (hk : LevAt (topLevG Ch Pl) (topLevQ R sel mu c.pos) P k a)
    (y : HomE X.E (R.N (m2 + 1)) (R.N R.m)) {y' : Sp X.E (R.N (m2 + 1))}
    (hG : P.1 ∈ Pr.vGs → ∀ i, IntAt P.1 ((qOf P.1 : X.E) * y' i))
    (hQ : P.1 ∉ Pr.vGs → ∀ i, IntAt P.1 ((qOf P.1 : X.E) ^ cst.M * y' i)) :
    locTop Ch sel mu cst m2 P (k.1.toLinearMap ∘ₗ y) y' * rhoS Ch sel mu (m2 + 1) P ((LinearEquiv.det k.1 : X.Eˣ) : X.E) =
      (a : X.K) * locTop Ch sel mu cst m2 P y y' := by
  classical
  unfold rhoS
  by_cases hP : P.1 ∈ Pr.vGs
  · obtain ⟨h1, e⟩ := hk.1 hP
    obtain ⟨jb, hjb, e1⟩ := (mem_levExt _ _).1 h1
    obtain ⟨j, rfl⟩ := Mem.Col2.redGL_surjective P.1 jb
    have e2 : redGL _ P.1 k = redGL _ P.1 (extI (N_m_succ R) P.1 j) := by rw [redGL_extI]; exact e1.symm
    have e3 : k.1.toLinearMap ∘ₗ y = (k * (extI (N_m_succ R) P.1 j)⁻¹).1.toLinearMap ∘ₗ
        ((extI (N_m_succ R) P.1 j).1.toLinearMap ∘ₗ y) :=
      LinearMap.ext fun v => congrArg k.1 (LinearEquiv.symm_apply_apply (extI (N_m_succ R) P.1 j).1 (y v)).symm
    rw [e3, locTop_inv hm hc hP hq _ (by rw [map_mul, map_inv, e2, mul_inv_cancel]) _ (hG hP), if_pos hP,
      unitV_det_ext _ (N_m_succ R) j k e2, locTop_extI, mul_right_comm, e.trans (levExt_lam _ _ h1 hjb e1.symm)]
    unfold locTop
    rw [← mul_assoc]
    congr 1
    rcases hlev with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
    · rw [hs]
      exact GlobalTheory.TopTargetGen.phiTop_target_gen Ch mu m2 P.1 hm hq hP j hjb _
    · rw [hs]
      exact GlobalTheory.TopLawSym.phiTop_target_sym Ch mu m2 P.1 hm hq hP j hjb _
  · have hPQ := (Finset.mem_union.mp P.2).resolve_left hP
    obtain ⟨h1, e⟩ := hk.2 hPQ hP
    obtain ⟨j, hj, κ, hκ, e1⟩ := (mem_parahoricTimesPrincipalCongruence_iff (N_m_succ R) _ _).1 h1
    have e2 : redGL _ P.1 k = redGL _ P.1 (extI (N_m_succ R) P.1 j) := by
      rw [e1, map_mul, redGL_of_prinCong c.pos hκ, mul_one]
    have e3 : k.1.toLinearMap ∘ₗ y = (extI (N_m_succ R) P.1 j).1.toLinearMap ∘ₗ (κ.1.toLinearMap ∘ₗ y) := by
      rw [e1]
      rfl
    rw [← Model.locTop_invQ hm hc hP (hD hP) c hκ y (hQ hP), e3, if_neg hP, unitV_det_ext _ (N_m_succ R) j k e2, locTop_extI,
      mul_right_comm, e.trans (parahoricTimesPrincipalCongruence_character_eq _ _ c.pos hj hκ h1 e1)]
    unfold locTop
    rw [← mul_assoc]
    congr 1
    exact GlobalTheory.TopLaw.phiTop_target_twist Ch mu m2 P.1 hm hq hP _ _ hPQ j hj _
