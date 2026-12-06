-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocHecke.locAlg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:22:20.689398+00:00
-- url     : https://prove2.me/submissions/93dbb483-5aba-4ac1-b93e-56b79f3e7180

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_d5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTraceIndicatorLevelLocalUnitary
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Theorems.hex_f4.hex_98.Thm_GlobalTheory_CompanionTheory_LocHecke_isHecke_add
import Theorems.hex_72.hex_7e.Thm_GlobalTheory_CompanionTheory_LocHecke_isHecke_conv
import Theorems.hex_fa.hex_cc.Thm_GlobalTheory_CompanionTheory_LocHecke_isHecke_smul
import Theorems.hex_ae.hex_97.Thm_GlobalTheory_CompanionTheory_LocHecke_isHecke_star
import Theorems.hex_6b.hex_f1.Thm_GlobalTheory_CompanionTheory_LocHecke_levOp_conv
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_CompanionTheory_LocHecke_locOp_val
import Theorems.hex_63.hex_4b.Thm_GlobalTheory_TwTrLin_finite_out_support
import Theorems.hex_85.hex_f0.Thm_GlobalTheory_TwTrLin_levOp_add
import Theorems.hex_04.hex_d6.Thm_GlobalTheory_TwTrLin_levOp_smul_fun
import Theorems.hex_6e.hex_8b.Thm_GlobalTheory_TwTrLin_levOp_unit
import Theorems.hex_a0.hex_f2.Thm_GlobalTheory_TwTrLin_mem_fixed_iff
import Theorems.hex_c0.hex_4c.Thm_GlobalTheory_TwTrUnit_twTr_unit
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.TwTrLin PositivityTheory.Rg.BcB.F.Eig
open scoped Classical Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHecke
theorem solution : LocAlg := by
  intro E iF iN iC n w σ K' hlev f₁ f₂ h₁ h₂
  have hunit := GlobalTheory.TwTrUnit.twTr_unit E n w K' hlev σ
  obtain ⟨ho, hle, -⟩ := hlev
  have hidx : K'.relIndex (KL n w) ≠ 0 := hunit.2.1
  have hc : IsHecke K' (lconv f₁ f₂) := GlobalTheory.CompanionTheory.LocHecke.isHecke_conv ho hle hidx h₁ h₂
  have hsum : ∀ z : ℂ, IsHecke K' (f₁ + z • f₂) := fun z =>
    GlobalTheory.CompanionTheory.LocHecke.isHecke_add h₁ (GlobalTheory.CompanionTheory.LocHecke.isHecke_smul z h₂)
  have hind : ((K' : Set (UL n w)).indicator fun _ => ((K'.relIndex (KL n w) : ℕ) : ℂ)) =
      ((K'.relIndex (KL n w) : ℕ) : ℂ) • (K' : Set (UL n w)).indicator 1 := by
    funext x
    by_cases hx : x ∈ (K' : Set (UL n w))
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hI : IsHecke K' ((K' : Set (UL n w)).indicator fun _ => ((K'.relIndex (KL n w) : ℕ) : ℂ)) := by
    rw [hind]
    exact GlobalTheory.CompanionTheory.LocHecke.isHecke_smul _ hunit.1
  refine ⟨?_, fun v => GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho h₁ v, hc,
    GlobalTheory.CompanionTheory.LocHecke.isHecke_star h₁, ?_, ?_, hI, ?_⟩
  · unfold GlobalTheory.BCT.twTr PositivityTheory.Rg.BcB.F.Eig.locOp
    split_ifs with h
    · rfl
    · simp
  · refine LinearMap.ext fun v => Subtype.ext ?_
    show (locOp σ K' (lconv f₁ f₂) v).1 = (locOp σ K' f₁ (locOp σ K' f₂ v)).1
    rw [GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho hc, GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho h₁,
      GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho h₂]
    exact GlobalTheory.CompanionTheory.LocHecke.levOp_conv σ.ρ ho hle hidx h₁ h₂ v.2
  · intro z
    refine LinearMap.ext fun v => Subtype.ext ?_
    show (locOp σ K' (f₁ + z • f₂) v).1 = (locOp σ K' f₁ v).1 + z • (locOp σ K' f₂ v).1
    rw [GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho (hsum z), GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho h₁,
      GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho h₂,
      GlobalTheory.TwTrLin.levOp_add σ.ρ (KL n w) K' f₁ (z • f₂) LinearMap.id
        (GlobalTheory.TwTrLin.finite_out_support ho h₁.1)
        (GlobalTheory.TwTrLin.finite_out_support ho (GlobalTheory.CompanionTheory.LocHecke.isHecke_smul z h₂).1),
      GlobalTheory.TwTrLin.levOp_smul_fun]
    rfl
  · refine LinearMap.ext fun v => Subtype.ext ?_
    rw [GlobalTheory.CompanionTheory.LocHecke.locOp_val σ ho hI, hind, GlobalTheory.TwTrLin.levOp_smul_fun]
    obtain ⟨x₀, hx₀, hx⟩ := GlobalTheory.TwTrLin.levOp_unit σ.ρ (KL n w) K'
    rw [hx]
    have hv : σ.ρ x₀ v.1 = v.1 := (GlobalTheory.TwTrLin.mem_fixed_iff σ.ρ K' v.1).mp v.2 x₀ hx₀
    have hne : ((K'.relIndex (KL n w) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hidx
    simp only [LinearMap.smul_apply, hv, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rfl
