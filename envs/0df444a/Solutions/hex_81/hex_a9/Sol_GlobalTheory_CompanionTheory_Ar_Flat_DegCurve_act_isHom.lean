-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.act_isHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:43.161145+00:00
-- url     : https://prove2.me/submissions/1d5e0848-a8f4-47fa-aab5-170aa40a26ea

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_30.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FilteredExactSequenceProjectorBundlesStatement
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleBasisLatticeBundleFreeStatement
import Definitions.hex_40.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStepStatement
import Definitions.hex_34.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealDescendingOneDimQuotientStatement
import Definitions.hex_53.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExist
import Theorems.hex_5c.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SplitProj_smul_mem_of_isBun
import Theorems.hex_b7.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_act_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
theorem _root_.solution {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V] [Module K V]
    {L : C.I → AddSubgroup V} (hL : IsBun C L) {O k : Type} [CommRing O] [Field k] [Algebra k K]
    (hk : ∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) (ρ : O →+* Module.End K V)
    (hρ : ∀ a, IsHom C L L (ρ a)) (x : TensorProduct ℤ k O) : IsHom C L L (act k ρ x) := by
  induction x using TensorProduct.induction_on with
  | zero => intro i y _; simpa using zero_mem _
  | tmul c a =>
    intro i y hy
    rw [act_tmul]
    exact smul_mem_of_isBun C hL i (hk i c) (hρ a i y hy)
  | add u w hu hw =>
    intro i y hy
    rw [map_add]
    exact add_mem (hu i y hy) (hw i y hy)
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
