-- Prove2me | solution 1 for GlobalTheory.TypeAsm.StabRat.inN_frF_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:25:46.773481+00:00
-- url     : https://prove2.me/submissions/8df30e92-05ea-472c-802f-e6f4b3eb4abb

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagToFrameOfNonzeroLevelIsotropicEq
import Theorems.hex_5e.hex_01.Thm_GlobalTheory_TypeAsm_StabRat_flagToFrameOfNonzeroLevel_isotropic_eq
import Theorems.hex_0c.hex_1f.Thm_GlobalTheory_TypeAsm_StabRat_frF_xa
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
section A
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end A
end Formalism.MainNotions.LatticeGluingRadicals
end
end
section
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
namespace GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
end Gen
end GlobalTheory.TypeAsm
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
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.StabRat
open Formalism.HermitianLatticeCounting.S6
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T : E}
theorem solution (F : FlagG S r T) (hT : T ≠ 0) (n : S.V ≃ₗ[E] S.V) :
    (frF F hT).InN (n : S.V →ₗ[E] S.V) ↔ n ∈ Formalism.HermitianLatticesTheory.isom S.hT ∧ (∀ j, ∀ x ∈ F.Xa (j + 1), n x - x ∈ F.Xa j) ∧
      (∀ x ∈ orth S F.X, n x - x ∈ F.X) := by
  have he : ∀ a : Fin r, (frF F hT).e a.castSucc = F.e a := fv_cast F
  have hB : ∀ x y, (spH S).B x y = S.hT y x := fun _ _ => rfl
  unfold FlagD.InN
  simp only [LinearEquiv.coe_coe, frF_xa, flagToFrameOfNonzeroLevel_isotropic_eq, he, hB]
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    refine ⟨fun x y => h1 y x, fun j x hx => ?_, fun x hx => h4 x fun a => ?_⟩
    · have : F.Xa (j + 1) ≤ (F.Xa j).comap ((n : S.V →ₗ[E] S.V) - LinearMap.id) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨b, hb, rfl⟩
        have hb' : b.val < j + 1 := hb
        have hle : F.Xa b.val ≤ F.Xa j :=
          Submodule.span_mono (Set.image_mono fun c hc => lt_of_lt_of_le hc (Nat.lt_succ_iff.1 hb'))
        exact hle (h3 b)
      exact this hx
    · have h0 : S.hT (F.e a) x = 0 := by
        simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker] at hx
        exact hx _ (Submodule.subset_span ⟨a, rfl⟩)
      rw [a_herm, h0, star_zero]
  · rintro ⟨h1, h3, h4⟩
    refine ⟨fun x y => h1 y x, n.bijective, fun a => ?_, fun y hy => h4 y ?_⟩
    · exact h3 a.val _ (Submodule.subset_span ⟨a, Nat.lt_succ_self _, rfl⟩)
    · simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker]
      intro x hx
      have : F.X ≤ LinearMap.ker (S.hT y) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨b, rfl⟩
        exact hy b
      rw [a_herm, LinearMap.mem_ker.1 (this hx), star_zero]
