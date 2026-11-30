-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.cuspSub_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:29:09.963705+00:00
-- url     : https://prove2.me/submissions/2b066564-14f4-4109-b57e-267ae1074857

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.UnitaryBC
variable (E : Type) [Field E] [NumberField E] [IsCMField E] {a : ℕ}
variable {E} {n : ℕ}
namespace GlobalTheory.UnitaryBC
theorem _root_.solution (P : CuspSub E a) :
    (IsCsdGL P.V ↔ P.IsCsd) ∧ (∀ w σ, IsLocCompGL P.V w σ ↔ P.IsLocComp w σ) ∧
      ∀ τ m, HasInfCharGL P.V τ m ↔ P.HasInfChar τ m := by
  refine ⟨exists_congr fun T => ⟨fun h o φ => Subtype.ext (h o φ _ rfl), fun h o φ ψ e => ?_⟩,
    fun w σ => ⟨?_, ?_⟩, fun _ _ => Iff.rfl⟩
  · rw [show ψ = P.op (thetaOp o) φ from Subtype.ext e, h]
    rfl
  · rintro ⟨f, h0, h1, h2⟩
    exact ⟨f.codRestrict _ h1, fun e => h0 (LinearMap.ext fun v => congrArg Subtype.val (LinearMap.congr_fun e v)),
      fun g v => Subtype.ext (h2 g v)⟩
  · rintro ⟨f, h0, h1⟩
    exact ⟨P.V.subtype.comp f, fun e => h0 (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun e v)),
      fun v => (f v).2, fun g v => congrArg Subtype.val (h1 g v)⟩
end GlobalTheory.UnitaryBC
