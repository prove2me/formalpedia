-- Prove2me | solution 1 for UpperTheory.TNZ.P_indExt.extFun_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:18:36.509777+00:00
-- url     : https://prove2.me/submissions/af86fb8e-c9ee-4f6c-878c-3ae176cdf62c

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_cb.hex_77.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PIndExt
import Theorems.hex_7e.hex_96.Thm_UpperTheory_TNZ_P_indExt_expr_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f4.hex_90.Thm_GlobalTheory_SmGL_MultiIrr_exists_parab_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open scoped TensorProduct Pointwise
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.P_indExt
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n) {X : Fin G.s → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
  (σ : ∀ a, Representation ℂ (GL (Fin (G.d a)) k) (X a))
variable {G σ}
namespace UpperTheory.TNZ.P_indExt
theorem _root_.solution (hL : LeviSubgroupRestriction) (hP : ParabolicInductionKernel) {φ : ↥(KO k (Fin n)) → ℂ} (hφ : φ ∈ G.V0sp)
    {v : ⨂[ℂ] a, X a}
    (hv : ∀ m : Levi k (fun a => Fin (G.d a)), (∀ a, m a ∈ KO k (Fin (G.d a))) →
      piTensor σ m v = (∏ a, ((G.μ a (GeneralLinearGroup.det (m a)) : ℂˣ) : ℂ)) • v)
    (p : parab k G.e) (w : GL (Fin n) k) (hw : w ∈ KO k (Fin n)) :
    extFun G σ φ v ((p : GL (Fin n) k) * w) =
      (deltaHalf k (fun a => Fin (G.d a)) (leviProj k G.e p) : ℂ) • piTensor σ (leviProj k G.e p) (φ ⟨w, hw⟩ • v) := by
  obtain ⟨hw', he⟩ := (MultiIrr.exists_parab_mul G.e ((p : GL (Fin n) k) * w)).choose_spec.choose_spec
  exact expr_eq hL hP hφ hv p _ w _ hw hw' he
end UpperTheory.TNZ.P_indExt
