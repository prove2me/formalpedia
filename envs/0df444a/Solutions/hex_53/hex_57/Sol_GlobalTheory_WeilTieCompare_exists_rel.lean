-- Prove2me | solution 1 for GlobalTheory.WeilTieCompare.exists_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:09:18.044165+00:00
-- url     : https://prove2.me/submissions/6d8da3e2-104e-4596-8d77-8f59463f9fdd

import Mathlib
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
namespace GlobalTheory.WeilTieCompare
theorem _root_.solution (C : SplittingKernelQuotients.Core T) : ∃ ev om, (∀ V W, Function.Injective (ev V W)) ∧ Rel C ev om := by
  classical
  have h1 : ∀ V W : HSp D, ∃ ev : X.Sch V W →ₗ[ℂ] (WA V W → ℂ), Function.Injective ev ∧
      (∀ hr : V.rank < W.rank, ∀ Φ, ev Φ ∘ kap V W = C.eUp V W hr.le Φ) ∧
      ∀ hr : W.rank < V.rank, ∀ Φ, ev Φ ∘ kapT W V = C.eDn W V hr Φ := by
    intro V W
    rcases le_or_gt V.rank W.rank with h | h
    · refine ⟨LinearMap.funLeft ℂ ℂ (kap V W).symm ∘ₗ (Submodule.subtype _) ∘ₗ (C.eUp V W h).toLinearMap,
        fun Φ Φ' e => (C.eUp V W h).injective (Subtype.ext ((kap V W).symm.surjective.injective_comp_right e)),
        fun _ Φ => funext fun x => congrArg (C.eUp V W h Φ : WA V W → ℂ) ((kap V W).symm_apply_apply x),
        fun hr => absurd h (not_le.2 hr)⟩
    · refine ⟨LinearMap.funLeft ℂ ℂ (kapT W V).symm ∘ₗ (Submodule.subtype _) ∘ₗ (C.eDn W V h).toLinearMap,
        fun Φ Φ' e => (C.eDn W V h).injective (Subtype.ext ((kapT W V).symm.surjective.injective_comp_right e)),
        fun hr => absurd h (not_lt.2 hr.le),
        fun _ Φ => funext fun x => congrArg (C.eDn W V h Φ : WA W V → ℂ) ((kapT W V).symm_apply_apply x)⟩
  have h2 : ∀ (V W : HSp D) (χ χ' : X.Chr), ∃ om : GA D V × GA D W →* Module.End ℂ (X.Sch V W),
      (∀ (hr : V.rank < W.rank) hs g h, om (g, h) = C.omUp V W hr.le χ χ' hs (g, h)) ∧
      ∀ (hr : W.rank < V.rank) hs g h, om (g, h) = C.omDn W V hr χ' χ hs (h, g) := by
    intro V W χ χ'
    by_cases hs : SplittingKernelQuotients.IsSplitting V W (T.eChr χ) (T.eChr χ')
    · rcases le_or_gt V.rank W.rank with h | h
      · exact ⟨(C.eUp V W h).symm.conjRingEquiv.toMonoidHom.comp (C.om V W h χ χ' hs), fun _ _ _ _ => rfl,
          fun hr => absurd h (not_le.2 hr)⟩
      · exact ⟨((C.eDn W V h).symm.conjRingEquiv.toMonoidHom.comp (C.om W V h.le χ' χ hs.symm)).comp
          MulEquiv.prodComm.toMonoidHom, fun hr => absurd h (not_lt.2 hr.le), fun _ _ _ _ => rfl⟩
    · exact ⟨1, fun _ h => absurd h hs, fun _ h => absurd h.symm hs⟩
  choose ev h11 h12 h13 using h1
  choose om h21 h22 using h2
  exact ⟨ev, om, h11, fun A B hr => ⟨h12 A B hr, h13 B A hr, fun χA χB hs g h =>
    ⟨h21 A B χA χB hr hs g h, h22 B A χB χA hr hs h g⟩⟩⟩
end GlobalTheory.WeilTieCompare
