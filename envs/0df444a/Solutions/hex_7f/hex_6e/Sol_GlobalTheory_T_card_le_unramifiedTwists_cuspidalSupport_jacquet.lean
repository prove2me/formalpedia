-- Prove2me | solution 1 for GlobalTheory.T.card_le_unramifiedTwists_cuspidalSupport_jacquet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:28:03.103242+00:00
-- url     : https://prove2.me/submissions/334063a8-5e53-4eee-afcb-1fcc8717f57c

import Mathlib
import Definitions.hex_45.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardLeUnramifiedTwistsCuspidalSupportJacquet
import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_a7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardLeUnramifiedTwistsCuspidalSupportJacquetStatement
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_1b.hex_68.Thm_GlobalTheory_JacSuppCount_card_le_ncard_unrTwist
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.GeometricLemma → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n s s' : ℕ) (χ : kˣ →* ℂˣ) (π : Irr k n) (d : Fin s → ℕ) (σ : ∀ a, Irr k (d a)) (d' : Fin s' → ℕ) (e : (Σ j, Fin (d' j)) ≃ Fin n) (A : Finset (Fin s')) (x : GlobalTheory.PRep.Jacquet π.π (GlobalTheory.SmGL.unipRad k e)), GlobalTheory.SmGL.IsSmoothChar χ → GlobalTheory.SmGL.IsCuspSupport π.π d (fun a => (σ a).π) → (∀ j ∈ A, d' j = 1) → x ≠ 0 → (∀ j ∈ A, ∀ g ∈ GlobalTheory.SplitWeil.KO k (Fin (d' j)), GlobalTheory.SmGL.jac e π.π (Pi.mulSingle j g) x = (χ (Matrix.GeneralLinearGroup.det g) : ℂ) • x) → A.card ≤ Set.ncard {a | d a = 1 ∧ ∃ α : ℂˣ, Nonempty ((σ a).π.Equiv (GlobalTheory.SmGL.detRep (Fin (d a)) (χ * GlobalTheory.SmGL.unrChar k α)))} := by
  first | exact @GlobalTheory.JacSuppCount.card_le_ncard_unrTwist | exact GlobalTheory.JacSuppCount.card_le_ncard_unrTwist | (intros; apply GlobalTheory.JacSuppCount.card_le_ncard_unrTwist <;> assumption)
end _root_.GlobalTheory.T
