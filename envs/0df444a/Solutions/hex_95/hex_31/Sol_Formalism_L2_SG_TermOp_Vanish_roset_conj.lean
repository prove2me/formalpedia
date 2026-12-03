-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.roset_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:17:01.386812+00:00
-- url     : https://prove2.me/submissions/14571008-8403-4c2f-b8d8-3cabd977d8a9

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Theorems.hex_1a.hex_82.Thm_Formalism_L2_SG_Pf_nlamPf_inv
import Theorems.hex_b2.hex_49.Thm_Formalism_L2_SG_Pf_nlamPf_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full Formalism.L2.SG.HidaSetting
variable {D : D7} (X : HidaSetting D)
variable {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} {γ n n' : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hn : n ∈ NLam Λ (lf D F0)) (hn' : n' ∈ NLam Λ' (lf D F0')) {xn : X.B.I.GA} (hxn : RatLink X xn n)
    (s : X.B.I.Ginf) :
    s ∈ ROset X F0 F0' Λ Λ' γ ↔ xn.1 * s * xn.1⁻¹ ∈ ROset X F0 F0' Λ Λ' (n * γ * n') := by
  constructor
  · rintro ⟨x, m, hx, rfl, hm, hm'⟩
    refine ⟨xn * x * xn⁻¹, n * m * n⁻¹, ratLink_mul X (ratLink_mul X hxn hx) (ratLink_inv X hxn), ?_,
      Formalism.L2.SG.Pf.nlamPf_mul (Formalism.L2.SG.Pf.nlamPf_mul hn hm) (Formalism.L2.SG.Pf.nlamPf_inv hn), ?_⟩
    · rw [Prod.fst_mul, Prod.fst_mul, Prod.fst_inv]
    · have e : (n * γ * n')⁻¹ * (n * m * n⁻¹) * (n * γ * n') = n'⁻¹ * (γ⁻¹ * m * γ) * n' := by group
      rw [e]
      exact Formalism.L2.SG.Pf.nlamPf_mul (Formalism.L2.SG.Pf.nlamPf_mul (Formalism.L2.SG.Pf.nlamPf_inv hn') hm') hn'
  · rintro ⟨x, m, hx, hxe, hm, hm'⟩
    refine ⟨xn⁻¹ * x * xn, n⁻¹ * m * n, ratLink_mul X (ratLink_mul X (ratLink_inv X hxn) hx) hxn, ?_,
      Formalism.L2.SG.Pf.nlamPf_mul (Formalism.L2.SG.Pf.nlamPf_mul (Formalism.L2.SG.Pf.nlamPf_inv hn) hm) hn, ?_⟩
    · rw [Prod.fst_mul, Prod.fst_mul, Prod.fst_inv, ← hxe]
      group
    · have e : γ⁻¹ * (n⁻¹ * m * n) * γ = n' * ((n * γ * n')⁻¹ * m * (n * γ * n')) * n'⁻¹ := by group
      rw [e]
      exact Formalism.L2.SG.Pf.nlamPf_mul (Formalism.L2.SG.Pf.nlamPf_mul hn' hm') (Formalism.L2.SG.Pf.nlamPf_inv hn')
end Formalism.L2.SG.TermOp.Vanish
