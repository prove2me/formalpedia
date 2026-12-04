-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.integrand_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:29:25.930016+00:00
-- url     : https://prove2.me/submissions/7515c855-3fc5-4e74-88f6-71d5ff67903a

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Theorems.hex_1a.hex_3b.Thm_Formalism_L2_SG_TermOp_Vanish_psiInfU_norm
import Theorems.hex_b8.hex_f8.Thm_Formalism_L2_SG_TermOp_Vanish_rankOneInnerOperator_smul_smul_eq_mul_conj_smul
import Theorems.hex_08.hex_1a.Thm_Formalism_L2_SG_TermOp_Vanish_wu_N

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
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution (hN : NLamNinf) (hC : ChiTrivialC) {D : D7} {X : HidaSetting D} (Y : Full X)
    {u u' : D.what₂.Word} {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} (hΛ : Λ ∈ Y.what₂ u) (hΛ' : Λ' ∈ Y.what₂ u')
    (p : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ') :
    ∀ s ∈ ROset X (X.Fu u) (X.Fu u') Λ Λ' p.1.2, ∀ x,
      rk1 (X.Wu u (s * x)) (X.Wu u' (p.1.1.1⁻¹ * (s * x))) = rk1 (X.Wu u x) (X.Wu u' (p.1.1.1⁻¹ * x)) := by
  intro s hs x
  have hψ := hC D X Y u u' Λ Λ' hΛ hΛ' p s hs
  obtain ⟨x0, n, hx0, rfl, hn, hn'⟩ := hs
  have hs1 : x0.1 ∈ X.NinfU u := hN D X u Λ x0 n hx0 hn
  have hlink : RatLink X (p.1.1⁻¹ * x0 * p.1.1) (p.1.2⁻¹ * n * p.1.2) :=
    ratLink_mul X (ratLink_mul X (ratLink_inv X p.2.1) hx0) p.2.1
  have hs2 : (p.1.1⁻¹ * x0 * p.1.1).1 ∈ X.NinfU u' := hN D X u' Λ' _ _ hlink hn'
  have e : (p.1.1⁻¹ * x0 * p.1.1).1 = p.1.1.1⁻¹ * x0.1 * p.1.1.1 := rfl
  rw [e] at hs2
  have h1 := wu_N X u hs1 x
  have h2 := wu_N X u' hs2 (p.1.1.1⁻¹ * x)
  rw [show p.1.1.1⁻¹ * (x0.1 * x) = (p.1.1.1⁻¹ * x0.1 * p.1.1.1) * (p.1.1.1⁻¹ * x) by group, h1, h2, ← hψ]
  exact rankOneInnerOperator_smul_smul_eq_mul_conj_smul _ (psiInfU_norm X u x0.1) _ _
end Formalism.L2.SG.TermOp.Vanish
