-- Prove2me | solution 1 for GlobalTheory.PolFan.OffDom.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:30:21.395698+00:00
-- url     : https://prove2.me/submissions/030e71a2-0f31-423f-ae95-29edbd512860

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_27.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExtensionConeTransfer
import Theorems.hex_25.hex_35.Thm_GlobalTheory_PolFan_OffDom_isTwInv_extFun
import Theorems.hex_24.hex_b0.Thm_GlobalTheory_PolFan_OffDom_extFun_homog
import Theorems.hex_8d.hex_8e.Thm_GlobalTheory_PolFan_OffDom_isCone_extFun_iff
import Theorems.hex_b4.hex_d3.Thm_GlobalTheory_PolFan_OffDom_isPolFanOn_extFun
import Theorems.hex_79.hex_9f.Thm_GlobalTheory_PolFan_OffDom_isPosFn_extFun
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.OffDom
namespace GlobalTheory.PolFan.OffDom
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ)
    (φ' : InvFun (𝓞 E)), IsPolFan H.bar q φ' → NoSelfInt H.bar q φ' → IsTwInv H φ' →
    ∃ φ'' : InvFun (𝓞 E), IsPolFan H.bar q φ'' ∧ NoSelfInt H.bar q φ'' ∧ IsTwInv H φ'' ∧ IsPosFn H φ'' ∧
      (∀ (n k : ℕ) (B : (Fin n → 𝓞 E) → (Fin n → 𝓞 E) → ℝ), φ''.toFun n (fun a b => k * B a b) = k * φ''.toFun n B) ∧
      ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X],
        Module.finrank (𝓞 E) X ≤ q → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X),
          IsCone H.bar φ'' γ → IsCone H.bar φ' γ := by
  intro E _ _ _ H q φ hpol hns htw
  refine ⟨extFun H q φ, fun X _ _ _ _ hX => isPolFanOn_extFun hX (hpol X hX), fun X _ _ _ _ hX m γ hγ => ?_,
    isTwInv_extFun htw, isPosFn_extFun hpol, extFun_homog hpol htw, fun X _ _ _ _ hX m γ hγ => ?_⟩
  · exact hns X hX m γ ((isCone_extFun_iff hX γ).1 hγ)
  · exact (isCone_extFun_iff hX γ).1 hγ
end GlobalTheory.PolFan.OffDom
