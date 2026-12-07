-- Prove2me | solution 1 for GlobalTheory.Eis.SimplePoleModel.eisRegularAt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:22:06.100246+00:00
-- url     : https://prove2.me/submissions/b5442421-3a38-4fbd-aab3-3c3e500810dd

import Mathlib
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_17.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisPoleLEZeroOfLt_84748e682f59ac30
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_b2.hex_8d.Thm_GlobalTheory_Core_Rk_IP_hasIwasawa_Khat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_cb.hex_1e.Thm_GlobalTheory_Eis_EisRegularAt_of_poleLE
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.SimplePoleModel
open GlobalTheory.Eis
namespace GlobalTheory.Eis.SimplePoleModel
theorem _root_.solution (hc : Published.SiegelEisensteinContinuation) (hp : Published.SiegelEisensteinSimplePole)
    {D : D7} {V : HSp D} (h0 : 0 < V.rank) {a : GL (Fin V.rank) (AE D)} (ha : IsMaj V a)
    {μ : (AE D)ˣ →* Circle} {b : ℕ} (hμ : IsHeckeChar D μ) (hb : ResEta D μ b)
    {s₁ : ℂ} {φ : GA D (dblSp V) → ℂ} (hφ : φ ∈ degPS V a μ s₁) (hab : V.rank < b) :
    EisRegularAt V (flat V a φ s₁) (((b : ℂ) - V.rank) / 2) 1 :=
  have hI := GlobalTheory.Core.Rk.IP.hasIwasawa_Khat D V a ha
  let ⟨_, h⟩ := (hc D V h0 a ha hI μ b hμ hb s₁ φ hφ).2 (((b : ℂ) - V.rank) / 2)
  h.of_poleLE (hp D V h0 a ha hI μ b hμ hb s₁ φ hφ hab)
end GlobalTheory.Eis.SimplePoleModel
