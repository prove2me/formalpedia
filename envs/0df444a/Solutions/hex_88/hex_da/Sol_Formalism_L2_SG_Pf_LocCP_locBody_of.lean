-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocCP.locBody_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:47:29.816557+00:00
-- url     : https://prove2.me/submissions/32b267d3-8c03-4f21-8f2d-64c29250a0c5

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_b3.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreMore
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Theorems.hex_c9.hex_71.Thm_Formalism_L2_SG_Pf_LocCP_agree_mk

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocCP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel MeasureTheory
attribute [local instance] factRes
variable {D : D7}
namespace Formalism.L2.SG.Pf.LocCP
theorem _root_.solution (D : D7) (hT : LocTied D) (h1 : LocDualC) (h2 : LocUnramC) (h3 : LocPsiContC) (h4 : LocHaarC) :
    ∃ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
      (∀ p, Agree δ M p) ∧ ∀ p, PinAt p (δ p) := by
  choose δ hδ hd hpin using h1 D hT
  choose μ hμ hσ hR using h4 D hT
  exact ⟨δ, fun p => mkModel p (δ p) (h3 D hT p) (hd p) (h2 D hT p) (μ p),
    fun p => agree_mk δ (h3 D hT) hd (h2 D hT) μ p (hμ p) (hσ p) (hR p) (hδ p), hpin⟩
end Formalism.L2.SG.Pf.LocCP
