-- Prove2me | solution 1 for Formalism.MainNotions.J.linkMu_of_linkDIV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:12:02.363827+00:00
-- url     : https://prove2.me/submissions/d45de701-5ac8-40d7-a939-4a9c7899deb5

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_b4.hex_e8.Thm_Formalism_MainNotions_J_linkMu
import Theorems.hex_d7.hex_74.Thm_Formalism_MainNotions_J_muZero_of_linkDIV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) {Cabs CH : ℝ} (h : LinkDIV Fm Cabs CH) (hN : NuFullF Fm)
    (hR : MuRank Fm) (hT : MuTu Fm) (hG : MuDGam Fm) : LinkMu Fm := by
  have hF : MuFG Fm := by
    obtain ⟨x0, hx0⟩ := hN
    refine ⟨x0, fun x hx i u => ?_⟩
    have h1 := hx0 x hx i
    unfold D7.NuFull at h1
    exact (h1 u).1
  exact linkMu Fm (muZero_of_linkDIV Fm h) hF hR hT hG
end Formalism.MainNotions.J
