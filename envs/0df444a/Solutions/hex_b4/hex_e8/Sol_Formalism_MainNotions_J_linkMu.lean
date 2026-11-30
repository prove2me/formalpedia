-- Prove2me | solution 1 for Formalism.MainNotions.J.linkMu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:00:23.150529+00:00
-- url     : https://prove2.me/submissions/3c581218-dc3a-4f78-a875-59f392ed3470

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_e7.hex_16.Thm_Formalism_MainNotions_J_nprimeMuR_at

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hZ : MuZero Fm) (hF : MuFG Fm) (hR : MuRank Fm)
    (hT : MuTu Fm) (hG : MuDGam Fm) : LinkMu Fm := by
  obtain ⟨a1, hZ⟩ := hZ
  obtain ⟨a2, hF⟩ := hF
  obtain ⟨a3, hR⟩ := hR
  obtain ⟨CT, a4, hT⟩ := hT
  obtain ⟨CG, a5, hG⟩ := hG
  refine ⟨2 * (Real.log 4 + 3 + CT + CG),
    max (Fm.x1 + 1) (max a1 (max a2 (max a3 (max a4 a5)))), fun x hx i u => ?_⟩
  have b0 : Fm.x1 < x := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hx)
  have c1 := (le_max_right _ _).trans hx
  have b1 : x ≥ a1 := (le_max_left _ _).trans c1
  have c2 := (le_max_right _ _).trans c1
  have b2 : x ≥ a2 := (le_max_left _ _).trans c2
  have c3 := (le_max_right _ _).trans c2
  have b3 : x ≥ a3 := (le_max_left _ _).trans c3
  have c4 := (le_max_right _ _).trans c3
  have b4 : x ≥ a4 := (le_max_left _ _).trans c4
  have b5 : x ≥ a5 := (le_max_right _ _).trans c4
  obtain ⟨-, -, -, -, -, -, sQD, -, -, -, -, -, -, -, -, -, -, -, -, -, sG, -, -⟩ := Fm.sizes x b0 i
  exact nprimeMuR_at (Fm.L x i) sQD sG (Fm.nprimeDef x b0 i) (hZ x b1 i)
    (fun u => ⟨hF x b2 i u, hR x b3 i u⟩) CT CG (hT x b4 i) (hG x b5 i) u
end Formalism.MainNotions.J
