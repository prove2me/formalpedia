-- Prove2me | solution 1 for GlobalTheory.Mean4O.Setup.Core.exp_le_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:01:00.596875+00:00
-- url     : https://prove2.me/submissions/6ae4ea51-2d01-4414-90a9-c8889ffa6daa

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Theorems.hex_b3.hex_37.Thm_GlobalTheory_Mean4O_Setup_CoreWith_r_eq
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_5f.hex_4a.Thm_GlobalTheory_HodgeDomain_BdData_r_eq
import Theorems.hex_f1.hex_c1.Thm_GlobalTheory_ShFam_IsBdOf_r_eq
import Theorems.hex_8e.hex_ba.Thm_GlobalTheory_ShFam_exp_le_rFlag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.Setup
variable {D : D7} (O : Setup D)
open GlobalTheory.Mean4O.Setup.Core
variable {O} (h : O.Core) (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ)
include h
namespace GlobalTheory.Mean4O.Setup.Core
theorem _root_.solution (z : Pts (O.var c) σ) : Real.exp 1 ≤ O.met.r c σ z := by
  obtain ⟨_, P, h⟩ := h
  rw [h.r_eq]
  exact exp_le_rFlag
end GlobalTheory.Mean4O.Setup.Core
