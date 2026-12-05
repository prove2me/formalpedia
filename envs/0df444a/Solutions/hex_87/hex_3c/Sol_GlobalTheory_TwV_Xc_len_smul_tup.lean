-- Prove2me | solution 1 for GlobalTheory.TwV.Xc.len_smul_tup
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:20:52.993408+00:00
-- url     : https://prove2.me/submissions/8afdb8e4-0094-467a-af2a-abbd579d0522

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_a4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LenSmulTup
import Theorems.hex_1c.hex_be.Thm_Formalism_L2_G_Pend_len_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (X : Sys p) (j : ℕ) (c : X.Lv.comp j) (γ : (X.Lv.lev j c).Γ) (L : (X.Pj j).Tup), (X.Pj j).IsLatTup L → ∀ v, len X v j ((X.Lv.lev j c).smul γ L) = len X v j L - ordP (X.G.P.W v) p (gamAt X j c γ v : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)).det := by
  intro p _ X j c γ L hL v
  exact Formalism.L2.G.Pend.len_smul X j c γ L hL v
