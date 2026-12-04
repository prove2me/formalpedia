-- Prove2me | solution 1 for GlobalTheory.DatumLaw.ite_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:30:03.009284+00:00
-- url     : https://prove2.me/submissions/5bb9e4ac-15d6-4baa-ab33-b649104bb527

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
open Classical
namespace GlobalTheory.DatumLaw
theorem _root_.solution {G Y K : Type} [Group G] [Field K] (J : Subgroup G) (act : G → Y → Y) (hact : ∀ g x, act g⁻¹ (act g x) = x)
    (S : Y → Prop) (val : Y → K) (μ lam : G → K)
    (h : ∀ g ∈ J, ∀ x, S x → S (act g x) ∧ val (act g x) * μ g = lam g * val x) {g : G} (hg : g ∈ J) (x : Y) :
    (if S (act g x) then val (act g x) else 0) * μ g = lam g * if S x then val x else 0 := by
  by_cases hx : S x
  · rw [if_pos hx, if_pos (h g hg x hx).1, (h g hg x hx).2]
  · rw [if_neg hx, if_neg fun h' => hx (hact g x ▸ (h g⁻¹ (inv_mem hg) _ h').1), zero_mul, mul_zero]
end GlobalTheory.DatumLaw
