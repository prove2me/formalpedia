-- Prove2me | solution 1 for GlobalTheory.T.conj_point_norm_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:42:44.008605+00:00
-- url     : https://prove2.me/submissions/e4998c6a-b5ed-4efe-98fa-98f965975c9b

import Mathlib
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPointNormPowEq
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_ad.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPointNormPowEqStatement
import Theorems.hex_18.hex_2b.Thm_GlobalTheory_Mean4O_Cover_pn_pow_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (V : Cover Y) (A : Adl C Y) (L : HermLB V.p) (k : ℕ), V.Induces A L k → ∀ (σ σ' : F →+* ℂ) (y : Pts Y σ) (y' : Pts Y σ'), y'.1 = spMap (starRingEnd ℂ) ≫ y.1 → C.pn Y σ' A.D (A.m σ') (C.cx Y σ' (genAt A.D (under y'))) y' ^ k = C.pn Y σ A.D (A.m σ) (C.cx Y σ (genAt A.D (under y))) y ^ k := by
  first | exact @GlobalTheory.Mean4O.Cover.pn_pow_conj | exact GlobalTheory.Mean4O.Cover.pn_pow_conj | (intros; apply GlobalTheory.Mean4O.Cover.pn_pow_conj <;> assumption)
end _root_.GlobalTheory.T
