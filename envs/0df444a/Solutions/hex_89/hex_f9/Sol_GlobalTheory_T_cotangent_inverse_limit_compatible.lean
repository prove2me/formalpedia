-- Prove2me | solution 1 for GlobalTheory.T.cotangent_inverse_limit_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:02:17.623838+00:00
-- url     : https://prove2.me/submissions/222872ce-5c76-4e01-8a78-7fb50aca266a

import Mathlib
import Definitions.hex_12.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentInverseLimitCompatible
import Mathlib
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentInverseLimitCompatibleStatement
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_22.hex_8d.Thm_GlobalTheory_SqZeroPt_cn_hits_compatible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open GlobalTheory.SqZeroPt GlobalTheory.PDivGroup GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (O : Type) [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O] (G : GlobalTheory.PDivGroup p O) (A : Over (Sp O)) [GrpObj A] (t : G.TorsionTower A), Module.Finite O (Wmod A) → (∀ n, Function.Surjective (cn t n)) → (∀ (n : ℕ) (w : Wmod A), cn t n w = 0 → w ∈ (Ideal.span {(p : O) ^ n} • ⊤ : Submodule O (Wmod A))) → (∀ (n : ℕ) (w : Wmod A), GlobalTheory.PDiv.cotMap (G.res n) (cn t (n + 1) w) = cn t n w) → (∀ (n : ℕ) (c : O) (w : Wmod A), cn t n (c • w) = c • cn t n w) → ∀ u : G.omega, ∃ w, ∀ n, cn t n w = u.1 n := by
  first | exact @GlobalTheory.SqZeroPt.cn_hits_compatible | exact GlobalTheory.SqZeroPt.cn_hits_compatible | (intros; apply GlobalTheory.SqZeroPt.cn_hits_compatible <;> assumption)
end _root_.GlobalTheory.T
