-- Prove2me | solution 1 for GlobalTheory.T.exists_pel_reduction_lie_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:05:03.226493+00:00
-- url     : https://prove2.me/submissions/a58f29c2-c4d1-4aaa-896d-2a50e2531b0e

import Mathlib
import Definitions.hex_5a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPelReductionLieMultiplicity
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPelReductionLieMultiplicityStatement
import Theorems.hex_0e.hex_c5.Thm_GlobalTheory_BdDim_exists_pat_abPart
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (T : Formalism.L2.Pj.CDVR) (t : SAB H (Sp T.V)) (P : PELUnif (maximalIdeal T.V) t), ∃ Q : PAT H (Sp T.V), (∀ (F : Type) [Field F] [IsAlgClosed F] (f : T.V →+* F), Function.Injective f → ∀ (τ : 𝓞 E →+* F) (N : ℕ), LieMult t.act (spMap f) τ N → ∃ n, LieMult Q.t.act (spMap f) τ n ∧ n + Module.finrank (𝓞 E) P.D.toPre.X = N) ∧ ∀ (k : Type) [Field k] (r : T.V →+* k), IsLocalHom r → IsAbPart t.G (spMap r) Q.t.G (spMap r) := by
  first | exact @GlobalTheory.BdDim.exists_pat_abPart | exact GlobalTheory.BdDim.exists_pat_abPart | (intros; apply GlobalTheory.BdDim.exists_pat_abPart <;> assumption)
end _root_.GlobalTheory.T
