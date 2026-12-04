-- Prove2me | solution 1 for GlobalTheory.SymLevelDatum.norm_eq_one_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:43:50.411152+00:00
-- url     : https://prove2.me/submissions/bccfaa13-8fa5-42e3-8789-a9e3d3f1012a

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {K : Type} [Field K]
namespace GlobalTheory.SymLevelDatum
theorem _root_.solution {G : Type*} [Group G] [Finite G] (f : G →* ℂ) (g : G) : ‖f g‖ = 1 := by
  have h := isOfFinOrder_of_finite g
  obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have : ‖f g‖ ^ m = 1 := by rw [← norm_pow, ← map_pow, h1, map_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this
end GlobalTheory.SymLevelDatum
