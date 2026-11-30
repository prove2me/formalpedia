-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.Dd.Lies.eq_placeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:39:27.786817+00:00
-- url     : https://prove2.me/submissions/98a6263f-2222-45c4-a982-2240c0fd63d7

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
import Definitions.hex_86.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocalValuationLogNormsExistence
import Theorems.hex_df.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_Lies_norm_lt_one_iff
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Dd
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
namespace GlobalTheory.CompanionTheory.Ar.Br.Dd
namespace Lies
theorem _root_.solution {κ : K →+* ℂ_[p]} {la : HeightOneSpectrum (𝓞 K)} (h : Lies κ la) : la = placeOf κ :=
  HeightOneSpectrum.ext (Ideal.ext fun x => (h.norm_lt_one_iff x).symm)
end Lies
end GlobalTheory.CompanionTheory.Ar.Br.Dd
