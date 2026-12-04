-- Prove2me | solution 1 for Formalism.L2.DIV.DefFam.side_Types
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:53:21.552849+00:00
-- url     : https://prove2.me/submissions/839d1eab-ba60-4639-9110-846077b3c237

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_ba.hex_ff.Thm_Formalism_L2_DIV_BlockDat_part_top
import Theorems.hex_4a.hex_b2.Thm_Formalism_L2_DIV_BlockDat_good_part_coordinates_mono
import Theorems.hex_f9.hex_64.Thm_Formalism_L2_DIV_DefFam_isType_iff
import Theorems.hex_63.hex_4f.Thm_Formalism_L2_DIV_DefFam_stable_lifts
import Theorems.hex_55.hex_df.Thm_Formalism_L2_Col_eigSum_mono
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.DefFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] (F : DefFam K G Pl0 T J)
variable {F}
variable (F)
namespace Formalism.L2.DIV.DefFam
theorem _root_.solution {s : ℕ} (h : F.Ok s) (P : Subgroup G) (ψ : P →* Kˣ) (Zs : DefSub F.amb) (hst : Zs.Stable)
    (hsep : F.TypesSep) (hsame : F.SameTypes P ψ Zs) : (F.side P ψ Zs).Types :=
  fun j => (F.L j F.μ0).part_top (F.lvlA P ψ) (Zs.Zl j F.μ0) h.conj (h.lifts j F.μ0) h.irr
    (stable_lifts hst j F.μ0) (fun p : F.base.Ix => F.tr j p.1)
    (fun p p' hpp => hsep p.1 p.2 p'.1 p'.2 (fun e => hpp (Subtype.ext e)) j)
    ((hsame j).trans ((F.L j F.μ0).good_part_coordinates_mono _
      (Col.eigSum_mono fun x hx => (F.isType_iff _ (F.tr j) x).1 hx)))
end Formalism.L2.DIV.DefFam
