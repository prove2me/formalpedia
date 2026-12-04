-- Prove2me | solution 1 for GlobalTheory.CharValCompare.ordDet_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:05:55.659066+00:00
-- url     : https://prove2.me/submissions/9f3e2440-892b-42bc-b001-7a5538877d45

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_StandardDeterminantUnits
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Theorems.hex_83.hex_d5.Thm_GlobalTheory_CharValCompare_val_star_eq_one
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_32.hex_17.Thm_GlobalTheory_CharValCompare_val_dual
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq
import Theorems.hex_00.hex_c4.Thm_GlobalTheory_CharValCompare_ordE_eq_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Ker GlobalTheory.Survey.StandardDeterminantUnits
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace GlobalTheory.CharValCompare
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {N : Submodule (𝓞 E) (Sp E n)} (hN : IsSdLat N) (h : ordDet P N = 0) :
    ordDet (conjPrime₂ P) N = 0 := by
  obtain ⟨f, hf⟩ := exists_isFr P hN.1
  obtain ⟨f', hf'⟩ := exists_isFr (conjPrime₂ P) hN.1
  have := val_dual hN hf hf'
  rw [ordDet_eq hf, ordE_eq_zero_iff (dt_ne _)] at h
  rw [map_mul, val_star_eq_one h, one_mul] at this
  rwa [ordDet_eq hf', ordE_eq_zero_iff (dt_ne _)]
end GlobalTheory.CharValCompare
