-- Prove2me | solution 1 for GlobalTheory.HeckeCharacterRestriction.not_isConjPl_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:54:38.041832+00:00
-- url     : https://prove2.me/submissions/92fcfb7f-5530-48b2-ac21-d6e338335cc2

import Mathlib
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_43.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfLevelOnObjects
import Definitions.hex_76.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperLeftBlockEqSubmatrixOfRankEq
import Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftSchurMultiplierCompatibility
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralShiftExists
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_fd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsAtAndSeedFacts
import Theorems.hex_b4.hex_f9.Thm_Formalism_L2_Host_PiBar_overP
import Theorems.hex_11.hex_f1.Thm_GlobalTheory_ChainEquiv_eq_of_natCast_mem
import Theorems.hex_85.hex_01.Thm_GlobalTheory_ChainEquiv_natCast_mem_of_isConjPl
import Theorems.hex_b6.hex_29.Thm_GlobalTheory_ChainEquiv_places_sep
import Theorems.hex_3a.hex_0b.Thm_GlobalTheory_LevelPlaces_natCast_mem_of_isConjPl
import Theorems.hex_9d.hex_2b.Thm_GlobalTheory_Mem_Chr_PiBar_overP
import Theorems.hex_7b.hex_c1.Thm_GlobalTheory_StepLaw_natCast_mem_of_isConjPl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeCharacterRestriction
variable {D : D7}
variable {T : Type} {L : LevCh D T} {μ0 : T}
namespace GlobalTheory.HeckeCharacterRestriction
theorem _root_.solution (hL : L.Is μ0) (t : T) {P P' : Pl D.host.E} (h : P ∈ L.Pg ∨ P ∈ L.Q t)
    (h' : P' ∈ L.Pg ∨ P' ∈ L.Q t) : ¬ Lev.IsConjPl P P' := by
  rcases h with h | h
  · exact (GlobalTheory.ChainEquiv.places_sep L μ0 hL t).1 P h P' h'
  · rcases h' with h' | h'
    · intro hc
      obtain ⟨⟨q, hq, hcard, -, hne⟩, -⟩ := hL.Q_pl t P h
      obtain ⟨k, hk⟩ := (hL.Pg P').1 h'
      have h1 : (q : 𝓞 D.host.E) ∈ P.asIdeal := by
        rw [← hcard]
        exact Ideal.absNorm_mem P.asIdeal
      exact hne k (GlobalTheory.ChainEquiv.eq_of_natCast_mem P' hq (D.host.g_prime k)
        (GlobalTheory.ChainEquiv.natCast_mem_of_isConjPl hc h1) (L.C.P.overP hk))
    · exact (hL.Q_pl t P h).2 P' h'
end GlobalTheory.HeckeCharacterRestriction
