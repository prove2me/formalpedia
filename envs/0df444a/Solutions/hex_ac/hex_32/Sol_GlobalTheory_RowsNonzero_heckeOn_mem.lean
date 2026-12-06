-- Prove2me | solution 1 for GlobalTheory.RowsNonzero.heckeOn_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:20:25.629095+00:00
-- url     : https://prove2.me/submissions/b95f8e12-93ff-4ad5-b8be-2fb7846be337

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_57.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteIndexDimensionCounts
import Definitions.hex_af.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CharacterPartsGaps
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DownUpLambdaOperators
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Definitions.hex_ca.hex_81.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_DimPartsOfGoodIdempotentZero
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsCharacterEigenvectorOfCommutingRepresentat
import Definitions.hex_51.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeEigenfunctionOfLiftableElement
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOnMemGoodPart
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_6a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateUnitaryLifts
import Definitions.hex_2e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHeckeOpFullOfLevel
import Theorems.hex_b7.hex_77.Thm_GlobalTheory_HeckeModel_heckeOn_mem_goodPart
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_83.hex_d7.Thm_GlobalTheory_RowsNonzero_AtTypePrimes_offAt
import Theorems.hex_c4.hex_df.Thm_GlobalTheory_SphericalOps_isDC_of_rep
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.RowsNonzero
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HeckeModel GlobalTheory.SphericalOps
variable {D : D7}
variable {V : HSp D} {S : D.what₂.Tau → SPar} {β : GL (Fin V.rank) (Lev.EAf D)}
theorem solution {θ : InfFam D} {M : DSModel V S} {L L' : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank}
    (h : AtTypePrimes β L) (h' : AtTypePrimes β L') {G : Type} [Group G] [Fintype G] (eG : G ≃* G0 L.Pg L.r) (a : G → ℂ)
    {P : HeightOneSpectrum (𝓞 D.host.E)} {d : List ℤ} {A : Finset (GA D V)}
    (hA : Hecke₂ V (levS V β L') (levChi V β L') (GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.finS D) P d A) {T : MMap M}
    (hT : T ∈ goodPart θ M (levS V β L') (levChi V β L') (gaL V β L eG a)) :
    heckeOn M A T ∈ goodPart θ M (levS V β L') (levChi V β L') (gaL V β L eG a) := by
  obtain ⟨e, f, ϖ, α, hS, hp, -, -, -, hJ, -, hα, -, -, hc⟩ := hA
  obtain ⟨hf, hcf, hfin, -⟩ := (GlobalTheory.IdemSupport.supported_group_and_prime_idempotents V).2.2.1 P e f hp
  obtain ⟨large₂, hLg⟩ := ((GlobalTheory.IdemSupport.supported_group_and_prime_idempotents V).1 f hf hcf).1
  have hK : ∀ g, g ∈ levG V β L' ⊓ large₂ ↔ g ∈ KsphC V ∅ ∧ SuppF V f g := fun g =>
    ⟨fun hg => ⟨(hJ g ((hLg g).1 hg.2)).1 hg.1, (hLg g).1 hg.2⟩, fun hg => ⟨(hJ g hg.2).2 hg.1, (hLg g).2 hg.2⟩⟩
  exact heckeOn_mem_goodPart (AtTypePrimes.offAt (L := flagL L) ⟨h.1, h.2⟩ hS hp hLg hK) (h'.offAt hS hp hLg hK)
    (fun g hg => hfin g ((hLg g).1 hg)) eG a ((hLg α).2 hα) (isDC_of_rep hLg hc) hT
