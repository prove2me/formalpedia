-- Prove2me | solution 2 for GlobalTheory.ExpFrame.Tests.jumps_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:45:47.835353+00:00
-- url     : https://prove2.me/submissions/ecb53a44-ee99-432a-92a4-a9c14509603c

import Mathlib
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_d1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDataOfCongruentHeckeSystem
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Definitions.hex_c2.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HeightTrivialParameterEqZero
import Theorems.hex_32.hex_3a.Thm_GlobalTheory_ExpFrame_Tests_exists_bridge
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_95.hex_95.Thm_GlobalTheory_MemLoc_exists_locPrime_tied
import Theorems.hex_1a.hex_a2.Thm_GlobalTheory_PlaceBallNormLemmas_exists_bridge
import Theorems.hex_31.hex_b9.Thm_GlobalTheory_Pst_IsJumpsAt_count_eq
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.Published.CharAboveModel
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Tests
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.ExpFrame.Tests
theorem _root_.solution {n : ℕ} {r : G E Ω →* GL (Fin n) (Qbar l)} {J J' : (E →+* Qbar l) → Multiset ℤ}
    (h : CrysWith r J) (h' : CrysWith r J') : J = J' := by
  funext τ
  obtain ⟨w, A, hA, LL, Bw, hI, hτ0⟩ := exists_bridge Ω τ
  obtain ⟨P, AI, ⟨T⟩⟩ := GlobalTheory.MemLoc.exists_locPrime_tied l
  have h1 := (h'.2 _ _ ⟨T⟩ w A hA _ Bw hI).2 _ _ _ hτ0
  obtain ⟨L, r', hM, -, τ', hτ, hc⟩ := (h.2 _ _ ⟨T⟩ w A hA _ Bw hI).2 _ _ _ hτ0
  ext a
  exact_mod_cast (hc a).trans (IsJumpsAt.count_eq _ hM hτ h1 a).symm
end GlobalTheory.ExpFrame.Tests
