-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.degOneUnram_rowSG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:39:40.679617+00:00
-- url     : https://prove2.me/submissions/857f545f-5a13-4f7d-b158-9b51da92cb13

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotient
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharLocalEqInvTypeCharacter
import Theorems.hex_e3.hex_26.Thm_GlobalTheory_Mem_Col2_degOneUnram_of_mem_vGs
import Theorems.hex_d9.hex_25.Thm_GlobalTheory_Mem_Col2_degOneUnram_of_mem_QE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)}
    (hsel : IsSel X sel) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (P : rowSG Pr sel mu) : DegOneUnram P.1 := by
  classical
  rcases Finset.mem_union.1 P.2 with h | h
  exacts [degOneUnram_of_mem_vGs hX hPr h, degOneUnram_of_mem_QE hX hsel mu h]
end GlobalTheory.Mem.Col2
