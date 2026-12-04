-- Prove2me | solution 1 for GlobalTheory.Pst.Test.frobEig_wdPst_cycRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:00:19.168123+00:00
-- url     : https://prove2.me/submissions/5f963ba5-3ce2-485f-a33f-4e05d991fbb4

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKurOfActStFixed
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdPstCycRepNeTrivWD
import Theorems.hex_dd.hex_49.Thm_GlobalTheory_Pst_Test_phiD_pow_per
import Theorems.hex_dd.hex_30.Thm_GlobalTheory_Pst_Test_wdMk_per_ne_zero
import Theorems.hex_61.hex_6e.Thm_GlobalTheory_Pst_Test_frobEig_wdPst_of_phiD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.Test
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [IsAlgClosure E Ω] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) (LL : FinExt l)
namespace GlobalTheory.Pst.Test
theorem _root_.solution (hV : IsPst P (cycRep P Bw.Kw LL)) :
    (wdPst P ι Bw h hj (cycRep P Bw.Kw LL)).frobEig = {((normV w : ℕ) : ℂ)} :=
  frobEig_wdPst_of_phiD P ι Bw h hj _ (per P Bw.Kw LL) (finrank_self _) hV
    (fun g => Subtype.ext (stRep_per P _ LL g)) (phiD_pow_per P _ LL) (wdMk_per_ne_zero P ι _ LL)
end GlobalTheory.Pst.Test
