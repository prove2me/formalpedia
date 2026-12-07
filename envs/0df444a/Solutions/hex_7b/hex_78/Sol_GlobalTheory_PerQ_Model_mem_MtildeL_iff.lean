-- Prove2me | solution 1 for GlobalTheory.PerQ.Model.mem_MtildeL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:09:30.585476+00:00
-- url     : https://prove2.me/submissions/7ad98c92-40dd-4c3a-b3dc-b944c3649717

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0c.hex_a2.Thm_Formalism_L2_Col_GSD_mem_intNab_iff
import Theorems.hex_4a.hex_8f.Thm_Formalism_L2_Col_mtildeOk
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_PeriodOnStep_rowSec_rep
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.KerRat
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.Model
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)
namespace GlobalTheory.PerQ.Model
theorem _root_.solution (hX : X.Ok) (hd : Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K))) (z : MtildeV W Ch sel mu P) :
    z ∈ MtildeL W Ch sel mu P ↔ ∀ c : (stepX Ch sel mu P).Cl,
      z.1 (PeriodOnStep.rowPt Ch sel mu P c) ∈ nabAt X.emb W.sgTrue ((stepX Ch sel mu P).rep c).1.1.deco.1.N := by
  refine (GSD.mem_intNab_iff _ (mtildeOk W Ch sel mu hX P) (PeriodOnStep.rowSec W Ch sel mu P hd) z).trans ?_
  rw [(PeriodOnStep.clEquiv W Ch sel mu P hd).surjective.forall]
  refine forall_congr' fun c => ?_
  rw [PeriodOnStep.rowSec_rep]
  exact Iff.rfl
end GlobalTheory.PerQ.Model
