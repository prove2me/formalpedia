-- Prove2me | solution 1 for GlobalTheory.PeriodOnStep.classSum_ofStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:20:35.616277+00:00
-- url     : https://prove2.me/submissions/d663eace-7093-46e8-a250-4922716ff950

import Mathlib
import Definitions.hex_da.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFormsOfToH
import Definitions.hex_33.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefActionReprMemSubfield
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_PeriodOnStep_rowSec_rep
import Theorems.hex_65.hex_e8.Thm_GlobalTheory_PeriodOnStep_card_stab
import Theorems.hex_00.hex_ee.Thm_GlobalTheory_PeriodOnStep_ofStep_val
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_1a.hex_02.Thm_Formalism_L2_Col_BiPair_sumOf_indep
import Theorems.hex_4e.hex_a3.Thm_Formalism_L2_Col_GFam_wt_eq
import Theorems.hex_fc.hex_6d.Thm_Formalism_L2_Col_GSD_Iso_card_stab
import Theorems.hex_27.hex_e5.Thm_Formalism_L2_Col_GSD_wt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeriodOnStep
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.PeriodClassSum GlobalTheory.Mem.Col2
open scoped Matrix ComplexOrder
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs) (hd : Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K)))
  (hF : ((stepX Ch sel mu P).fam X.emb W.sgTrue).Ok) (h' : (dualGSD W Ch sel mu P).Ok)
namespace GlobalTheory.PeriodOnStep
theorem _root_.solution [Fintype (stepX Ch sel mu P).Cl] (h : (mtildeGSD W Ch sel mu P).Ok)
    (x : (stepX Ch sel mu P).FormsK X.emb W.sgTrue hF) (z : (mtildeGSD W Ch sel mu P).EqFun) :
    classSum W Ch sel mu P h (ofStep W Ch sel mu P hd hF h' x) z = ∑ c : (stepX Ch sel mu P).Cl,
      ((Nat.card ((stepX Ch sel mu P).Stab c) : ℕ) : X.K)⁻¹ * pairBK W.sgTrue (x.1 c) (z.1 (rowPt Ch sel mu P c)) := by
  letI := h.fintypeCl
  refine ((rowPair W Ch sel mu P).sumOf_indep h _ (rowSec W Ch sel mu P hd) _ z).trans ?_
  refine (Fintype.sum_equiv (clEquiv W Ch sel mu P hd) _ _ fun c => ?_).symm
  rw [GSD.wt_eq, rowSec_rep, card_stab W Ch sel mu P hd, ← ofStep_val W Ch sel mu P hd hF h' x c]
  rfl
end GlobalTheory.PeriodOnStep
