-- Prove2me | solution 1 for GlobalTheory.TopVanish.vanish_of_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:05:27.650382+00:00
-- url     : https://prove2.me/submissions/3daf5c81-040f-45d4-b7f6-e63398da4829

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_89.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZeroStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishOfLattice
import Theorems.hex_08.hex_cb.Thm_GlobalTheory_TopVanish_ringHom_eq_val
import Theorems.hex_cc.hex_f3.Thm_GlobalTheory_TopVanish_vanish_of_lattice
import Theorems.hex_f6.hex_cc.Thm_GlobalTheory_TopVanish_exists_residue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4f.hex_6e.Thm_GlobalTheory_Cyc_TwistLift_isCyc_unique
import Theorems.hex_b9.hex_32.Thm_GlobalTheory_Cyc_isCyc_cycChar
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_LocalIntegers_good_integers
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR
import Theorems.hex_ed.hex_28.Thm_GlobalTheory_T_hom_to_characterLine_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep GoodO)
open GlobalTheory GlobalTheory.TopVanish
namespace GlobalTheory.TopVanish
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P), S.Real → S.Vanish := by
  intro hT l _ P S hS
  obtain ⟨hst, ⟨-, -, hχ, hε⟩, h1, h2, h3⟩ := S.hyp
  have hlam : Irreducible S.Γ.lam := hst.2.2.2.2.2
  obtain ⟨hO, hf⟩ := GlobalTheory.LocalIntegers.good_integers l S.LL
  obtain ⟨_, -, -, hl, -⟩ := GlobalTheory.Per.integers_completeDVR l S.LL
  obtain ⟨k, _, _, _, _, hres⟩ := exists_residue hlam l hl (hf 1)
  obtain ⟨R, -, -, F, M, hω, ⟨q, hq, hk, hqρ⟩, -⟩ := hS k hres
  refine vanish_of_lattice hT S.K hO S.Γ hlam.ne_zero hχ.1 M.T q hq hk hqρ M.ω (fun g => ?_)
    fun e he he' => GlobalTheory.T.hom_to_characterLine_eq_zero F M h1 h2 h3 e he (he'.trans_le (by exact_mod_cast S.D.one_le_letterBlockLength))
  have hc : GlobalTheory.Cyc.IsCyc P.χQ := P.χQ_cyc
  let u : ℤ_[l] := (cyclotomicCharacter (PadicAlgCl l) l
      (MulSemiringAction.toRingAut (Formalism.GaloisCohomology.GK l S.K.1) (PadicAlgCl l) (S.K.1.fixingSubgroupEquiv g)) : ℤ_[l]ˣ)
  have hu : (u : ℚ_[l]) = (P.χQ (g : GQ l) : ℚ_[l]) := by
    rw [GlobalTheory.Cyc.TwistLift.isCyc_unique hc (GlobalTheory.Cyc.isCyc_cycChar l)]; rfl
  have h4 : (S.Γ.ε g : S.O) = algebraMap ℤ_[l] S.O u := by
    apply Subtype.ext
    refine (hε g).trans ?_
    rw [P.PD_χ, ← hu]
    rfl
  rw [hω, h4]
  exact ringHom_eq_val ((algebraMap S.O k).comp (algebraMap ℤ_[l] S.O)) u
end GlobalTheory.TopVanish
