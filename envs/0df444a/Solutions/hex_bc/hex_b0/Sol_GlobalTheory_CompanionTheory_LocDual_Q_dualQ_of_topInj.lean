-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.Q.dualQ_of_topInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:33:05.095482+00:00
-- url     : https://prove2.me/submissions/806e506b-ecfa-44ea-be73-5712ec0b56f5

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_a3.hex_89.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsPerfectCharacterQuotient
import Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
import Definitions.hex_e4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCocycle
import Definitions.hex_69.hex_72.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCoboundaryStatement
import Definitions.hex_24.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicCupTwoCochainLocallyConstant
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
import Theorems.hex_46.hex_8c.Thm_GlobalTheory_CompanionTheory_LocDual_Q_finite_quot
import Theorems.hex_b5.hex_7f.Thm_GlobalTheory_CompanionTheory_LocDual_Q_exists_nat_rep
import Theorems.hex_9a.hex_ca.Thm_GlobalTheory_CompanionTheory_LocDual_Q_act_locConst
import Theorems.hex_f2.hex_b4.Thm_GlobalTheory_CompanionTheory_LocDual_Q_dual_core
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_2d.Thm_GlobalTheory_CompanionTheory_GoodCoeff_goodO_structure
import Theorems.hex_5a.hex_59.Thm_GlobalTheory_CompanionTheory_LocDual_GenChar_exists_generating_character
import Theorems.hex_d5.hex_8a.Thm_GlobalTheory_CompanionTheory_LocDual_Pair_double_annihilator
import Theorems.hex_04.hex_dc.Thm_GlobalTheory_CompanionTheory_LocDual_TopCoh_coboundary_of_characters_GK
import Theorems.hex_90.hex_8d.Thm_GlobalTheory_T_cyclotomic_twist_finite_module_coboundary
import Theorems.hex_b8.hex_6e.Thm_GlobalTheory_T_lattice_open_compact_nhds_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Q
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.LocDual.Q
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → ∀ (D : D7) (l : ℕ) [Fact l.Prime] (K : FinExt l),
    TopInj ((D.loc l).PD K) → DualQ ((D.loc l).PD K) := by
  intro hT D l _ K hTop LL _ _ _ O _ _ hG L1 hL1 A A' LA LA' P hdual ϖ hϖ r hI hI'
  have hG0 : ∃ hO : IsDomain O, @IsDiscreteValuationRing O _ hO ∧ IsFractionRing O LL := hG.1
  haveI hDom : IsDomain O := hG0.choose
  haveI hDVR : IsDiscreteValuationRing O := hG0.choose_spec.1
  haveI hFrac : IsFractionRing O LL := hG0.choose_spec.2
  have h50 := GlobalTheory.CompanionTheory.GoodCoeff.goodO_structure l LL O hG ϖ hϖ
  have hFin := h50.2.1
  have hle : (l : O) ∈ Ideal.span {ϖ} := h50.2.2.2.1.choose_spec.1
  have hInt := h50.2.2.2.2.2
  have hdual' := (GlobalTheory.T.lattice_open_compact_nhds_basis D l K LL O hG A LA ϖ hϖ).2.2.2.2 A' LA' P hdual
  have hF1 := finite_quot O A.V LA.T ϖ r hFin LA.fg
  have hF2 := finite_quot O A'.V LA'.T ϖ r hFin LA'.fg
  have hlp : l.Prime := Fact.out
  have hn : 0 < r + 1 := Nat.succ_pos r
  have hlO : ((l ^ (r + 1) : ℕ) : O) ∈ Ideal.span {ϖ ^ r} := by
    refine (Ideal.mem_span_singleton.1 hle).elim fun b hb => Ideal.mem_span_singleton.2 ?_
    rw [Nat.cast_pow, hb, mul_pow, pow_succ ϖ r]
    exact ⟨ϖ * b ^ (r + 1), by ring⟩
  let w : ↥(GK K) →* ℤ_[l] := GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo.chiInt (D.loc l) K
  let χ : ↥(GK K) →* (ZMod (l ^ (r + 1)))ˣ := ((PadicInt.toZModPow (r + 1)).toMonoidHom.comp w).toHomUnits
  have hcomp : ∀ g, ∃ u : ℤ_[l], (u : ℚ_[l]) = ((((D.loc l).PD K).χ g : ℚ_[l]ˣ) : ℚ_[l]) ∧
      PadicInt.toZModPow (r + 1) u = (χ g : ZMod (l ^ (r + 1))) := fun g => ⟨w g, rfl, rfl⟩
  have hu0 : ∀ g, ∃ o : O, algebraMap O LL o = algebraMap ℚ_[l] LL (w g : ℚ_[l]) := fun g => hInt (w g)
  refine (GlobalTheory.CompanionTheory.LocDual.GenChar.exists_generating_character O ϖ hϖ r (l ^ (r + 1)) (pow_pos hlp.pos _) hF1.1 hlO).elim fun ψ₀ hψ => ?_
  exact dual_core ((D.loc l).PD K) hTop hG L1 hL1 A A' LA LA' P hdual (fun x => hdual'.2 x) ϖ hϖ r hI hI'
    hF1.1 hF1.2 hF2.2 (l ^ (r + 1)) hlO χ ψ₀ hψ.1 hψ.2 (fun g => (hu0 g).choose)
    (fun g => (hu0 g).choose_spec)
    (fun g => exists_nat_rep (IsFractionRing.injective O LL) hInt _ (r + 1) hlO (w g) _ (hu0 g).choose_spec)
    (act_locConst D l K LL O hG A LA ϖ hϖ r hI) (act_locConst D l K LL O hG A' LA' ϖ hϖ r hI')
    (GlobalTheory.CompanionTheory.LocDual.TopCoh.coboundary_of_characters_GK hT D l K (r + 1) χ hn hcomp) (GlobalTheory.CompanionTheory.LocDual.Pair.double_annihilator hT D l K (r + 1) χ hn hcomp)
    (GlobalTheory.T.cyclotomic_twist_finite_module_coboundary hT D l K (r + 1) χ hn hcomp)
end GlobalTheory.CompanionTheory.LocDual.Q
