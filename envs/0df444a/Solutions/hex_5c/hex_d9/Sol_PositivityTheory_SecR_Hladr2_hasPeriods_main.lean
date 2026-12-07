-- Prove2me | solution 1 for PositivityTheory.SecR.Hladr2.hasPeriods_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:44:18.268078+00:00
-- url     : https://prove2.me/submissions/88006458-a277-432d-b008-998afc0e849b

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_60.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateLimitCongruenceStatement
import Definitions.hex_a0.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateScaledIterateTendsStatement
import Definitions.hex_2d.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinearStatement
import Definitions.hex_ac.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateCommutingSeriesUniqueStatement
import Definitions.hex_51.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateEventuallyZeroStatement
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateTorsionApproximationStatement
import Definitions.hex_35.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateLimitKernelZeroStatement
import Definitions.hex_b3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFBOfNear
import Definitions.hex_24.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNearPowerExistsStatement
import Definitions.hex_df.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesDeRhamPeriodStatement
import Definitions.hex_dc.hex_ce.Def_Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_LAdicHeckeDeRham_LAdicHeckeFields_Reduce
import Definitions.hex_d5.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateNormCyclotomicStatement
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateEndomorphismSeriesExistsStatement
import Definitions.hex_3e.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterValuesIntegralStatement
import Definitions.hex_14.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPropertiesResidueStatement
import Definitions.hex_a3.hex_e5.Def_Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_LAdicHeckeDeRham_LAdicHeckeFields_FieldOfLeaves
import Theorems.hex_4e.hex_df.Thm_PositivityTheory_SecR_Hladr2_pre_period
import Theorems.hex_c8.hex_d0.Thm_P2M_PositivityTheory_SecR_Hladr2__D_algebraMap_8cb61104a287
import Theorems.hex_9c.hex_ec.Thm_PositivityTheory_SecR_Hladr2_fil_iff
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f1.hex_d4.Thm_GlobalTheory_DRFil_fil_iff
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_6f.hex_27.Thm_GlobalTheory_T_lubin_tate_norm_cyclotomic
import Theorems.hex_56.hex_de.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__D_algebraMap_11744f2a3f79
import Theorems.hex_f4.hex_30.Thm_PositivityTheory_LocInh_tie_o


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open PositivityTheory PositivityTheory.SecR PositivityTheory.SecR.Hladr2
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.SecR.Hladr2
theorem _root_.solution (HT : TiltLeaf) (HP : ProductLeaf) {l : ℕ} [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (hT : Nonempty (LocTied6 l P AI))
    (K : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ) (hLT : IsLTChar K χ)
    (hc : Continuous (fun g => (((χ g : (↥K.1)ˣ) : ↥K.1) : Om l))) : HasPeriods P K χ := by
  obtain ⟨T⟩ := hT
  have hN := GlobalTheory.T.lubin_tate_norm_cyclotomic K χ hLT hc
  obtain ⟨π, z, hD⟩ := hLT
  choose t ht using fun μ => pre_period HT K χ π z hD hc μ
  have hP := HP K χ hN t ht
  intro μ
  obtain ⟨y, hy⟩ : ∃ y : P.R.BdR, T.eD y = algebraMap (Formalism.Per6.BdRp l) (Formalism.Per6.BdR l) (t μ) :=
    ⟨_, T.eD.apply_symm_apply _⟩
  have f1 := fil_iff T K 1 hy
  have f2 := fil_iff T K 2 hy
  have f0 := fil_iff T K 0 hy
  rw [Nat.cast_one] at f1
  rw [Nat.cast_ofNat] at f2
  rw [Nat.cast_zero] at f0
  have hF1 : thB l (t μ) = 0 → t μ ∈ FB l 1 := fun h => by
    rw [FB, pow_one]; exact h
  refine ⟨y, ?_, ?_, ?_⟩
  · intro g hg hfix
    apply T.eD.injective
    rw [T.actD, map_mul, hy, PositivityTheory.LocInh.tie_o, σD_algebraMap, (ht μ).2.1 g hg hfix, map_mul]
    rfl
  · intro hμ
    exact ⟨f1.2 (hF1 ((ht μ).2.2 hμ)), fun h => (hP μ).1 hμ (f2.1 h)⟩
  · intro hμ
    refine ⟨f0.2 ?_, fun h => (hP μ).2 hμ (f1.1 h)⟩
    rw [FB, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
end PositivityTheory.SecR.Hladr2
