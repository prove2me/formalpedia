-- Prove2me | solution 1 for GlobalTheory.KerStab.factor_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:04:29.949478+00:00
-- url     : https://prove2.me/submissions/daf21118-0e20-4771-af88-5e7b01933786

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HermitianCodeWordWeilElementMemQuadraticField
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_09.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapMemValCTrue
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_a1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DifferentiableSumU
import Definitions.hex_a9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelTermTargetStabiliserLaw
import Definitions.hex_97.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelLawOfFiniteDatumLaw
import Definitions.hex_70.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnFieldRamificationIdxInEqOne
import Definitions.hex_6d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberBadPrimesNoConjugatePair
import Definitions.hex_5b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryStabiliserSelfDualLatticeNormOne
import Definitions.hex_7f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerFormValueStep
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_ca.hex_b3.Thm_GlobalTheory_MatLaw_muAt_det
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_eb.hex_f6.Thm_GlobalTheory_TopLaw_exists_pass
import Theorems.hex_a1.hex_db.Thm_GlobalTheory_TopLaw_rhoT_inv
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
open GlobalTheory GlobalTheory.KerStab
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep GlobalTheory.TopLaw GlobalTheory.Mem.Col2
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}
namespace GlobalTheory.KerStab
theorem _root_.solution (i : ℕ) {j j' : ℕ} {Λ : LevFam X.E X.K (R.N j) Pr.vGs} {Θ : LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K))}
    {Λ' : LevFam X.E X.K (R.N j') Pr.vGs} {Θ' : LevQFam X.E X.K (R.N j') (QE sel (mu : Chr X.F X.E X.K))}
    (hd : Disjoint Pr.vGs (QE sel (mu : Chr X.F X.E X.K))) (p : ChPt (R := R) sel mu u j) (p' : ChPt (R := R) sel mu u j')
    (g : FrmG Λ' Θ') (hg : g • p' = p') :
    ∃ (κ : GLQ X.E (R.N j) (rowSG Pr sel mu)) (κ' : GLQ X.E (R.N j') (rowSG Pr sel mu)) (a a' : rowSG Pr sel mu → X.Kˣ),
      (∀ P, frsF sel mu p P = (1 : UF X.E (R.N j)).1 * (frsF sel mu p P * ((κ P)⁻¹).1)) ∧
      (∀ P, frsF sel mu p' P = g.1.1 * (frsF sel mu p' P * ((κ' P)⁻¹).1)) ∧
      (∀ P, LevAt Λ Θ P (κ P) (a P)) ∧ (∀ P, LevAt Λ' Θ' P (κ' P) (a' P)) ∧
      ∏ P : rowSG Pr sel mu, (rhoS Ch sel mu i P ((LinearEquiv.det (κ⁻¹ P).1 : X.Eˣ) : X.E) *
          rhoT Ch sel mu i P ((LinearEquiv.det (κ'⁻¹ P).1 : X.Eˣ) : X.E)) =
        ∏ P : rowSG Pr sel mu, muAt Ch sel mu cst i P ((LinearEquiv.det g.1.1 : X.Eˣ) : X.E) ∧
      (∏ P, a' P) * (∏ P, a P)⁻¹ = Λ'.chr g.2.1 * Θ'.chr g.2.2 := by
  obtain ⟨κ, a, hκ, ha, ea⟩ := exists_pass hd (1 : FrmG Λ Θ) p
  obtain ⟨κ', a', hκ', ha', ea'⟩ := exists_pass hd g p'
  rw [one_smul] at hκ
  rw [hg] at hκ'
  refine ⟨κ, κ', a, a', hκ, hκ', ha, ha', Finset.prod_congr rfl fun P _ => ?_, ?_⟩
  · have h1 : ((κ P)⁻¹).1 = 1 := by
      have h := hκ P
      change _ = 1 * _ at h
      rw [one_mul] at h
      exact (left_eq_mul.1 h)
    have h2 : LinearEquiv.det (κ' P).1 = LinearEquiv.det g.1.1 := by
      have h := congrArg LinearEquiv.det (hκ' P)
      rw [map_mul, map_mul, Subgroup.coe_inv, map_inv, mul_left_comm, left_eq_mul, mul_inv_eq_one] at h
      exact h.symm
    have h3 : rhoS Ch sel mu i P ((LinearEquiv.det (κ⁻¹ P).1 : X.Eˣ) : X.E) = 1 := by
      rw [Pi.inv_apply, h1, map_one, Units.val_one]
      have hr : redP P.1 (1 : X.E) = 1 := reduction_coe P.1 1
      have hu : IsUnit (redP P.1 (1 : X.E)) := hr ▸ isUnit_one
      unfold rhoS LocE.unitV
      rw [dif_pos hu, show hu.unit = 1 from Units.ext hr, map_one, Units.val_one]
    rw [h3, one_mul, Pi.inv_apply, rhoT_inv, ← GlobalTheory.MatLaw.muAt_det (cst := cst), h2]
  · rw [ea', ea]
    change _ * (Λ.chr 1 * Θ.chr 1)⁻¹ = _
    rw [map_one, map_one, mul_one, inv_one, mul_one]
end GlobalTheory.KerStab
