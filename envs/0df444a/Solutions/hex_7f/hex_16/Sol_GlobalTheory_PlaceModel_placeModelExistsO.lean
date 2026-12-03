-- Prove2me | solution 1 for GlobalTheory.PlaceModel.placeModelExistsO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:06:57.126154+00:00
-- url     : https://prove2.me/submissions/f8b85e45-638d-4063-9bc7-fec711d85db8

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_23.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemHermitianStandardLatticeIffPairingIntegral
import Definitions.hex_57.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LinearIndependentWave
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Theorems.hex_60.hex_d2.Thm_GlobalTheory_PlaceModel_symplO_skew
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_aa.hex_89.Thm_GlobalTheory_PlaceModel_coe_latFrame
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_PlaceModel_isSelfDualC_latFrame
import Theorems.hex_74.hex_dd.Thm_GlobalTheory_PlaceModel_latO_le_top
import Theorems.hex_6e.hex_2c.Thm_GlobalTheory_PlaceModel_idem_smul_mem
import Theorems.hex_4d.hex_60.Thm_GlobalTheory_PlaceModel_infPart_half
import Theorems.hex_3c.hex_5e.Thm_GlobalTheory_PlaceModel_exists_placeModel
import Theorems.hex_d6.hex_25.Thm_GlobalTheory_PlaceModel_mem_of_dual
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_db.hex_70.Thm_GlobalTheory_DualPairCheck_gram_star
import Theorems.hex_2c.hex_eb.Thm_GlobalTheory_DualPairCheck_star_purely_imaginary_eq_neg
import Theorems.hex_ce.hex_5d.Thm_GlobalTheory_DualPairCheck_trace_cA
import Theorems.hex_69.hex_ea.Thm_GlobalTheory_LatFinMod_latO_finite_mod
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_ae.hex_94.Thm_GlobalTheory_LatVac_gram_star
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_LatVac_latO_selfDual_approx_sign
import Theorems.hex_21.hex_4d.Thm_GlobalTheory_WeilUnramifiedCompare_hT_coord
import Theorems.hex_4a.hex_69.Thm_GlobalTheory_WeilUnramifiedCompare_intAf_mul
import Theorems.hex_0b.hex_6f.Thm_GlobalTheory_WeilUnramifiedCompare_mem_hermitianStandardLattice_iff_pairing_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceModel
open GlobalTheory.DualPairCheck (cA_incA gram_star trace_cA star_purely_imaginary_eq_neg)
open GlobalTheory.WeilUnramifiedCompare (mem_hermitianStandardLattice_iff_pairing_integral hT_coord intAf_mul)
variable {D : D7} (S T : HSp D)
variable {S T} {LS : Set (Fin S.rank → D.host.E)} {LT : Set (Fin T.rank → D.host.E)}
  {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F}
namespace GlobalTheory.PlaceModel
theorem _root_.solution : ∀ D : D7, PlaceModelExistsO D := by
  intro D ψ hψ S T e v ε hs hε heq c f₀ hc _ hvac
  have he := hs.1
  have hec := hs.2.1
  have he' : cA D e * cA D e = cA D e := by rw [← map_mul, he]
  have heε : algebraMap (AF D.host.F) (AE D) ε * e = e := by rw [← heq]; linear_combination he + hec
  have heε' : algebraMap (AF D.host.F) (AE D) ε * cA D e = cA D e := by rw [← heq]; linear_combination he' + hec
  have hs' : IsSplitIdem D (cA D e) :=
    ⟨he', by rw [cA_cA, mul_comm, hec], v, ε, hε, by rw [cA_cA, add_comm, heq]⟩
  have hdual := (GlobalTheory.LatVac.latO_selfDual_approx_sign D ψ S T _ _ hψ (isSelfDualC_latFrame S) (isSelfDualC_latFrame T)).1
  have hfin := GlobalTheory.LatFinMod.latO_finite_mod D S T _ _ (isSelfDualC_latFrame S).1.fg (isSelfDualC_latFrame T).1.fg fun w => w = v
  rw [coe_latFrame, coe_latFrame] at hdual hfin
  refine exists_placeModel ψ hec _
    (fun u hu y hy => (hdual u (infPart_half hε heε hu.2)).1 (latO_le_top _ hu.1) y (latO_le_top _ hy.1))
    (mem_of_dual hε hdual he heε heε') (fun y hy h => ?_) (fun k hk => ?_) hc f₀
    (fun u hu => hvac.2 e hs u hu.1 ((isHalf_iff S T).2 hu.2))
    (fun u hu => hvac.2 _ hs' u hu.1 ((isHalf_iff S T).2 hu.2))
  · refine mem_of_dual hε hdual he' heε' (by rwa [cA_cA]) y hy fun u hu => ?_
    rw [cA_cA] at hu
    rw [symplO_skew, AddChar.map_neg_eq_inv, h u hu, inv_one]
  · obtain ⟨R, hR, h⟩ := hfin k hk
    refine ⟨(fun r => e • r) '' R, hR.image _, fun t ht => ?_⟩
    obtain ⟨r, hr, u, hu, htr⟩ := h t ht.1
    refine ⟨_, ⟨r, hr, rfl⟩, e • u, idem_smul_mem hε he heε (latO_le_top _ hu), ?_⟩
    have := (mem_half S T).1 ht.2
    rw [← this, htr, smul_add, smul_comm e k u]
end GlobalTheory.PlaceModel
