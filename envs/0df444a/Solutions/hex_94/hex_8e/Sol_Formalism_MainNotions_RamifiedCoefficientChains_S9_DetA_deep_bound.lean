-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA.deep_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:19:55.915263+00:00
-- url     : https://prove2.me/submissions/dfb56c0c-81d8-40a9-8ee1-d2d42f119a16

import Mathlib
import Definitions.hex_11.hex_e1.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerUnitAndQFactor
import Definitions.hex_1e.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_GCoordProp
import Definitions.hex_29.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsInLetterOfEvenIndex
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_35.hex_ba.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_multV_of_not_jump
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD Formalism.MainNotions.RamifiedCoefficientChains.S9.DetD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.ShB Formalism.MainNotions.RamifiedCoefficientChains.S9.DetS TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA
theorem _root_.solution (T : LocLat G Qp LL O) (τ : K →ₐ[Qp] LL) (bi S η : ℕ) (hηb : η < bi)
    (hwin : JumpsInV PD T.ρ τ (Set.Icc (-((bi + S : ℕ) : ℤ)) (-(bi : ℤ)) ∪ Set.Icc (-(η : ℤ)) η))
    (hnn : ∀ a, 0 ≤ multV PD T.ρ τ a)
    (hsum : ∑ a ∈ Finset.Icc (-((bi + S : ℕ) : ℤ)) (η : ℤ), multV PD T.ρ τ a = (finrank LL T.V : ℤ)) :
    ((bi + S : ℕ) : ℤ) * finrank LL T.V + ∑ a ∈ Finset.Icc (-((bi + S : ℕ) : ℤ)) (η : ℤ), a * multV PD T.ρ τ a
      - Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut.lowSum (PD := PD) T τ (bi + S) η ≤ (finrank LL T.V : ℤ) * S := by
  set h := ((bi + S : ℕ) : ℤ) with hh
  have hsplit : Finset.Icc (-h) (η : ℤ) = Finset.Icc (-h) (-(η : ℤ) - 1) ∪ Finset.Icc (-(η : ℤ)) η := by
    ext a; simp only [Finset.mem_union, Finset.mem_Icc]; push_cast [hh] at *; omega
  have hdisj : Disjoint (Finset.Icc (-h) (-(η : ℤ) - 1)) (Finset.Icc (-(η : ℤ)) η) := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_Icc] at ha hb; omega
  have e1 : h * finrank LL T.V + ∑ a ∈ Finset.Icc (-h) (η : ℤ), a * multV PD T.ρ τ a =
      ∑ a ∈ Finset.Icc (-h) (η : ℤ), multV PD T.ρ τ a * (h + a) := by
    rw [← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [e1, hsplit, Finset.sum_union hdisj]
  unfold Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut.lowSum
  rw [← hh, add_sub_cancel_right]
  have hle : ∀ a ∈ Finset.Icc (-h) (-(η : ℤ) - 1), multV PD T.ρ τ a * (h + a) ≤ (S : ℤ) * multV PD T.ρ τ a := by
    intro a ha
    simp only [Finset.mem_Icc] at ha
    by_cases hj : IsJumpV PD T.ρ τ a
    · have := hwin a hj
      simp only [Set.mem_union, Set.mem_Icc] at this
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : h + a ≤ S := by rw [hh]; push_cast; omega
        nlinarith [hnn a]
      · omega
    · rw [Formalism.MainNotions.N.Pv.LocalLengthBound.rk_multV_of_not_jump PD T.ρ τ a hj]; simp
  calc ∑ a ∈ Finset.Icc (-h) (-(η : ℤ) - 1), multV PD T.ρ τ a * (h + a)
      ≤ ∑ a ∈ Finset.Icc (-h) (-(η : ℤ) - 1), (S : ℤ) * multV PD T.ρ τ a := Finset.sum_le_sum hle
    _ = (S : ℤ) * ∑ a ∈ Finset.Icc (-h) (-(η : ℤ) - 1), multV PD T.ρ τ a := by rw [Finset.mul_sum]
    _ ≤ (S : ℤ) * ∑ a ∈ Finset.Icc (-h) (η : ℤ), multV PD T.ρ τ a := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [hsplit, Finset.sum_union hdisj]
        have : 0 ≤ ∑ a ∈ Finset.Icc (-(η : ℤ)) η, multV PD T.ρ τ a := Finset.sum_nonneg fun a _ => hnn a
        linarith
    _ = (finrank LL T.V : ℤ) * S := by rw [hsum, mul_comm]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DetA
