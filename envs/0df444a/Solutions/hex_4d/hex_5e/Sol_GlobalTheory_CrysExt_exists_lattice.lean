-- Prove2me | solution 1 for GlobalTheory.CrysExt.exists_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:45:58.782358+00:00
-- url     : https://prove2.me/submissions/71869026-05f5-4754-8549-01f7d8263c05

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineExtensions
import Definitions.hex_af.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_JumpMultiplicityDual
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataDeRhamAdmissible
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_9f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineIffMemH1f
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_92.hex_dc.Thm_GlobalTheory_Cyc_isOpen_of_fg_of_span_eq_top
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


attribute [local simp] GlobalTheory.CrysExt.incl_tmul

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrysExt
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.N TensorProduct Module GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions
variable {G LL O V : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Field LL] [TopologicalSpace LL]
  [IsTopologicalRing LL] [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Algebra O LL] [IsFractionRing O LL]
  [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] [FiniteDimensional LL V]
  [TopologicalSpace V] [IsModuleTopology LL V]
namespace GlobalTheory.CrysExt
theorem _root_.solution (hO : IsOpen (Set.range (algebraMap O LL))) (ρ : Representation LL G V)
    (hρ : ∀ x, Continuous fun g => ρ g x) : Nonempty (Lattice (O := O) ρ) := by
  classical
  haveI : ContinuousSMul LL V := IsModuleTopology.toContinuousSMul LL V
  let b := Module.finBasis LL V
  let M : Submodule O V := Submodule.span O (Set.range b)
  have hMfg : M.FG := Submodule.fg_span (Set.finite_range b)
  have hMsp : Submodule.span LL (M : Set V) = ⊤ := by
    rw [Submodule.span_span_of_tower, b.span_eq]
  have hM : IsOpen (M : Set V) := GlobalTheory.Cyc.isOpen_of_fg_of_span_eq_top hO M hMfg hMsp
  let S : Set V := ⋃ i, Set.range fun g => ρ g (b i)
  have hS : IsCompact S := isCompact_iUnion fun i => isCompact_range (hρ _)
  let U : nonZeroDivisors O → Set V := fun a => {x | (a : O) • x ∈ M}
  have hU : ∀ a, IsOpen (U a) := fun a => by
    have : Continuous fun x : V => (a : O) • x := by
      simpa only [algebraMap_smul] using continuous_const_smul (T := V) (algebraMap O LL a)
    exact hM.preimage this
  have hcov : S ⊆ ⋃ a, U a := by
    intro x _
    obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) (fun i => b.repr x i)
    refine Set.mem_iUnion.2 ⟨a, ?_⟩
    change (a : O) • x ∈ M
    rw [← b.sum_repr x, Finset.smul_sum]
    refine M.sum_mem fun i _ => ?_
    obtain ⟨y, hy⟩ := ha i
    rw [← smul_assoc, ← hy, algebraMap_smul]
    exact M.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hdir : Directed (· ⊆ ·) U := fun a a' => ⟨a * a', fun x hx => by
    change ((a : O) * a') • x ∈ M
    rw [mul_comm, mul_smul]; exact M.smul_mem _ hx, fun x hx => by
    change ((a : O) * a') • x ∈ M
    rw [mul_smul]; exact M.smul_mem _ hx⟩
  obtain ⟨a, ha⟩ := hS.elim_directed_cover U hU hcov hdir
  have ha0 : algebraMap O LL a ≠ 0 :=
    fun h => nonZeroDivisors.coe_ne_zero a (IsFractionRing.injective O LL (by simpa using h))
  let T : Submodule O V := Submodule.span O S
  have hle : T ≤ M.map (((algebraMap O LL a)⁻¹ • LinearMap.id : V →ₗ[LL] V).restrictScalars O) := by
    refine Submodule.span_le.2 fun x hx => ⟨(a : O) • x, ha hx, ?_⟩
    change (algebraMap O LL a)⁻¹ • ((a : O) • x) = x
    rw [← algebraMap_smul LL (a : O) x, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  have hfg : T.FG := (hMfg.map _).of_le hle
  haveI : Module.Finite O T := Module.Finite.iff_fg.2 hfg
  haveI : Module.IsTorsionFree O V := Module.IsTorsionFree.trans_faithfulSMul O LL V
  refine ⟨{ T := T, stable := fun g x hx => ?_, fg := hfg, free := inferInstance, span := ?_ }⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, h, rfl⟩ := Set.mem_iUnion.1 hx
      exact Submodule.subset_span (Set.mem_iUnion.2 ⟨i, g * h, by simp⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
    | smul c x _ hx => rw [LinearMap.map_smul_of_tower]; exact T.smul_mem c hx
  · rw [Submodule.span_span_of_tower, eq_top_iff, ← b.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact Set.mem_iUnion.2 ⟨i, 1, by simp⟩
end GlobalTheory.CrysExt
