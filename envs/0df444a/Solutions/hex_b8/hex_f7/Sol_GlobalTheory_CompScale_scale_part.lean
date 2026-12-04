-- Prove2me | solution 1 for GlobalTheory.CompScale.scale_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:08:43.732183+00:00
-- url     : https://prove2.me/submissions/fbd16a69-ce11-4f86-acd3-c6f694fb972f

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_db.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrbitLatticesInfFrameSpanEq
import Definitions.hex_c3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotallyPositiveOrthogonalOfTwoFlagExtendedSpacesStatement
import Definitions.hex_7a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalDecompositionLocalNondegenerateStatement
import Definitions.hex_c7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletionLatticeInfOrthEqOrthPartStatement
import Definitions.hex_2b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNatSmulMemOfMemSpan
import Definitions.hex_9f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasedFlagPairLatticeContainment
import Theorems.hex_4a.hex_00.Thm_GlobalTheory_CompScale_range_mul
import Theorems.hex_ee.hex_98.Thm_GlobalTheory_CompScale_exists_nat_mul_fin
import Theorems.hex_be.hex_43.Thm_P2M_GlobalTheory_CompScale_iota_mem_O__a7cc28993a5e
import Theorems.hex_a0.hex_82.Thm_GlobalTheory_CompScale_cj_mem
import Theorems.hex_a7.hex_cc.Thm_GlobalTheory_CompScale_complement_unitary_preserves_form
import Theorems.hex_86.hex_84.Thm_GlobalTheory_CompScale_localForm_add_left
import Theorems.hex_11.hex_db.Thm_GlobalTheory_CompScale_localForm_smul_left
import Theorems.hex_48.hex_2d.Thm_GlobalTheory_CompScale_localForm_zero_left
import Theorems.hex_a7.hex_ce.Thm_P2M_GlobalTheory_CompScale_localForm_smul_right__d300a25e1420
import Theorems.hex_11.hex_de.Thm_P2M_GlobalTheory_CompScale_localForm_add_right__77712a44bfe1
import Theorems.hex_f1.hex_f4.Thm_P2M_GlobalTheory_CompScale_localForm_zero_right__3c3e10f2bffb
import Theorems.hex_8d.hex_e4.Thm_GlobalTheory_CompScale_mem_int_of_loc
import Theorems.hex_67.hex_f0.Thm_GlobalTheory_CompScale_range_add
import Theorems.hex_7c.hex_30.Thm_GlobalTheory_CompScale_star_mem
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_92.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_add
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_8c.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_add
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_14.hex_47.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_add
import Theorems.hex_ef.hex_d5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_add
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_94.hex_e5.Thm_GlobalTheory_HL_StrongApprox_cj_mem
import Theorems.hex_0f.hex_7d.Thm_GlobalTheory_UnramOrder_cj_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompScale
variable {D : D7}
namespace GlobalTheory.CompScale
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS), Based Z FP (Tu D u) (Tu D u') F F' → (∀ p, (FP p).RelG (LocNG.theta (Z.M p))) → ∀ Λ₀ : LV D, Submodule.IsLattice D.host.E Λ₀ → ∃ d : ℕ, 0 < d ∧ ∀ Λ : LV D, Submodule.IsLattice D.host.E Λ → (∀ p, ∃ h ∈ (FP p).UW0, LocNG.img h (lattice₂ D Z.M p Λ₀) = lattice₂ D Z.M p Λ) → ∀ x ∈ Λ, ∀ y ∈ Λ, (d : D.host.E) * (VS D).hT x y ∈ Set.range (algebraMap (𝓞 D.host.E) D.host.E) := by
  intro D X Y u u' F F' w _ _ Z FP _ _ Λ₀ h0
  obtain ⟨S, hSfin, hSspan⟩ := Submodule.fg_def.1 h0.fg
  haveI : Fintype S := hSfin.fintype
  obtain ⟨d, hd0, hd⟩ := exists_nat_mul_fin (D := D) (fun ij : S × S => (VS D).hT ij.1 ij.2)
  have hzero : (0 : D.host.E) ∈ Set.range (algebraMap (𝓞 D.host.E) D.host.E) := ⟨0, map_zero _⟩

  have hint1 : ∀ a ∈ S, ∀ b ∈ Λ₀, (d : D.host.E) * (VS D).hT a b ∈ Set.range (algebraMap (𝓞 D.host.E) D.host.E) := by
    intro a ha b hb
    rw [← hSspan] at hb
    induction hb using Submodule.span_induction with
    | mem b hb => exact hd (⟨a, ha⟩, ⟨b, hb⟩)
    | zero => rw [map_zero, mul_zero]; exact hzero
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact range_add hx hy
    | smul o x _ hx =>
      rw [← algebraMap_smul D.host.E o x, map_smul, smul_eq_mul, mul_left_comm]
      exact range_mul ⟨o, rfl⟩ hx
  have hint0 : ∀ a ∈ Λ₀, ∀ b ∈ Λ₀, (d : D.host.E) * (VS D).hT a b ∈ Set.range (algebraMap (𝓞 D.host.E) D.host.E) := by
    intro a ha b hb
    rw [← hSspan] at ha
    induction ha using Submodule.span_induction with
    | mem a ha => exact hint1 a ha b hb
    | zero => rw [map_zero, LinearMap.zero_apply, mul_zero]; exact hzero
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, mul_add]; exact range_add hx hy
    | smul o x _ hx =>
      rw [← algebraMap_smul D.host.E o x, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, mul_left_comm]
      exact range_mul (star_mem o) hx
  refine ⟨d, hd0, fun Λ _ hloc x hx y hy => mem_int_of_loc Z _ fun p => ?_⟩
  obtain ⟨h, hh, himg⟩ := hloc p
  have hun := complement_unitary_preserves_form (FP p) hh
  have hxp : baseChange₂ D p x ∈ LocNG.img h (lattice₂ D Z.M p Λ₀) := by rw [himg]; exact Submodule.subset_span ⟨x, hx, rfl⟩
  have hyp : baseChange₂ D p y ∈ LocNG.img h (lattice₂ D Z.M p Λ₀) := by rw [himg]; exact Submodule.subset_span ⟨y, hy, rfl⟩
  obtain ⟨x₀, hx₀, hxe⟩ := Submodule.mem_map.1 hxp
  obtain ⟨y₀, hy₀, hye⟩ := Submodule.mem_map.1 hyp
  have hform : ∀ a b, LocFacts₂ Z.M p (baseChange₂ D p a) (baseChange₂ D p b) = (D.s.atP p).ιE ((VS D).hT b a) :=
    fun a b => baseChangeAt_form Z.M p (Z.hcj p) a b
  have e : (D.s.atP p).ιE ((d : D.host.E) * (VS D).hT x y) = (d : (D.s.atP p).Ep) * LocFacts₂ Z.M p y₀ x₀ := by
    rw [map_mul, map_natCast, ← hform, ← hye, ← hxe]
    exact congrArg _ (hun y₀ x₀)
  rw [e]

  have hloc0 : ∀ a ∈ lattice₂ D Z.M p Λ₀, ∀ b ∈ lattice₂ D Z.M p Λ₀, (d : (D.s.atP p).Ep) * LocFacts₂ Z.M p a b ∈ (Z.M p).L.O := by
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨a, ha, rfl⟩ := ha
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨b, hb, rfl⟩ := hb
        rw [hform, ← map_natCast (D.s.atP p).ιE, ← map_mul]
        exact iota_mem_O' Z p (hint0 b hb a ha)
      | zero => rw [localForm_zero_right₂, mul_zero]; exact (Z.M p).L.O.zero_mem
      | add x y _ _ hx hy => rw [localForm_add_right₂, mul_add]; exact (Z.M p).L.O.add_mem hx hy
      | smul o x _ hx =>
        rw [Subring.smul_def, localForm_smul_right₂, mul_left_comm]
        exact (Z.M p).L.O.mul_mem (cj_mem Z p o.2) hx
    | zero => rw [localForm_zero_left, mul_zero]; exact (Z.M p).L.O.zero_mem
    | add x y _ _ hx hy => rw [localForm_add_left, mul_add]; exact (Z.M p).L.O.add_mem hx hy
    | smul o x _ hx =>
      rw [Subring.smul_def, localForm_smul_left, mul_left_comm]
      exact (Z.M p).L.O.mul_mem o.2 hx
  exact hloc0 y₀ hy₀ x₀ hx₀
end GlobalTheory.CompScale
