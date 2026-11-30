-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.Pack.proj_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:37:47.298291+00:00
-- url     : https://prove2.me/submissions/63cb91c8-35cd-4529-ae54-7e6b13750d5e

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_46.hex_a7.Thm_Formalism_MainNotions_LatticeVariant_rTensor_lTensor_comm
import Theorems.hex_80.hex_ca.Thm_Formalism_MainNotions_LatticeVariant_chain
import Theorems.hex_34.hex_ec.Thm_Formalism_MainNotions_LatticeVariant_det_mxOf_lTensor
import Theorems.hex_e9.hex_c9.Thm_Formalism_MainNotions_LatticeVariant_det_mxOf_op
import Theorems.hex_d8.hex_a6.Thm_Formalism_MainNotions_LatticeVariant_Pack_crd_ops
import Theorems.hex_41.hex_9b.Thm_Formalism_MainNotions_LatticeVariant_Pack_rTensor_ops
import Theorems.hex_96.hex_41.Thm_Formalism_MainNotions_LatticeVariant_Pack_intQ_of
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
open scoped TensorProduct
open Classical
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
  {i : X.Tw} {j : ℕ} {b : Bool} (p : Pack Y i j b)
variable {n : ℕ} (β : Module.Basis (Fin n) (X.O i) p.B)
variable (es : Fin n ≃ ↥p.S)
namespace Formalism.MainNotions.LatticeVariant
namespace Pack
theorem _root_.solution (hF : FrobEx N) (h12 : AugmentationCompatibility Y) (hi : X.NonzeroIndexPlace i) (hj : j ∈ Finset.Icc 1 D.R.m) (M : ℕ) (Q'' Q : Finset (PlE D.host)) (hs : Q'' ⊆ Q)
    (hQ : AdmQ Y i Q M) (hQ'' : ConjCl Q'') (hl : ∀ a ∈ p.S, Disjoint Q (Y.lev i j b a)) :
    AdmQ Y i Q'' M ∧ ∃ ops : List (Op N), 2 * ops.length = (Q \ Q'').card ∧
      (∀ o ∈ ops, o.1 ∈ Q \ Q'' ∧ (o.2.1 = 1 ∨ o.2.1 = -1) ∧ IsFrob (N.plOm.1 o.1) (normV o.1) o.2.2) ∧
      projA i hs M (p.f β es Q M) =
        (ops.map fun o => (p.Pm β (LamO X i Q'' M) o.1 (grp i Q'' M (gam Y i Q'' M o))).det).prod *
          p.f β es Q'' M := by
  obtain ⟨hA'', ops, hlen, hops, hch⟩ := chain hF h12 i hi M j hj b Q'' Q hs hQ hQ''
  refine ⟨hA'', ops, hlen, hops, ?_⟩
  have hl'' : ∀ a ∈ p.S, Disjoint Q'' (Y.lev i j b a) := fun a ha => Disjoint.mono_left hs (hl a ha)
  have hI := p.intQ_of Q M hQ hl
  have hI'' := p.intQ_of Q'' M hA'' hl''
  have hsp : ∀ o ∈ ops, IsSplitPl D.host o.1 ∧ o.1 ∉ X.S0 i := by
    intro o ho
    have h1 := (Finset.mem_sdiff.1 (hops o ho).1).1
    exact ⟨hQ.1 _ h1, fun h2 => (Finset.disjoint_left.1 hQ.2.1) h1 h2⟩
  rw [Pack.f, if_pos hI, Pack.f, if_pos hI'',
    ← det_mxOf_lTensor β (projA i hs M) (fun a' => hI (es a') (es a').2)]
  have hw : ∀ a ∈ p.S, (projA i hs M).toLinearMap.lTensor (Y.Fm i j b) (p.w Q M a) =
      (ops.map fun o => PqTw Y i j b Q'' M o.1 (gam Y i Q'' M o)).prod (p.w Q'' M a) := by
    intro a ha
    unfold Pack.w
    rw [map_smul, rTensor_lTensor_comm, hch a (hl a ha), map_smul]
    congr 1
    exact p.rTensor_ops Q'' M ops hsp _
  have hfun : (fun a' : Fin n => (projA i hs M).toLinearMap.lTensor (Y.Fm i j b) (p.w Q M (es a'))) =
      fun a' => (ops.map fun o => PqTw Y i j b Q'' M o.1 (gam Y i Q'' M o)).prod (p.w Q'' M (es a')) :=
    funext fun a' => hw (es a') (es a').2
  rw [hfun, det_mxOf_op β _ _ (fun a' => (p.crd_ops β Q'' M ops hsp (hI'' (es a') (es a').2)).2)]
  congr 1
  rw [← Matrix.coe_detMonoidHom, map_list_prod, List.map_map]
  rfl
end Pack
end Formalism.MainNotions.LatticeVariant
