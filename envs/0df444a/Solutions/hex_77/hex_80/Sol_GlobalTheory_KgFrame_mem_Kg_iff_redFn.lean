-- Prove2me | solution 1 for GlobalTheory.KgFrame.mem_Kg_iff_redFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:40:29.525794+00:00
-- url     : https://prove2.me/submissions/78bf6ef8-fc39-4e62-aa0c-38aedf2d3686

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_1f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubOneIffEntries
import Theorems.hex_2e.hex_c5.Thm_GlobalTheory_KgFrame_entries_iff_red
import Theorems.hex_54.hex_e2.Thm_GlobalTheory_KgFrame_sub_one_iff_entries
import Theorems.hex_34.hex_54.Thm_GlobalTheory_KgFrame_Lf_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_13.hex_74.Thm_Formalism_L2_DIV_stabilizer_eq_stabilizer_lattice
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KgFrame
open Formalism.L2.DIV Formalism.L2.Herm Formalism.UG
open scoped TensorProduct Matrix
set_option maxHeartbeats 2000000
namespace GlobalTheory.KgFrame
theorem _root_.solution : ∀ (D : D7) (β : GL (Fin (Yc D 0).rank) (EAf D)) (x : (Formalism.L2.SG.InstExistsPf.instOf D).Gf) (g : ℕ),
    IsFrame β (Formalism.L2.Herm.crdLat (Yc D 0) (Yc D 0).L0) → x ∈ (Formalism.L2.SG.InstExistsPf.instOf D).Kset → 1 ≤ g →
    (Ideal.span {(g : 𝓞 D.host.E)}).IsRadical →
    (x ∈ (Formalism.L2.SG.InstExistsPf.instOf D).Kg g ↔
      ∀ PP : Formalism.L2.DIV.Pl D.host.E, (g : 𝓞 D.host.E) ∈ PP.asIdeal → Formalism.L2.DIV.redFn β PP x.1 = 1) := by
  intro D β x g hβ hx hg hr
  have hLf := Lf_eq D
  have hSt : x.1 ∈ St β := by
    rw [stabilizer_eq_stabilizer_lattice _ _ _ _ β hβ, ← hLf]
    exact hx
  obtain ⟨y, hy⟩ := hSt
  have hred : ∀ PP : Pl D.host.E, redFn β PP x.1 = bc (resS D.host.F PP) y := fun PP => by
    rw [← hy, redFn_frGL]

  have key := (sub_one_iff_entries _ β hβ g y).trans (entries_iff_red g hg hr y)
  have hfm : (Formalism.L2.SG.InstExistsPf.instOf D).fmat x = (frGL β y).val := by
    show x.1.val = _
    rw [← hy]
  have hv1 := fun v => SetLike.ext_iff.1 hLf v
  constructor
  · intro hk PP hP
    refine (hred PP).trans (key.1 (fun v hv => ?_) PP hP)
    obtain ⟨z, hz, e⟩ := hk.2 v ((hv1 v).2 hv)
    refine ⟨z, (hv1 z).1 hz, ?_⟩
    rw [← hfm]
    exact e
  · intro h
    refine ⟨hx, fun v hv => ?_⟩
    obtain ⟨z, hz, e⟩ := key.2 (fun PP hP => (hred PP).symm.trans (h PP hP)) v ((hv1 v).1 hv)
    refine ⟨z, (hv1 z).2 hz, ?_⟩
    rw [hfm]
    exact e
end GlobalTheory.KgFrame
