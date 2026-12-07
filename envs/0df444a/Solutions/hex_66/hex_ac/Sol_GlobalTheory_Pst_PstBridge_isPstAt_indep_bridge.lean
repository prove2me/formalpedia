-- Prove2me | solution 1 for GlobalTheory.Pst.PstBridge.isPstAt_indep_bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:16:13.015035+00:00
-- url     : https://prove2.me/submissions/80b59bac-805e-4db7-8069-b8200bb039e6

import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Definitions.hex_c8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContMapRepIotaOQ
import Definitions.hex_43.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPotSemistableIndependentOfInducingEmbedding
import Theorems.hex_43.hex_3e.Thm_GlobalTheory_Pst_PstBridge_rank_le_of_conj
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_b8.hex_4a.Thm_GlobalTheory_EtaProduct_exists_conj
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GLp_OneLabel_exists_conj
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5f.hex_06.Thm_GlobalTheory_LFun_IsInertChart_exists_conj
import Theorems.hex_97.hex_82.Thm_GlobalTheory_LFun_IsSplitChart_exists_conj
import Theorems.hex_a1.hex_07.Thm_GlobalTheory_LevSplit_exists_conj
import Theorems.hex_63.hex_46.Thm_GlobalTheory_LocalConjugacy_exists_conj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_19.Thm_GlobalTheory_PstExt_isPst_enlarge
import Theorems.hex_76.hex_21.Thm_GlobalTheory_Pst_BridgeInd_exists_conj
import Theorems.hex_ac.hex_c1.Thm_GlobalTheory_Pst_BridgeInd_repE_conj
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c2.hex_85.Thm_GlobalTheory_UnRep_NormOne_exists_conj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.PendOf
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
noncomputable section
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.PstBridge
open GlobalTheory.Pst GlobalTheory.Pst.BridgeParam Formalism.MainNotions.N Module
namespace GlobalTheory.Pst.PstBridge
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (O O' : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] [CommRing O'] [Algebra ℤ_[l] O'] [TopologicalSpace O'] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (Bw' : LocBridge l E Ω (Dec (F := E) A) O'), GlobalTheory.Pst.Induces Bw → GlobalTheory.Pst.Induces Bw' → ∀ (a : ℕ) (r : ↥(Dec (F := E) A) →* GL (Fin a) (Om l)), Continuous (fun g => ((r g : GL (Fin a) (Om l)) : Matrix (Fin a) (Fin a) (Om l))) → GlobalTheory.Pst.IsPstAt P Bw r → GlobalTheory.Pst.IsPstAt P Bw' r := by
  intro l _ P AI _ E Ω _ _ _ _ _ A O O' _ _ _ _ _ _ Bw Bw' hj hj' a r _ hr
  obtain ⟨L₁, r₁, hm₁, hV₁⟩ := hr
  let L₂ : FinExt l := supExt L₁ Bw'.LL
  have h₁ : L₁.1 ≤ L₂.1 := le_sup_left
  have h₂ : Bw'.LL.1 ≤ L₂.1 := le_sup_right
  let r₂ := mapRep (IntermediateField.inclusion h₁).toRingHom r₁
  have hW := GlobalTheory.PstExt.isPst_enlarge P Bw h₁ r₁ hV₁
  obtain ⟨g, hg, hK⟩ := BridgeInd.exists_conj Bw Bw' hj hj'
  have hρ := BridgeInd.repE_conj Bw Bw' hg L₂ r₂
  refine ⟨L₂, r₂, ⟨h₂, ?_⟩, ?_⟩
  · rw [← hm₁.2]
    ext x i k
    rfl
  · have e1 := rank_le_of_conj P hρ hK
    have hρ' : ∀ (h' : ↥(GK Bw'.Kw)) (h : ↥(GK Bw.Kw)), (h : GQ l) = g⁻¹ * h' * g⁻¹⁻¹ →
        Bw.repE L₂ r₂ h = Bw'.repE L₂ r₂ h' :=
      fun h' h hh => (hρ h h' (by rw [hh]; group)).symm
    have hK' : ∀ x, x ∈ Bw'.Kw.1 ↔ g⁻¹ x ∈ Bw.Kw.1 := fun x => by
      rw [hK, show g (g⁻¹ x) = x from g.apply_symm_apply x]
    have e2 := rank_le_of_conj P hρ' hK'
    unfold IsPst at hW ⊢
    rw [← hW]
    exact le_antisymm e2 e1
end GlobalTheory.Pst.PstBridge
