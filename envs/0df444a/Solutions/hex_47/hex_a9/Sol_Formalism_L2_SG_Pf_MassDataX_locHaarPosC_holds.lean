-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.locHaarPosC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:53:45.842064+00:00
-- url     : https://prove2.me/submissions/6f12c39b-6154-4df1-9fa7-5abd59435645

import Definitions.hex_9c.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataPos
import Definitions.hex_c8.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRed
import Definitions.hex_d1.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLeaves
import Definitions.hex_5b.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_UnitaryGroupSecondCountableT2
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_70.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepSize
import Definitions.hex_c1.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxTop
import Definitions.hex_6c.hex_80.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXHaarPos
import Theorems.hex_e2.hex_e3.Thm_Formalism_L2_SG_Pf_MassDataX_haar_toReal_pos
import Theorems.hex_1e.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_MassDataX_haar_toReal_pos__af6fb76df680
import Theorems.hex_f6.hex_59.Thm_Formalism_L2_SG_Pf_MassDataX_kg_sub_kv
import Theorems.hex_2c.hex_54.Thm_Formalism_L2_SG_Pf_MassDataX_kg_sub_kpp
import Theorems.hex_8f.hex_8d.Thm_Formalism_L2_SG_Pf_MassDataX_kpp_sub_kv
import Theorems.hex_12.hex_02.Thm_Formalism_L2_SG_Pf_MassDataX_kg_sub_knat
import Theorems.hex_47.hex_a3.Thm_Formalism_L2_SG_Pf_MassDataX_knat_sub_kv
import Theorems.hex_ef.hex_e0.Thm_Formalism_L2_SG_Pf_MassDataX_level_compression_chain
import Theorems.hex_0b.hex_ec.Thm_Formalism_L2_SG_Pf_MassDataX_conjugated_level_open_one_mem
import Theorems.hex_18.hex_d3.Thm_Formalism_L2_SG_Pf_MassDataX_closed_SNH_X
import Theorems.hex_12.hex_08.Thm_Formalism_L2_SG_Pf_MassDataX_sv_pos
import Theorems.hex_61.hex_67.Thm_Formalism_L2_SG_Pf_MassDataX_gv_pos
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_ef.hex_33.Thm_Formalism_L2_SG_Pf_MassDataX_kCompactOpen_holds
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
open Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.MassDataConc Formalism.L2.SG.Pf.MassDataPos
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf)
  (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
  (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ)
  {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (T : Formalism.FourierDecayAlt.PB.Terms τ Rw I H H₁) (sd C Th : ℝ)
  {F0 : FlagG (VS D) D.R.rS ((Lat.Tu D u : ℕ) : D.host.E)} {what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V)}
  (vR : Formalism.L2.SG.TermDef.Term D u u' F0 what₂ → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' F0 what₂)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution : LocHaarPosC X hb hK FdN FdN' u u' X0 ψ T sd C Th vR Q M δ i0 i0' νq := by
  have : FiniteDimensional X.B.I.F X.B.I.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  have hKc := kCompactOpen_holds X
  have hKcs : ∀ w : D.what₂.Word, IsCompact (Subtype.val ⁻¹' (MassDataMassesW.KX X : Set (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HA (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) :
      Set (Formalism.L2.SG.Sub.Ssub (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X w))) := fun w =>
    (closed_SNH_X X w).1.isClosedEmbedding_subtypeVal.isCompact_preimage hKc.1
  have hKcn : ∀ w : D.what₂.Word, IsCompact (Subtype.val ⁻¹' (MassDataMassesW.KX X : Set (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HA (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) :
      Set (Formalism.L2.SG.Sub.Nsub (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X w))) := fun w =>
    (closed_SNH_X X w).2.1.isClosedEmbedding_subtypeVal.isCompact_preimage hKc.1
  have hKch : ∀ w : D.what₂.Word, IsCompact (Subtype.val ⁻¹' (MassDataMassesW.KX X : Set (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HA (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) :
      Set (Formalism.L2.SG.Sub.Hsub (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X w))) := fun w =>
    (closed_SNH_X X w).2.2.isClosedEmbedding_subtypeVal.isCompact_preimage hKc.1
  have h1K : (1 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HA (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af X.B.I.F) X.B.I.cm.sig X.B.I.J) ∈ (MassDataMassesW.KX X : Set (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HA (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) :=
    (MassDataMassesW.KX X).one_mem
  refine ⟨fun p => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gv_pos X p (kg_sub_kv X p) subset_rfl
  · exact gv_pos X p (kg_sub_knat X p u) (knat_sub_kv X p u)
  · exact gv_pos X p (kg_sub_kpp X hb p) (kpp_sub_kv X hb p)
  · exact sv_pos X u p (kg_sub_kv X p) subset_rfl
  · exact sv_pos X u' p (kg_sub_kv X p) subset_rfl
  · exact sv_pos X u p (level_compression_chain X hb p u).1 (level_compression_chain X hb p u).2
  · exact sv_pos X u' p (level_compression_chain X hb p u').1 (level_compression_chain X hb p u').2
  · haveI := X.measG_norm.2.2.1
    exact haar_toReal_pos _ hKc.2 ⟨1, h1K⟩ subset_rfl subset_rfl hKc.1
  · haveI := (X.measW_norm u).2.2.2.2.2.2.1
    exact haar_toReal_pos _ (hKc.2.preimage continuous_subtype_val) ⟨1, h1K⟩ subset_rfl subset_rfl (hKcs u)
  · haveI := (X.measW_norm u').2.2.2.2.2.2.1
    exact haar_toReal_pos _ (hKc.2.preimage continuous_subtype_val) ⟨1, h1K⟩ subset_rfl subset_rfl (hKcs u')
  · exact haar_toReal_pos' _ (X.measW_norm u).2.2.1 (hKc.2.preimage continuous_subtype_val) ⟨1, h1K⟩ subset_rfl subset_rfl (hKch u)
  · exact haar_toReal_pos' _ (X.measW_norm u').2.2.1 (hKc.2.preimage continuous_subtype_val) ⟨1, h1K⟩ subset_rfl subset_rfl (hKch u')
  · obtain ⟨ho, h1, hs⟩ := conjugated_level_open_one_mem X hb hK u
    exact haar_toReal_pos' _ (X.measW_norm u).2.2.1 (ho.preimage continuous_subtype_val) ⟨1, h1⟩ subset_rfl (Set.preimage_mono hs) (hKch u)
  · obtain ⟨ho, h1, hs⟩ := conjugated_level_open_one_mem X hb hK u'
    exact haar_toReal_pos' _ (X.measW_norm u').2.2.1 (ho.preimage continuous_subtype_val) ⟨1, h1⟩ subset_rfl (Set.preimage_mono hs) (hKch u')
  · exact haar_toReal_pos' _ (X.measW_norm u).2.2.2.2.2.1 (hKc.2.preimage continuous_subtype_val) ⟨1, h1K⟩ subset_rfl subset_rfl (hKcn u)
  · exact haar_toReal_pos' _ (X.measW_norm u').2.2.2.2.2.1 (hKc.2.preimage continuous_subtype_val) ⟨1, h1K⟩ subset_rfl subset_rfl (hKcn u')
end Formalism.L2.SG.Pf.MassDataX
