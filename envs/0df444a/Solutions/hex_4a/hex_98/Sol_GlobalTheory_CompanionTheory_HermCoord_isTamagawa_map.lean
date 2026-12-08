-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HermCoord.isTamagawa_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:26:28.485255+00:00
-- url     : https://prove2.me/submissions/e6f65469-ff47-4b41-a6fc-2331c739d966

import Mathlib
import Definitions.hex_72.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBlockNFZeroOne
import Definitions.hex_42.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfMulUnimodular
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsWeilFormulas
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_7a.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_33.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesTracePairing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_93.Thm_Formalism_IndefR_Eqv_G5_af_facts
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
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
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HermCoord
variable {D : D7} {r : ℕ}
namespace GlobalTheory.CompanionTheory.HermCoord
theorem _root_.solution {lam : Measure (hermA D r)} {𝓖 : Set (hermA D r)} (h : IsCovolOneH lam 𝓖) {n : ℕ}
    (c : (Fin n → AF D.host.F) ≃ₜ+ hermA D r)
    (h1 : ∀ w : Fin n → D.host.F, (c fun i => algebraMap D.host.F (AF D.host.F) (w i)).1 ∈ ratMx D r r)
    (h2 : ∀ b : hermA D r, b.1 ∈ ratMx D r r →
      ∃ w : Fin n → D.host.F, c.symm b = fun i => algebraMap D.host.F (AF D.host.F) (w i)) :
    GlobalTheory.SWLit.IsTamagawa D.host.F (Fin n) (lam.map c.symm) := by
  obtain ⟨t2, -, t3⟩ := Formalism.IndefR.Eqv.G5.af_facts D.host.F
  obtain ⟨i1, i2, i3, i4, -, -⟩ := lattice_Mx D r r
  haveI : IsTopologicalAddGroup (Mx D r r) := i1
  haveI : SecondCountableTopology (Mx D r r) := i3
  haveI : BorelSpace (Mx D r r) := ⟨rfl⟩
  haveI : BorelSpace (AF D.host.F) := ⟨rfl⟩
  haveI : BorelSpace (Fin n → AF D.host.F) := Pi.borelSpace
  haveI : BorelSpace (hermA D r) := Subtype.borelSpace _
  obtain ⟨hH, hF, hm⟩ := h
  haveI := hH
  have hc : Measurable c := c.continuous.measurable
  have hcs : Measurable c.symm := c.symm.continuous.measurable
  let me : hermA D r ≃ᵐ (Fin n → AF D.host.F) := c.symm.toHomeomorph.toMeasurableEquiv
  refine ⟨ContinuousAddEquiv.isAddHaarMeasure_map lam c.symm, c.symm '' 𝓖, ?_, ?_⟩
  · have e1 : lam.map c.symm (c.symm '' 𝓖) = lam (me ⁻¹' (c.symm '' 𝓖)) := me.map_apply _
    rw [e1, show me ⁻¹' (c.symm '' 𝓖) = 𝓖 from Set.preimage_image_eq _ c.symm.injective, hm]
  · let f : hermA D r ≃ (Fin n → AF D.host.F) := c.symm.toEquiv
    have hq : Measure.QuasiMeasurePreserving f.symm (lam.map c.symm) lam := by
      refine ⟨hc, ?_⟩
      have : (lam.map c.symm).map f.symm = lam := by
        show (lam.map c.symm).map c = lam
        rw [Measure.map_map hc hcs]
        have : (c ∘ c.symm) = id := funext fun x => c.apply_symm_apply x
        rw [this, Measure.map_id]
      rw [this]
    let eq : (AddMonoidHom.compLeft (algebraMap D.host.F (AF D.host.F)).toAddMonoidHom (Fin n)).range ≃
        ratHerm D r :=
      { toFun := fun g => ⟨c g.1, by
          obtain ⟨w, hw⟩ := g.2
          rw [← hw]
          exact h1 w⟩
        invFun := fun b => ⟨c.symm b.1, by
          obtain ⟨w, hw⟩ := h2 b.1 b.2
          exact ⟨w, hw.symm⟩⟩
        left_inv := fun g => Subtype.ext (c.symm_apply_apply g.1)
        right_inv := fun b => Subtype.ext (c.apply_symm_apply b.1) }
    refine hF.image_of_equiv f hq eq fun g x => ?_
    show c.symm (c g.1 + x) = g.1 + c.symm x
    exact (c.symm.toAddEquiv.map_add (c g.1) x).trans (congrArg (· + c.symm x) (c.symm_apply_apply g.1))
end GlobalTheory.CompanionTheory.HermCoord
