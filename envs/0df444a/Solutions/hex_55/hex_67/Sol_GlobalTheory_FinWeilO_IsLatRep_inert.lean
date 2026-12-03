-- Prove2me | solution 1 for GlobalTheory.FinWeilO.IsLatRep.inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:44:52.059466+00:00
-- url     : https://prove2.me/submissions/3dd64db0-256f-4505-bee6-3cedac3c6b0d

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfFinite
import Definitions.hex_fa.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGoodIndexNormalizationNegativeInert
import Definitions.hex_94.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanHeisenbergTranslatesOfLatticeVacuaEqTopStatement
import Definitions.hex_1e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationOfLatticeVacuaStatement
import Definitions.hex_5a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormNormalizedHeisenbergIntertwinerStatement
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormNormalizedHeisenbergIntertwinerEqStatement
import Definitions.hex_66.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerFixesOfLocalVacuumStatement
import Definitions.hex_7c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlacesSelectingAdelicIdempotentStatement
import Definitions.hex_6e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeCharStatement
import Definitions.hex_fe.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGeneratedStatement
import Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevelStatement
import Definitions.hex_26.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyUnitaryPairKeepsCompletedLatticeStatement
import Definitions.hex_6f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeisenbergInvariantMeanSquareFormStatement
import Definitions.hex_06.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimeNotDvdRelIndexSplitPlaceStatement
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormUnitaryPairActionStatement
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_FinWeilO_IsLatRep_fix_vac
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_c6.hex_b3.Thm_GlobalTheory_FinWeilO_cA_algebraMap
import Theorems.hex_1d.hex_9e.Thm_GlobalTheory_FinWeilO_coe_mulF
import Theorems.hex_58.hex_74.Thm_GlobalTheory_FinWeilO_coe_opF
import Theorems.hex_90.hex_4d.Thm_GlobalTheory_FinWeilO_coe_rhoF
import Theorems.hex_67.hex_b5.Thm_GlobalTheory_FinWeilO_exists_half_of_nonSplit
import Theorems.hex_52.hex_95.Thm_GlobalTheory_FinWeilO_finPart_placeIdem
import Theorems.hex_b7.hex_fa.Thm_GlobalTheory_FinWeilO_isHeis_opF
import Theorems.hex_2d.hex_ab.Thm_GlobalTheory_FinWeilO_mulF_apply
import Theorems.hex_ca.hex_e4.Thm_GlobalTheory_FinWeilO_off_smul_mt_place
import Theorems.hex_b7.hex_89.Thm_GlobalTheory_FinWeilO_phase_two
import Theorems.hex_c9.hex_07.Thm_GlobalTheory_FinWeilO_smul_actO
import Theorems.hex_18.hex_63.Thm_GlobalTheory_LatNhds_actO_smul
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_74.hex_dd.Thm_GlobalTheory_PlaceModel_latO_le_top
import Theorems.hex_8a.hex_6e.Thm_GlobalTheory_PlaceModel_placeIdem_smul_mem
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_2c.hex_3b.Thm_P2M_GlobalTheory_T_intertwiner_fixes_of_local_vacuum__5ae4e3e48537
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinWeilO
open GlobalTheory.SplitScalar GlobalTheory.FinWeil GlobalTheory.WeilParts
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
open GlobalTheory.FinWeilO.IsLatRep
variable {hψ : IsCharAF D.host.F ψ} {w : 𝓞 D.host.E} {lam : ℕ →* ℂ}
  {Om : GA D S × GA D T →* Module.End ℂ (thetaSub ψ S T)} (h : IsLatRep hψ ΛS ΛT w lam Om)
include h
namespace GlobalTheory.FinWeilO.IsLatRep
theorem _root_.solution {v : HeightOneSpectrum (𝓞 D.host.F)} {η : AF D.host.F} (hv : NonSplitAt D v η) {g : GA D S} {k : GA D T}
    (hg : SuppPl η S g) (hk : SuppPl η T k)
    (hst : ∀ u ∈ (latO S T ΛS ΛT fun w => w = v), actO S T g k u ∈ (latO S T ΛS ΛT fun w => w = v))
    (f : thetaSub ψ S T) (hf : ∀ u ∈ (latO S T ΛS ΛT fun w => w = v), heisO ψ S T u f = f) : Om (g, k) f = f := by
  have hoff := smul_actO (off_smul_mt_place hg) (off_smul_mt_place hk)
  have hP : ∀ a ∈ latF S T ΛS ΛT, mulF S T (algebraMap (AF D.host.F) (AE D) η) a ∈ latF S T ΛS ΛT :=
    fun a ha => GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ _ (finPart_placeIdem hv.1) _ ha
  obtain ⟨b, hb, hb'⟩ := exists_half_of_nonSplit hv
  refine GlobalTheory.T.intertwiner_fixes_of_local_vacuum' (isHeis_opF hψ S T h.hw) _ h.sd h.span (rhoF S T (g, k)) (Om (g, k)) (h.op _)
    (h.fix_vac fun a ha => ?_) (mulF S T (algebraMap (AF D.host.F) (AE D) η))
    (fun x y => by rw [gamF, gamF, coe_mulF, coe_mulF, symplO_smul, cA_algebraMap]) hP (fun x => XF.ext ?_) f
    fun a ha => Subtype.ext ?_
  · have e1 : actO S T g k a = actO S T g k (algebraMap (AF D.host.F) (AE D) η • (a : WO S T)) +
        (a - algebraMap (AF D.host.F) (AE D) η • (a : WO S T)) := by
      have := hoff (a : WO S T)
      rw [sub_smul, sub_smul, one_smul, one_smul] at this
      rw [← this, actO_smul, add_sub_cancel]
    show actO S T g k a ∈ latO S T ΛS ΛT fun _ => True
    rw [e1]
    exact add_mem (GlobalTheory.PlaceModel.latO_le_top _ (hst _ (GlobalTheory.PlaceModel.placeIdem_smul_mem hv.1 ha)))
      (sub_mem ha (hP a ha))
  · have e1 : ((x - mulF S T (algebraMap (AF D.host.F) (AE D) η) x : XF S T) : WO S T) =
        (1 - algebraMap (AF D.host.F) (AE D) η) • (x : WO S T) := by
      rw [sub_smul, one_smul]; rfl
    rw [coe_rhoF, e1, actO_smul, hoff]
  · have e1 : mulF S T (algebraMap (AF D.host.F) (AE D) η) a = 2 • (b • a) := by
      rw [mulF_apply, ← hb', two_mul, add_smul, two_nsmul]
    have e2 : b • a ∈ latF S T ΛS ΛT := GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ b hb _ ha
    rw [coe_opF, coe_mulF, hf _ (GlobalTheory.PlaceModel.placeIdem_smul_mem hv.1 ha), e1, phase_two h.sd w e2, one_smul]
end GlobalTheory.FinWeilO.IsLatRep
