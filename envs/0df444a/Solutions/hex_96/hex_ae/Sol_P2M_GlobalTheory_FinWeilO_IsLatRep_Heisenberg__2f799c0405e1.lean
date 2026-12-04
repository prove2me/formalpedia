-- Prove2me | solution 1 for P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:46:18.979703+00:00
-- url     : https://prove2.me/submissions/ebd016ff-fc35-458c-b96f-e892e5a2a2fd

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
import Theorems.hex_16.hex_14.Thm_GlobalTheory_FinWeilO_IsLatRep_comm
import Theorems.hex_0b.hex_cd.Thm_GlobalTheory_FinWeilO_IsLatRep_heis_fin
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_FinTranslate_isTheta_heisO_fin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_FinWeilO_XF_coe_mk
import Theorems.hex_58.hex_74.Thm_GlobalTheory_FinWeilO_coe_opF
import Theorems.hex_12.hex_89.Thm_GlobalTheory_FinWeilO_fin_smul_fin
import Theorems.hex_49.hex_a9.Thm_GlobalTheory_FinWeilO_real_smul_mt
import Theorems.hex_02.hex_02.Thm_GlobalTheory_FinWeilO_real_smul_real
import Theorems.hex_c9.hex_07.Thm_GlobalTheory_FinWeilO_smul_actO
import Theorems.hex_26.hex_08.Thm_GlobalTheory_FinWeil_IsHeis_comm
import Theorems.hex_18.hex_63.Thm_GlobalTheory_LatNhds_actO_smul
import Theorems.hex_27.hex_14.Thm_GlobalTheory_SplitScalar_heisO_add_of_orth
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_27.hex_ba.Thm_GlobalTheory_SplitScalar_symplO_real_fin
import Theorems.hex_ef.hex_b4.Thm_GlobalTheory_WeilVacMove_isTheta_heisO_real
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
namespace GlobalTheory.FinWeilO
namespace IsLatRep
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {w : 𝓞 D.host.E} {lam : ℕ →* ℂ}
    {Om : GA D S × GA D T →* Module.End ℂ (thetaSub ψ S T)} (h : IsLatRep hψ.1 ΛS ΛT w lam Om)
    {g : GA D S} {k : GA D T} (hg : g ∈ GfC S) (hk : k ∈ GfC T) (u : WO S T) (f : thetaSub ψ S T) :
    ∃ f' : thetaSub ψ S T, (f' : WO S T → ℂ) = heisO ψ S T u f ∧
      (Om (g, k) f' : WO S T → ℂ) = heisO ψ S T (actO S T g k u) (Om (g, k) f) := by
  let L : thetaSub ψ S T →ₗ[ℂ] thetaSub ψ S T := (heisL ψ S T (realIdem D • u)).restrict
    fun _ hf => GlobalTheory.WeilVacMove.isTheta_heisO_real hψ (real_smul_real u) hf
  have hL : ∀ m, (L m : WO S T → ℂ) = heisO ψ S T (realIdem D • u) m := fun _ => rfl
  have hdec : ∀ z : WO S T, z = realIdem D • z + (1 - realIdem D) • z := fun z => by
    rw [← add_smul, add_sub_cancel, one_smul]
  let f₁ : thetaSub ψ S T := ⟨_, GlobalTheory.FinTranslate.isTheta_heisO_fin hψ.1 (fin_smul_fin u) f.2⟩
  refine ⟨L f₁, ?_, ?_⟩
  · rw [hL, ← heisO_add_of_orth ψ S T (symplO_real_fin S T (real_smul_real u) (fin_smul_fin u)), ← hdec]
  · rw [h.comm L (fun x v => Subtype.ext (by
        rw [hL, coe_opF, coe_opF, hL, heisO_smul, heisO_comm, symplO_real_fin S T (real_smul_real u) x.fin,
          AddChar.map_zero_eq_one, one_smul])), hL,
      h.heis_fin (g, k) (XF.mk _ (fin_smul_fin u)) f f₁ rfl, XF.coe_mk, actO_smul,
      ← heisO_add_of_orth ψ S T (symplO_real_fin S T (real_smul_real u) (fin_smul_fin _)),
      ← smul_actO (real_smul_mt hg) (real_smul_mt hk) u, ← hdec]
end IsLatRep
end GlobalTheory.FinWeilO
