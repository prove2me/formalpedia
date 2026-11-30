-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Arch.ph_posIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:37:18.66913+00:00
-- url     : https://prove2.me/submissions/aa4158ae-055f-4189-93ca-ebf9c325e458

import Definitions.hex_f7.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_ExistsFinsetCosets
import Definitions.hex_25.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_PhMemUnitary
import Theorems.hex_0a.hex_2c.Thm_PositivityTheory_KB_MomentRationality_Cz_Arch_ph_apply
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


section
noncomputable section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped NumberField.AdeleRing
namespace PositivityTheory.KB.MomentRationality.Cz.Arch
open PositivityTheory.KB.MomentRationality.RedGL
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem moduleSection_component_self_eq_posRealElem {w : InfinitePlace L} (ρ : ℝ) (hρ : 0 < ρ) :
    ((GroundTheory.Global.moduleSection w ⟨ρ, hρ⟩ : 𝔸[𝓞 L, L]ˣ) : 𝔸[𝓞 L, L]).1 w = GroundTheory.Global.posRealElem w ρ := by
  classical
  show @Pi.mulSingle _ (fun j : InfinitePlace L => j.Completion) _ _ w _ w = _
  unfold Pi.mulSingle Function.update
  split
  · rfl
  · exact absurd rfl ‹_›
private theorem moduleSection_component_eq_one_of_ne {w v : InfinitePlace L} (h : v ≠ w) (ρ : ℝ) (hρ : 0 < ρ) :
    ((GroundTheory.Global.moduleSection v ⟨ρ, hρ⟩ : 𝔸[𝓞 L, L]ˣ) : 𝔸[𝓞 L, L]).1 w = 1 := by
  classical
  show @Pi.mulSingle _ (fun j : InfinitePlace L => j.Completion) _ _ v _ w = _
  unfold Pi.mulSingle Function.update
  split
  · exact absurd ‹w = v›.symm h
  · rfl
private theorem finset_prod_units_component_eq_prod (w : InfinitePlace L) (s : Finset (InfinitePlace L))
    (f : InfinitePlace L → 𝔸[𝓞 L, L]ˣ) :
    ((∏ v ∈ s, f v : 𝔸[𝓞 L, L]ˣ) : 𝔸[𝓞 L, L]).1 w = ∏ v ∈ s, ((f v : 𝔸[𝓞 L, L]).1 w) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
    rfl
private theorem posIdele_infinite_component (w : InfinitePlace L) (ρ : ℝ) (hρ : 0 < ρ) :
    ((Reduction.posIdele (K := L) ρ hρ : 𝔸[𝓞 L, L]ˣ) : 𝔸[𝓞 L, L]).1 w =
      GroundTheory.Global.posRealElem w (ρ ^ w.mult) := by
  unfold Reduction.posIdele
  rw [finset_prod_units_component_eq_prod, Finset.prod_eq_single w]
  · exact moduleSection_component_self_eq_posRealElem _ _
  · intro v _ hv
    exact moduleSection_component_eq_one_of_ne hv _ _
  · simp
end PositivityTheory.KB.MomentRationality.Cz.Arch
namespace PositivityTheory.KB
open MomentRationality MomentRationality.RedGL MomentRationality.Cz.Arch
end PositivityTheory.KB
end
end

set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Arch
open PositivityTheory.KB.MomentRationality.RedGL
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Arch
theorem _root_.solution {w : InfinitePlace L} (hw : w.IsComplex) (r : Fin N → ℝ) (hr : ∀ i, 0 < r i) :
    ph hw ((Reduction.infAt w (Reduction.diagUnits N fun i => Reduction.posIdele (K := L) (r i) (hr i)) :
      GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) =
        diagonal fun i => ((r i : ℝ) : ℂ) := by
  ext i j
  rw [ph_apply]
  have hent : ((Reduction.infAt w (Reduction.diagUnits N fun i => Reduction.posIdele (K := L) (r i) (hr i)) :
      GL (Fin N) w.Completion) : Matrix (Fin N) (Fin N) w.Completion) i j =
      ((diagonal fun k => ((Reduction.posIdele (K := L) (r k) (hr k) : 𝔸[𝓞 L, L]ˣ) : 𝔸[𝓞 L, L])) i j).1 w := rfl
  rw [hent]
  by_cases h : i = j
  · subst h
    rw [diagonal_apply_eq, diagonal_apply_eq, posIdele_infinite_component,
      InfinitePlace.mult_isComplex ⟨w, hw⟩]
    have hnr : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
    unfold GroundTheory.Global.posRealElem
    rw [dif_neg hnr, RingEquiv.apply_symm_apply, Real.sqrt_sq (hr i).le]
  · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h]
    show Completion.ringEquivComplexOfIsComplex hw 0 = 0
    exact map_zero _
end PositivityTheory.KB.MomentRationality.Cz.Arch
