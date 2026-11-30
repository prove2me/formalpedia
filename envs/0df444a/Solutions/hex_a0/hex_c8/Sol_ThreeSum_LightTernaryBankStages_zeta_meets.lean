-- Prove2me | solution 1 for ThreeSum.LightTernaryBankStages.zeta_meets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:00:44.198432+00:00
-- url     : https://prove2.me/submissions/f9bff3dd-ecfe-42ca-ac3d-8e51e5c4176c

import Definitions.hex_4e.hex_c9.Def_Submission_ThreeSum_LightTernaryBankSweep
import Definitions.hex_1f.hex_88.Def_Submission_ThreeSum_LightTernaryBankStages
import Theorems.hex_fe.hex_e1.Thm_ThreeSum_LightTernaryBankStages_forward_bound
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_2b.hex_ab.Thm_ThreeSum_LightTernaryBankCoordinate_zeta_meets
import Theorems.hex_2f.hex_e4.Thm_ThreeSum_LightTernaryBankSweep_meets_core
import Theorems.hex_62.hex_18.Thm_ThreeSum_LightTernaryCell_zeta_meets
import Theorems.hex_8f.hex_be.Thm_ThreeSum_LightTernaryLookup_zeta_meets
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_a5.hex_07.Thm_ThreeSum_TernaryBankEnumeration_wordList_length
import Theorems.hex_42.hex_be.Thm_ThreeSum_TernaryBankEnumeration_wordList_sum
import Theorems.hex_9b.hex_51.Thm_ThreeSum_TernaryBankStageModel_forwardStage_succ
import Theorems.hex_06.hex_2e.Thm_ThreeSum_TernaryBankStageModel_forwardStage_zero
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
import Theorems.hex_16.hex_60.Thm_ThreeSum_TernaryFrozenQueryStages_coords_zero
import Theorems.hex_0a.hex_61.Thm_ThreeSum_TernaryFrozenQueryStages_stageValue_zero
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_length
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_sum
attribute [local simp] ThreeSum.TernaryBankStageModel.forwardStage_zero
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits
attribute [local simp] ThreeSum.TernaryFrozenQueryStages.coords_zero
attribute [local simp] ThreeSum.TernaryFrozenQueryStages.stageValue_zero



set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryBankStages
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBankStageModel
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryQuery ThreeSum.TernaryFrozenQueryStages
open ThreeSum.LightTernaryBankSweep
set_option maxHeartbeats 5000000
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightTernaryBankStages
theorem _root_.solution {N T n pMain pCoord pMeta pZero pDigit pErase pPass pCell pSearch pValue
    a powers L keyBase base d V : ℕ}
    (hmain : P[pMain]?=some (LightTernaryBankSweep.body pCoord))
    (hcoord : P[pCoord]?=some (LightTernaryBankCoordinate.body pMeta pPass))
    (hmetaProg : P[pMeta]?=some (LightTernaryMetadata.body pZero pDigit pErase))
    (hzero : P[pZero]?=some (LightTernaryCodes.zeroBody pErase))
    (hdigit : P[pDigit]?=some (LightTernaryCodes.digitBody pErase))
    (herase : P[pErase]?=some (LightMaskErase.body pErase))
    (hpass : P[pPass]?=some (LightTernaryPass.body pCell))
    (hcell : P[pCell]?=some (LightTernaryLookup.body pSearch pValue))
    (hsearch : P[pSearch]?=some (LightBandLookup.searchBody pSearch))
    (hvalue : P[pValue]?=some LightTernaryCell.zetaBody)
    (E : Enumeration N T n) (F : TritWord N→ℤ) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (ha : a+n≤keyBase) (hmeta : keyBase+4*n≤powers)
    (hpows : powers+(2*N+1)≤base) (hspace : base+(N+1)*n≤lim.space)
    (hword : ((n+2^(2*N+1)+16 : ℕ) : ℤ)≤lim.word)
    (hNword : 2*(N : ℤ)+3≤lim.word)
    (hcodes : ∀ j<n, μ (a+j)=(address (E.word j) : ℤ))
    (hsource : ∀ j<n, μ (base+j)=F (E.word j))
    (hpowers : Powers μ powers (2*N))
    (hsorted : ∀ j k, j<k → k<n → address (E.word j)<address (E.word k))
    (hF : ∀ R, |F R|≤(V : ℤ)) (hvalword : 4*((4^N*V : ℕ) : ℤ)+3≤lim.word)
    (hL : L≤2*N) (hn : n<2^L) (hd : d+2*N+L+5≤lim.depth) :
    Meets lim P pMain d [N,a,n,powers,L,keyBase,base] μ (time N L n)
      (fun _ μ' => Stages E (fun s => forwardStage s F) base N μ' ∧
        Preserved μ μ' keyBase n base N ∧ Powers μ' powers (2*N)) := by
  apply meets_core hmain E (fun s => forwardStage s F) μ hw ha hmeta hpows hspace
    hNword hL hcodes (by simpa using hsource) hpowers (by omega)
  intro k hk μ' hcodes' hpowers' hsource'
  have hmul := Nat.mul_le_mul_right n (show k+2≤N+1 by omega)
  have hcc := LightTernaryBankCoordinate.zeta_meets (d := d+1) (src := base+k*n) (dst := base+(k+1)*n)
    hcoord hmetaProg hzero hdigit herase hpass hcell hsearch hvalue
    E ⟨k,hk⟩ (forwardStage k F) μ' hw ha hmeta
    (by omega) (by nlinarith) (by nlinarith)
    hword hNword hcodes' hsource' hpowers' hsorted
    (fun j _ => forward_bound k (by omega) F V hF (E.word j)) hvalword hL hn (by omega)
  simpa only [forwardStage_succ hk,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hcc
end ThreeSum.LightTernaryBankStages
