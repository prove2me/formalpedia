-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaSourceCountSeed.seed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T15:18:51.891549+00:00
-- url     : https://prove2.me/submissions/eb920b8f-5877-4d70-88a2-43f9bc170066

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_cf.hex_9f.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaSourceSeed
import Definitions.hex_a1.hex_3e.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaCountReady
import Definitions.hex_1c.hex_67.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernarySourceCountWeightSeed
import Definitions.hex_bb.hex_3b.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaSourceCountSeed
import Theorems.hex_ae.hex_f8.Thm_ThreeSum_Karatsuba_CoeffBound_mem
import Theorems.hex_26.hex_a4.Thm_ThreeSum_LightTernaryBankAssembly_layout
import Theorems.hex_35.hex_01.Thm_ThreeSum_LightTernaryQueryPlan_ready
import Theorems.hex_b0.hex_01.Thm_ThreeSum_TernarySourceExecutionFactory_Seed_finish
import Theorems.hex_31.hex_91.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedBankAssembly_layout
import Theorems.hex_2b.hex_2f.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedQueryPlan_ready
import Theorems.hex_ce.hex_7f.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaCountReady_bank_size
import Theorems.hex_62.hex_d5.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaCountReady_ready
import Theorems.hex_76.hex_9e.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaLayout_before
import Theorems.hex_58.hex_a5.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaSourceSeed_seed
import Theorems.hex_85.hex_a5.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedSourceCountExecutionFactory_Seed_finish


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaSourceCountSeed
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend WeightedGlobalArenaLayout
variable {p m F r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 6000000
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaSourceCountSeed
theorem _root_.solution {lim : Limits} {d : ℕ} (maps : Fin F→Weight m p) (τ cap : ℕ)
    (localQ : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (μ : ℕ→ℤ)
    (leftWeight rightWeight : ℕ→ℤ) (hF : 1<F) (hN : 0<N m r)
    (hw : (lim.space : ℤ)≤lim.word)
    (C : WeightedGlobalArenaCountReady.Capacity (lim := lim) (d := d+1) (r := r) maps τ cap I)
    (hnB : I.nB≤I.capacity) (hnC : I.nC≤I.capacity)
    (hprefix : I.prefixFree+4^(N m r)+(2*N m r+1)≤addr I.free I.capacity 28)
    (hlocal : ∀right, 0<(localRecords maps cap right).length)
    (G : ∀right, WeightedGlobalArenaSourceLayout.Geometry (source (r := r) maps cap I right) lim.space)
    (W : ∀right, WeightedGlobalArenaSourceControls.Controls (r := r) maps cap I right lim (d+1))
    (M : Reads (r := r) maps τ I μ)
    (hleft : ∀i<I.nB, |leftWeight i|≤(I.weightCap : ℤ))
    (hright : ∀i<I.nC, |rightWeight i|≤(I.weightCap : ℤ)) :
    WeightedSourceCountExecutionFactory.Seed (setup (r := r) maps τ cap localQ I) lim d
      (addr I.free I.capacity 28) μ leftWeight rightWeight := by
  have hnb := WeightedGlobalArenaCountReady.bank_size hN
  have hfour : 4^(N m r)=2^(2*N m r) := by rw [Nat.pow_mul]
  have hbank : I.prefixFree+nb m r≤addr I.free I.capacity 28 := by omega
  have h28_30 : addr I.free I.capacity 28≤addr I.free I.capacity 30 := before (by decide) (by omega : 0≤I.capacity)
  have hgroup : F^r*nb m r+1≤lim.space := by
    have hp := C.powers
    have hs := C.endSpace
    have hg := C.bankValues
    unfold finish addr slots at hs
    omega
  have mem (right : Bool) : WeightedGlobalArenaSourceSeed.Memory (r := r) maps cap I right lim μ
      (if right then rightWeight else leftWeight) := by
    refine {
      nonempty:=hlocal right
      sourceBefore:=?_
      weightsBefore:=?_
      bankBefore:=?_
      powersBefore:=?_
      groupSpace:=hgroup
      bankSize:=hnb
      input:=?_
      inputBound:=?_
      weights:=?_
      codes:=M.codes
      powers:=M.powers }
    · cases right
      · exact before (by decide) hnB
      · exact before (by decide) hnC
    · cases right
      · exact before (by decide) hnB
      · exact before (by decide) hnC
    · cases right
      · exact hbank.trans (before (by decide) (by omega : 0≤I.capacity))
      · exact hbank.trans (before (by decide) (by omega : 0≤I.capacity))
    · cases right
      · exact hprefix.trans (before (by decide) (by omega : 0≤I.capacity))
      · exact hprefix.trans (before (by decide) (by omega : 0≤I.capacity))
    · cases right
      · exact M.left
      · exact M.right
    · cases right
      · exact M.leftBound
      · exact M.rightBound
    · cases right
      · exact hleft
      · exact hright
  refine {
    layout:=?_
    left:=WeightedGlobalArenaSourceSeed.seed maps cap I false hF hw (G false) (W false) (mem false)
    right:=WeightedGlobalArenaSourceSeed.seed maps cap I true hF hw (G true) (W true) (mem true)
    front:=WeightedGlobalArenaCountReady.ready maps τ cap localQ I μ leftWeight rightWeight hF hN hw C M.codes M.wanted hleft hright
    leftInputBefore:=before (by decide) hnB
    leftCodesBefore:=hbank
    leftPowersBefore:=hprefix
    rightInputBefore:=before (by decide) hnC
    rightCodesBefore:=hbank
    rightPowersBefore:=hprefix
    frontCodesBefore:=hbank
    frontRecordsBefore:=before (by decide) C.records
    boundaryBefore:=h28_30
    depth:=by have := C.depth; omega }
  refine {
    leftBank:=rfl
    rightBank:=rfl
    leftGroups:=rfl
    rightGroups:=rfl
    leftValues:=rfl
    rightValues:=rfl
    leftBeforeRight:=before (by decide) (by omega : 0≤I.capacity)
    leftBeforeFront:=before (by decide) (by omega : 0≤I.capacity)
    leftValuesEnd:=before (by decide) C.bankValues
    rightInputBefore:=before (by decide) hnC
    rightWeightsBefore:=before (by decide) hnC
    rightCodesBefore:=hbank.trans h28_30
    rightPowersBefore:=hprefix.trans h28_30
    frontCodesBefore:=hbank.trans h28_30
    frontRecordsBefore:=before (by decide) C.records }
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaSourceCountSeed
