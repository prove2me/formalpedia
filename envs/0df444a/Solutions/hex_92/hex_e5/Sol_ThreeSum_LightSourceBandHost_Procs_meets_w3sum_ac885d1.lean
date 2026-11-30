-- Prove2me | solution 1 for ThreeSum.LightSourceBandHost.Procs.meets_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T16:12:23.126296+00:00
-- url     : https://prove2.me/submissions/32752c26-8c6f-4123-9e8d-f3ef480e480a

import Definitions.hex_a9.hex_09.Def_Submission_ThreeSum_LightSourceBandPair
import Definitions.hex_22.hex_8c.Def_Submission_ThreeSum_LightSourceBandBanksProgram
import Definitions.hex_0f.hex_48.Def_Submission_ThreeSum_LightSourceBandHost
import Theorems.hex_49.hex_5f.Thm_Light_Ends_next
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Definitions.hex_c0.hex_70.Def_WeightedCache3SUM_Alias_00da40658bb1c003
import Theorems.hex_68.hex_47.Thm_ThreeSum_BlockSourceEncoding_modulus_pos
import Definitions.hex_f8.hex_33.Def_WeightedCache3SUM_Alias_4c62aff33317338c
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_4a.hex_dd.Def_WeightedCache3SUM_Alias_fecb00c51dea7534
import Definitions.hex_46.hex_70.Def_WeightedCache3SUM_Alias_f2e191e7f7b92ebc
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Theorems.hex_79.hex_e0.Thm_ThreeSum_LightBlockQuery_meets
import Definitions.hex_f3.hex_f2.Def_WeightedCache3SUM_Alias_0d1a8110a0635644
import Definitions.hex_56.hex_6c.Def_WeightedCache3SUM_Alias_e53bbf83b76e0442
import Theorems.hex_67.hex_c3.Thm_ThreeSum_LightBlockSourceCatalog_Procs_meets
import Definitions.hex_f4.hex_d3.Def_WeightedCache3SUM_Alias_244efc85702348f3
import Definitions.hex_c5.hex_ff.Def_WeightedCache3SUM_Alias_5f0dc31657648884
import Definitions.hex_f9.hex_05.Def_WeightedCache3SUM_Alias_a7dfb79b11046052
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Definitions.hex_85.hex_7b.Def_WeightedCache3SUM_Alias_180c3abfd6d390ad
import Definitions.hex_65.hex_ff.Def_WeightedCache3SUM_Alias_443601c744eb157d
import Definitions.hex_69.hex_b5.Def_WeightedCache3SUM_Alias_84a6d1c69132a490
import Definitions.hex_d9.hex_23.Def_WeightedCache3SUM_Alias_cd0e44d57dc54f82
import Definitions.hex_6e.hex_dc.Def_WeightedCache3SUM_Alias_f318d8b49c9fc733
import Definitions.hex_1c.hex_42.Def_WeightedCache3SUM_Alias_2b9c97c844160a97
import Theorems.hex_55.hex_aa.Thm_ThreeSum_LightCoverSelect_Procs_meets
import Theorems.hex_d4.hex_70.Thm_ThreeSum_LightCoverSelect_meets
import Definitions.hex_db.hex_3a.Def_WeightedCache3SUM_Alias_7c6295bca57f98dc
import Definitions.hex_58.hex_2c.Def_WeightedCache3SUM_Alias_673095557addf664
import Definitions.hex_72.hex_97.Def_WeightedCache3SUM_Alias_f8e3ce9eb3f48862
import Definitions.hex_4f.hex_52.Def_WeightedCache3SUM_Alias_2ae6d2b4167e20c4
import Definitions.hex_2f.hex_7a.Def_WeightedCache3SUM_Alias_31257a44f822c74e
import Theorems.hex_b6.hex_4f.Thm_ThreeSum_LightExplicitSum_meets
import Theorems.hex_2b.hex_67.Thm_ThreeSum_LightHashHistogram_Procs_meets
import Definitions.hex_70.hex_43.Def_WeightedCache3SUM_Alias_54cf43efc96d8adf
import Theorems.hex_cf.hex_73.Thm_ThreeSum_LightLeafSum_meets
import Definitions.hex_dd.hex_db.Def_WeightedCache3SUM_Alias_d5eaa25d4585cc6b
import Definitions.hex_6a.hex_e1.Def_WeightedCache3SUM_Alias_da105011ac4dcdd4
import Definitions.hex_6e.hex_84.Def_WeightedCache3SUM_Alias_04fc0611b78e7896
import Definitions.hex_ba.hex_6c.Def_WeightedCache3SUM_Alias_a64b3be7ea8b7b19
import Definitions.hex_1b.hex_52.Def_WeightedCache3SUM_Alias_82db098e10427a83
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Definitions.hex_d3.hex_ef.Def_WeightedCache3SUM_Alias_2ab790e73b946b9f
import Definitions.hex_f8.hex_16.Def_WeightedCache3SUM_Alias_c287aeb916bf4368
import Definitions.hex_b6.hex_b6.Def_WeightedCache3SUM_Alias_e1d95931a2ead3e4
import Definitions.hex_11.hex_f0.Def_WeightedCache3SUM_Alias_d98593d0ef804094
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Definitions.hex_2c.hex_eb.Def_WeightedCache3SUM_Alias_54f2bf19dfb01d66
import Definitions.hex_db.hex_4d.Def_WeightedCache3SUM_Alias_9a4576158068ee52
import Definitions.hex_6b.hex_e5.Def_WeightedCache3SUM_Alias_9176929b72776235
import Definitions.hex_8f.hex_82.Def_WeightedCache3SUM_Alias_e3ff37f6db941441
import Definitions.hex_94.hex_c8.Def_WeightedCache3SUM_Alias_daea56ef26e5693b
import Definitions.hex_b4.hex_e1.Def_WeightedCache3SUM_Alias_874c626a95c648fa
import Definitions.hex_fc.hex_ce.Def_WeightedCache3SUM_Alias_e6a24ed55341e959
import Definitions.hex_1d.hex_a5.Def_WeightedCache3SUM_Alias_7aba91d69ad782cd
import Definitions.hex_cf.hex_ee.Def_WeightedCache3SUM_Alias_4b224c9ee30c137c
import Definitions.hex_cc.hex_8b.Def_WeightedCache3SUM_Alias_dc0a334da481a327
import Definitions.hex_3f.hex_7e.Def_WeightedCache3SUM_Alias_9b3006da0fcbdf4e
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
import Definitions.hex_57.hex_74.Def_WeightedCache3SUM_Alias_3cbba57b9f47c556
import Theorems.hex_40.hex_b3.Thm_ThreeSum_LightSignedBoxSetup_meets
import Theorems.hex_a9.hex_1e.Thm_ThreeSum_LightSignedLeafBatch_meets
import Theorems.hex_18.hex_8e.Thm_ThreeSum_LightSignedLeafCell_meets
import Definitions.hex_4f.hex_b1.Def_WeightedCache3SUM_Alias_d9b8d9638683d951
import Theorems.hex_6c.hex_e2.Thm_ThreeSum_LightSignedLeafTable_meets
import Theorems.hex_34.hex_b0.Thm_ThreeSum_LightSignedLeaf_meets
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab
import Definitions.hex_63.hex_7b.Def_WeightedCache3SUM_Alias_f253b70ba796e513
import Definitions.hex_61.hex_08.Def_WeightedCache3SUM_Alias_f8ab785e9a2d0c30
import Definitions.hex_3b.hex_c4.Def_WeightedCache3SUM_Alias_ec1662cc9a5130f8
import Definitions.hex_2c.hex_e6.Def_WeightedCache3SUM_Alias_30a2b7a89dd0955f
import Definitions.hex_73.hex_ab.Def_WeightedCache3SUM_Alias_27ed780ce9327add
import Definitions.hex_dc.hex_0b.Def_WeightedCache3SUM_Alias_8826bf5763f0492d
import Definitions.hex_a1.hex_11.Def_WeightedCache3SUM_Alias_e1f50da99510448e
import Definitions.hex_70.hex_81.Def_WeightedCache3SUM_Alias_366cab045a6bd6be
import Definitions.hex_72.hex_3e.Def_WeightedCache3SUM_Alias_15941a0ec739ebe6
import Definitions.hex_c7.hex_4b.Def_WeightedCache3SUM_Alias_8c6e823b5fcef3e6
import Definitions.hex_14.hex_98.Def_WeightedCache3SUM_Alias_3b570d79c28763f9
import Definitions.hex_3f.hex_b2.Def_WeightedCache3SUM_Alias_2968a7144f4e39f0
import Definitions.hex_de.hex_a3.Def_WeightedCache3SUM_Alias_075817043fa4e845
import Theorems.hex_bf.hex_b1.Thm_ThreeSum_LightSourceBuild_Procs_meets
import Definitions.hex_96.hex_aa.Def_WeightedCache3SUM_Alias_bff01fd4b2900a53
import Definitions.hex_18.hex_03.Def_WeightedCache3SUM_Alias_8f9b8fc511f535d5
import Definitions.hex_f5.hex_b5.Def_WeightedCache3SUM_Alias_27f79aa230fbddf9
import Definitions.hex_37.hex_03.Def_WeightedCache3SUM_Alias_5b14bc7229a63f1e
import Definitions.hex_46.hex_fa.Def_WeightedCache3SUM_Alias_4bb45babfe810a30
import Definitions.hex_73.hex_34.Def_WeightedCache3SUM_Alias_5dbf6f5b0c2deb9c
import Definitions.hex_f5.hex_22.Def_WeightedCache3SUM_Alias_a076d5b93ecac4d9
import Theorems.hex_04.hex_5c.Thm_ThreeSum_LightSourceResidues_meets
import Definitions.hex_ac.hex_d8.Def_WeightedCache3SUM_Alias_ce5ff1e60c39fd21
import Definitions.hex_bf.hex_ec.Def_WeightedCache3SUM_Alias_e80b8f80e26e0eba
import Definitions.hex_45.hex_90.Def_WeightedCache3SUM_Alias_d4ec36c7dcd9fa6e
import Theorems.hex_c0.hex_28.Thm_ThreeSum_LightSourceStages_Procs_meets
import Theorems.hex_a6.hex_7b.Thm_ThreeSum_LightSourceStages_ZetaProcs_meets
import Definitions.hex_c3.hex_65.Def_WeightedCache3SUM_Alias_b9dca0c4b48e489f
import Theorems.hex_34.hex_a6.Thm_ThreeSum_LightSparseQuery_meets
import Definitions.hex_97.hex_d7.Def_WeightedCache3SUM_Alias_5c1e55e66cf081b7
import Definitions.hex_77.hex_af.Def_WeightedCache3SUM_Alias_f29d07b5f5ce2e2c
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Definitions.hex_30.hex_5c.Def_WeightedCache3SUM_Alias_037fdff845f4735d
import Definitions.hex_ed.hex_55.Def_WeightedCache3SUM_Alias_8a94481881de516b
import Definitions.hex_7d.hex_22.Def_WeightedCache3SUM_Alias_66dd70707634c020
import Definitions.hex_fc.hex_48.Def_WeightedCache3SUM_Alias_cdc5e7727f35fd80
import Definitions.hex_37.hex_2b.Def_WeightedCache3SUM_Alias_de9d37b5900d1a92
import Definitions.hex_14.hex_0c.Def_WeightedCache3SUM_Alias_b5410f4bcc10d599
import Definitions.hex_d5.hex_84.Def_WeightedCache3SUM_Alias_faf0bf412734022a
import Definitions.hex_bb.hex_02.Def_WeightedCache3SUM_Alias_c0e528b1e0cee255
import Definitions.hex_78.hex_e7.Def_WeightedCache3SUM_Alias_44f02ed11cdb23f7
import Definitions.hex_0e.hex_34.Def_WeightedCache3SUM_Alias_d110f06b53aa1a96
import Definitions.hex_68.hex_69.Def_WeightedCache3SUM_Alias_197272b1cee37ac5
import Definitions.hex_b5.hex_d3.Def_WeightedCache3SUM_Alias_470e48753c64c7fc
import Theorems.hex_ff.hex_40.Thm_ThreeSum_SourceBandBankLayout_At_of_kept
import Theorems.hex_76.hex_36.Thm_ThreeSum_SourceBandData_At_of_kept
import Definitions.hex_b6.hex_59.Def_WeightedCache3SUM_Alias_78e5c19e1b3827d6
import Theorems.hex_33.hex_c2.Thm_ThreeSum_SourceBandPairData_ordered
set_option autoImplicit false
open ThreeSum ThreeSum.LightSourceBandHost
open Light GlobalEncoding BlockSourceEncoding LocalCoverBounds SubsetAddress
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
variable {lim : Limits} {P : Program} {d : ℕ}
namespace ThreeSum.LightSourceBandHost
namespace Procs
theorem _root_.solution {pMain : ℕ} (C : Procs P pMain) {μ : ℕ → ℤ}
    {srcL headL srcR headR shiftCell base NL NR g p h J cut U D maps candidates histL histR : ℕ} {shift : ℤ}
    (fL fR : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word) (hd : d + J * (512 * h) + 15 ≤ lim.depth) (hg : 0 < g)
    (hp : 0 < p) (hcut : cut ≤ J * (512 * h)) (hsrcL : srcL + NL ≤ base) (hsrcR : srcR + NR ≤ base)
    (hheadL : headL + 2 ≤ base) (hheadR : headR + 2 ≤ base) (hshiftCell : shiftCell < base)
    (hmaps : maps + 2 * (512 * h) * scheduleSize h ≤ base) (hcandidates : candidates + scheduleSize h ≤ base)
    (hleft : histL + LightLocalCoverSchedule.rows h * localPrime h ≤ base)
    (hright : histR + LightLocalCoverSchedule.rows h * localPrime h ≤ base)
    (hspace : space base NL NR g p h J cut U D ≤ lim.space) (hword : (word NL NR g p h J U D : ℤ) ≤ lim.word)
    (hshift : |shift| ≤ (D : ℤ)) (hlenL : μ headL = (NL : ℤ)) (hlenR : μ headR = (NR : ℤ))
    (hcountL : μ (headL + 1) = (BandPartition.size NL g : ℤ)) (hcountR : μ (headR + 1) = (BandPartition.size NR g : ℤ))
    (hshiftRead : μ shiftCell = shift) (hreadL : ∀ j < NL, μ (srcL + j) = fL j) (hreadR : ∀ j < NR, μ (srcR + j) = fR j)
    (hvaluesL : ∀ j < NL, |fL j| ≤ (U : ℤ)) (hvaluesR : ∀ j < NR, |fR j| ≤ (U : ℤ))
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Meets lim P pMain d
      [J, 512 * h, h, localPrime h, localBucketCap h, cut, modulus h J, maps, candidates, histL, histR, srcL, headL,
        srcR, headR, g, p, shiftCell, base, downsetCap (J * (512 * h)) cut, LightBlockSourceCatalog.count h J,
        scheduleSize h, SourceBandBankLayout.span h J cut]
      μ (time NL NR g p h J cut U D)
      (fun r ν =>
        r = (finish base NL NR g h J cut : ℤ) ∧
          SourceBandPairData.Stored ν fL fR base NL NR g p (modulus h J) shift ∧
            SourceBandBankData.Stored ν fL fR (bankHeader base NL NR g h J) NL NR g h J cut
                (occurrenceBase base NL NR g h J) (p : ℤ) shift ∧
              Kept μ ν base) :=
  by
  have hm := modulus_pos h J
  have hsPair : LightSourceBandPair.space base NL NR g p (modulus h J) U D ≤ lim.space := (le_max_left _ _).trans hspace
  have hsBanks : LightSourceBandBanks.space (bankHeader base NL NR g h J) NL NR g h J cut ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hwPair : (LightSourceBandPair.word NL NR g p (modulus h J) U D : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hwBanks : (LightSourceBandBanks.word NL NR h J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hsDigits := (le_max_left _ _).trans hsBanks
  have hsEnd : finish base NL NR g h J cut ≤ lim.space :=
    by
    unfold LightOutputDecodeDigits.space at hsDigits
    unfold finish
    omega
  have hheader : bankHeader base NL NR g h J + 5 ≤ finish base NL NR g h J cut := Nat.le_add_right _ _
  have hprod : (LightBlockSourceCatalog.count h J : ℤ) * (J : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show LightBlockSourceCatalog.count h J * J ≤ lim.space by unfold bankHeader at hheader; omega) :
          (LightBlockSourceCatalog.count h J : ℤ) * (J : ℤ) ≤ lim.space).trans
      hw
  have hprodNonneg : (0 : ℤ) ≤ (LightBlockSourceCatalog.count h J : ℤ) * (J : ℤ) := by positivity
  have hheaderAddr :
    (occurrenceBase base NL NR g h J : ℤ) + (LightBlockSourceCatalog.count h J : ℤ) * (J : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show bankHeader base NL NR g h J ≤ lim.space by omega) :
          (occurrenceBase base NL NR g h J : ℤ) + (LightBlockSourceCatalog.count h J : ℤ) * (J : ℤ) ≤ lim.space).trans
      hw
  have ho := SourceBandPairData.ordered base NL NR g (modulus h J)
  have hbaseOcc : base ≤ occurrenceBase base NL NR g h J :=
    by
    unfold SourceBandPairData.leftBase at ho
    change base ≤ SourceBandPairData.next base NL NR g (modulus h J)
    omega
  apply Meets.of_body C.main
  unfold body time
  have hrunPair :=
    C.pair.meets (d := d + 1) (μ := μ) (srcL := srcL) (headL := headL) (srcR := srcR) (headR := headR) (shiftCell :=
      shiftCell) (base := base) (NL := NL) (NR := NR) (g := g) (p := p) (m := modulus h J) (U := U) (D := D) (shift :=
      shift) fL fR hw (by omega) hg hp hm hsrcL hsrcR hheadL hheadR hshiftCell hsPair hwPair hshift hlenL hlenR hcountL
      hcountR hshiftRead hreadL hreadR hvaluesL hvaluesR
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    first
    | refine _root_.Light.Ends.callToThen (hrunPair _ (by omega)) ?_ ?_ ?_ ?_
    | refine _root_.Light.Ends.callToThen hrunPair ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
    on_goal -1 =>
      (rintro rPair ν₁ ⟨hrPair, pairData, keptPair⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  have hrPair' : rPair = (occurrenceBase base NL NR g h J : ℤ) := hrPair
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (bankHeader base NL NR g h J : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, bankHeader, hrPair']
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [bankHeader, hrPair'] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, bankHeader, hrPair'] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  have cover₁ := hcover.of_kept keptPair hmaps hcandidates hleft hright
  have hrunBanks :=
    C.banks.meets (d := d + 1) (μ := ν₁) (base := bankHeader base NL NR g h J) (occ := occurrenceBase base NL NR g h J)
      pairData hw (by omega) hg hcut le_rfl le_rfl (hmaps.trans hbaseOcc) (hcandidates.trans hbaseOcc)
      (hleft.trans hbaseOcc) (hright.trans hbaseOcc) hsBanks hwBanks cover₁
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    first
    | refine _root_.Light.Ends.callToThen (hrunBanks _ (by omega)) ?_ ?_ ?_ ?_
    | refine _root_.Light.Ends.callToThen hrunBanks ?_ ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, hrPair']
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [hrPair'] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 => omega
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, hrPair'] <;> omega)
    on_goal -1 =>
      (rintro rBanks ν₂ ⟨hrBanks, bankData, keptBanks⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
  have hrBanks' : rBanks = (finish base NL NR g h J cut : ℤ) := hrBanks
  focus
    ((first
        | refine _root_.Light.Ends.seqSelf ?_
        | refine _root_.Light.Ends.skipLast ?_);
      (repeat
          with_unfolding_none
            first
            | refine _root_.Light.Ends.seqAssoc ?_
            | refine _root_.Light.Ends.skipThen ?_))
    refine _root_.Light.Ends.setToThen (finish base NL NR g h J cut : ℕ) ?_ ?_ ?_
    on_goal -1 =>
      first
      | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost, _root_.List.map_cons,
            _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, hrBanks']
          first
          | omega
          | (ring_nf; omega))
      | omega
      |
        (simp [hrBanks'] <;> first
            | omega
            | (ring_nf; omega))
    on_goal -1 =>
      ( (try have := _root_.Light.Std.space_le (by assumption))
        (try have := _root_.Light.Std.const_le (by assumption))
        simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, hrBanks'] <;> omega)
    try with_unfolding_none refine _root_.Light.Ends.skip ?_
  exact
    ⟨rfl, pairData.of_kept hm keptBanks le_rfl, bankData, fun a ha => (keptBanks a (by omega)).trans (keptPair a ha)⟩
end Procs
end ThreeSum.LightSourceBandHost
