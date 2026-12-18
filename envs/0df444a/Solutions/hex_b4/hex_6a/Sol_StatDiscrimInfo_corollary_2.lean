-- Prove2me | solution 1 for StatDiscrimInfo.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:57:03.730477+00:00
-- url     : https://prove2.me/submissions/10d459db-1c68-4758-a582-b35d6c8c555e

import Mathlib
import Definitions.hex_02.hex_d4.Def_StatDiscrimInfo_AvgPay
import Definitions.hex_25.hex_6d.Def_StatDiscrimInfo_GarblingMLR
import Definitions.hex_4a.hex_5d.Def_StatDiscrimInfo_LROrder
import Theorems.hex_76.hex_4a.Thm_StatDiscrimInfo_lemma_1
import Theorems.hex_c8.hex_bf.Thm_StatDiscrimInfo_corollary_1

namespace StatDiscrimInfo

end StatDiscrimInfo

open StatDiscrimInfo in
theorem solution {Θ : Type*} [Fintype Θ] [LinearOrder Θ] [Nontrivial Θ]
    {SI SJ : Type*} [Fintype SI] [Fintype SJ] [LinearOrder SI]
    (p qI qJ : FullSupportDist Θ) (σI : SignalStructure Θ SI) (σJ : SignalStructure Θ SJ)
    (hMLR : IsMLR σI) (hJ : LRge p qJ) (hIJ : LRge qI qJ) (hG : MoreInformative σI σJ) :
    ∀ A : Firm Θ, A.IsMonotone → avgPay A p qJ σJ ≤ avgPay A p qI σI := by
  intro A hA
  exact le_trans (corollary_1 p qJ σJ σI hG hMLR hJ A hA) ((lemma_1 p qJ qI).1 hIJ SI σI A hA)


