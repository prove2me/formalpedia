-- Prove2me | solution 1 for GlobalTheory.MemLoc.ActLaws.act_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:46:12.9565+00:00
-- url     : https://prove2.me/submissions/bba0b151-b6f4-4d1f-b572-d71b1beaa861

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Theorems.hex_0e.hex_70.Thm_P2M_GlobalTheory_MemLoc_ActLaws__D_alg_725fcb1a1533
import Theorems.hex_45.hex_6a.Thm_P2M_GlobalTheory_MemLoc_ActLaws__Dp_aDp_4340eec913bf
import Theorems.hex_14.hex_9f.Thm_P2M_GlobalTheory_MemLoc_ActLaws__D_mul_195d54456f5d
import Theorems.hex_bf.hex_64.Thm_P2M_GlobalTheory_MemLoc_ActLaws__D_one_416dd4935f86
import Theorems.hex_64.hex_0e.Thm_GlobalTheory_MemLoc_ActLaws_endo_zA_pt
import Theorems.hex_bb.hex_bd.Thm_P2M_GlobalTheory_MemLoc_ActLaws__B__B_389b3f67eaf6
import Theorems.hex_da.hex_73.Thm_P2M_GlobalTheory_MemLoc_ActLaws__B_mul_c665c0250a4a
import Theorems.hex_e8.hex_db.Thm_P2M_GlobalTheory_MemLoc_ActLaws__B_one_8a5033d8da7b
import Theorems.hex_fe.hex_5f.Thm_P2M_GlobalTheory_MemLoc_ActLaws__B_aB_7f2fd7fb19d0
import Theorems.hex_fc.hex_cc.Thm_P2M_GlobalTheory_MemLoc_ActLaws__B_aB_69684a5ed0ca
import Theorems.hex_fe.hex_60.Thm_P2M_GlobalTheory_CrisMaps__B_phiA_df6bd559ca39
import Theorems.hex_52.hex_b7.Thm_P2M_GlobalTheory_CrisMaps__B_sigA_bc3c4db3c3c6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ActLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.ActLaws
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], (∀ (g h : Per.Gq l) (x : Per.Bcris l), Per.σB (g * h) x = Per.σB g (Per.σB h x)) ∧
    (∀ x : Per.Bcris l, Per.σB 1 x = x) ∧
    (∀ (g h : Per.Gq l) (x : Per.BdR l), Per.σD (g * h) x = Per.σD g (Per.σD h x)) ∧
    (∀ x : Per.BdR l, Per.σD 1 x = x) ∧
    (∀ (g : Per.Gq l) (x : Per.Bcris l), Per.φB l (Per.σB g x) = Per.σB g (Per.φB l x)) ∧
    (∀ (g : Per.Gq l) (a : Per.Ainf l), Per.σB g (Per.aB l a) = Per.aB l (Per.σA g a)) ∧
    (∀ a : Per.Ainf l, Per.φB l (Per.aB l a) = Per.aB l (Per.φA l a)) ∧
    (∀ (g : Per.Gq l) (z : ℤ_[l]), Per.σA g (Per.zA l z) = Per.zA l z) ∧
    (∀ z : ℤ_[l], Per.φA l (Per.zA l z) = Per.zA l z) ∧
    (∀ (g : Per.Gq l) (y : Per.BdRp l), Per.σD g (algebraMap (Per.BdRp l) (Per.BdR l) y) = algebraMap (Per.BdRp l) (Per.BdR l) (Per.σDp g y)) ∧
    (∀ (g : Per.Gq l) (a : Per.Ainf l), Per.σDp g (aDp l a) = aDp l (Per.σA g a)) ∧
    (∀ (g : Per.Gq l) (x : Per.Acris l), Per.σB g (algebraMap (Per.Acris l) (Per.Bcris l) x) = algebraMap (Per.Acris l) (Per.Bcris l) (sigA g x)) ∧
    ∀ x : Per.Acris l, Per.φB l (algebraMap (Per.Acris l) (Per.Bcris l) x) = algebraMap (Per.Acris l) (Per.Bcris l) (phiA l x) :=
  fun l _ => ⟨σB_mul, σB_one, σD_mul, σD_one, φB_σB, σB_aB, φB_aB,
    fun g => endo_zA_pt (Per.σA g), endo_zA_pt (Per.φA l),
    σD_alg, σDp_aDp, GlobalTheory.CrisMaps.σB_sigA, GlobalTheory.CrisMaps.φB_phiA l⟩
end GlobalTheory.MemLoc.ActLaws
