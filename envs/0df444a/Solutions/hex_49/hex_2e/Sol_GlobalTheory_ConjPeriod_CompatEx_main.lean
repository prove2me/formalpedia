-- Prove2me | solution 1 for GlobalTheory.ConjPeriod.CompatEx.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:52:45.25036+00:00
-- url     : https://prove2.me/submissions/a87dc719-72fa-4c9b-9e1c-8896deaeeafe

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_82.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IterateFinrank
import Definitions.hex_ae.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusOrderOnMaxUnramified
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleEmbeddingLevel
import Theorems.hex_aa.hex_c8.Thm_GlobalTheory_ConjPeriod_CompatEx_pow_wA
import Theorems.hex_c3.hex_44.Thm_GlobalTheory_ConjPeriod_CompatEx_exists_sigma
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5c.hex_6c.Thm_GlobalTheory_PZ_PeriodVector_exists_unram
import Theorems.hex_db.hex_fc.Thm_GlobalTheory_RingIface_aB_eq_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open scoped Formalism.Per
open GlobalTheory GlobalTheory.ConjPeriod GlobalTheory.ConjPeriod.CompatEx
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.ConjPeriod.CompatEx
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K : FinExt l) (s : ↥K.1 →ₐ[ℚ_[l]] Om l), ∃ j : ℕ, Compat T K j s := by
  intro l _ P AI T K s
  choose κ hκ hκ' using GlobalTheory.PZ.PeriodVector.exists_unram T K
  obtain ⟨j, hj⟩ := exists_sigma P K κ hκ s
  refine ⟨j, fun w => ?_⟩
  have h1 : ∀ c : ↥(K0 K), P.ιB (algebraMap ↥(K0 K) P.R.B c) = algebraMap (Om l) P.R.BdR (c : Om l) := fun c => by
    rw [← P.PD_ι K, AlgHom.commutes]
    rfl
  change P.ιB (T.eB.symm (algebraMap (Per.Acris l) (Per.Bcris l)
    ((GlobalTheory.MemLoc.phiA l ^ j) (aC l (wA l (fK K) w))))) = _
  rw [phiA_pow_aC, pow_wA, ← hj, ← hκ]
  have h2 : ∀ a : Per.Ainf l, algebraMap (Per.Acris l) (Per.Bcris l) (aC l a) = Per.aB l a :=
    fun a => (GlobalTheory.RingIface.aB_eq_alg l a).symm
  rw [h2, ← hκ', RingEquiv.symm_apply_apply, h1]
  rfl
end GlobalTheory.ConjPeriod.CompatEx
