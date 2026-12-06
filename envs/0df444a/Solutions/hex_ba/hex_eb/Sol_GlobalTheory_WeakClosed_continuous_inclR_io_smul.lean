-- Prove2me | solution 1 for GlobalTheory.WeakClosed.continuous_inclR_io_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:36:59.823662+00:00
-- url     : https://prove2.me/submissions/909d412d-b4e0-4954-ab01-d8c00f9b5200

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_26.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfTailStatement
import Definitions.hex_fa.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowInclRSmulMemStatement
import Definitions.hex_ff.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearMapPiContinuousCoordStatement
import Definitions.hex_1d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousZlSmulStatement
import Definitions.hex_b3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousWittCbInclusionSmulWeakTopology
import Theorems.hex_e0.hex_18.Thm_GlobalTheory_T_continuous_linearMap_pi_of_continuous_coord
import Theorems.hex_26.hex_5e.Thm_GlobalTheory_T_continuous_padicInt_smul_latB
import Theorems.hex_85.hex_4b.Thm_GlobalTheory_WeakClosed_continuous_io_smul_of
import Theorems.hex_53.hex_d1.Thm_GlobalTheory_WeakClosed_exists_pow_inclR_smul_mem
import Theorems.hex_d6.hex_ad.Thm_GlobalTheory_WeakClosed_finrank_maxUnramifiedSubfield_pos
import Theorems.hex_ea.hex_01.Thm_GlobalTheory_WeakClosed_isTopologicalAddGroup_twTop
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology PowerSeries.WithPiTopology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_pow_inclR_smul_mem' : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (s : ℕ) {K LL : FinExt l} (T : Lt K LL) {d : ℕ} (b : LatB T d) (y : TW (RW LL) T), letI := twTop T b; ∀ U ∈ 𝓝 (0 : TW (RW LL) T), ∃ k : ℕ, ∀ z : RA LL, inclR LL ((((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l (AI.εroot s) - 1)) : RA LL) ^ k * z) • y ∈ U := by
  first | exact @GlobalTheory.WeakClosed.exists_pow_inclR_smul_mem | exact GlobalTheory.WeakClosed.exists_pow_inclR_smul_mem | (intros; apply GlobalTheory.WeakClosed.exists_pow_inclR_smul_mem <;> assumption)
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology PowerSeries.WithPiTopology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.WeakClosed
theorem solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ} {LL : FinExt l} {h : Good K s LL} {W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))} (E : EtSit P AI K s LL h W) (T : Lt K LL) {d e : ℕ} (b : LatB T d) (bO : Module.Basis (Fin e) ℤ_[l] ↥(OL LL)) (y : TW (RW LL) T), letI := twTop T b; letI := aTop (K := K) bO; Continuous fun a : AA K LL => inclR LL (E.tie.io a) • y := by
  intro l _ P AI K s LL h W E T d e b bO y
  letI tT : TopologicalSpace (TW (RW LL) T) := twTop T b
  letI tO : TopologicalSpace ↥(OL LL) := oTop bO
  haveI := isTopologicalAddGroup_twTop T b
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨(finrank_maxUnramifiedSubfield_pos K).ne'⟩
  have hlin : ∀ f : (ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL)) →ₗ[↥(OL LL)] TW (RW LL) T,
      Continuous f := fun f => GlobalTheory.T.continuous_linearMap_pi_of_continuous_coord bO (GlobalTheory.T.continuous_padicInt_smul_latB T b) f
  exact continuous_io_smul_of E.tie.io (inclR LL) y _ E.tie.io_π (GlobalTheory.T.exists_pow_inclR_smul_mem' AI s T b y) hlin
