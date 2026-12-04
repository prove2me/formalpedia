-- Prove2me | solution 1 for Bridge.exists_power_series_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:49:52.296629+00:00
-- url     : https://prove2.me/submissions/afd8666b-2d2b-4338-95f8-df1e7b64d36e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Theorems.hex_94.hex_2b.Thm_P2M_Bridge_TateSpanAlt_reduction__368518524984

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.MemLoc
open scoped Formalism.Per
namespace Bridge
theorem _root_.solution : ∀ (l : ℕ) [inst : Fact (Nat.Prime l)] (P : Formalism.BasicNotions.LocPrime l) (AI : Formalism.BasicNotions.LocAinf l P) (T : Formalism.BasicNotions.LocTied l P AI) (K LL : Formalism.BasicNotions.Loc.FinExt l) (s : ℕ) (ι : ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K)) →ₐ[ℚ_[l]] P.R.BdR), ∃ (ev : PowerSeries ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K)) →+* P.R.BdR), (∀ (f : PowerSeries ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) (M : ℕ), HSub.hSub (α := P.R.BdR) (β := P.R.BdR) (DFunLike.coe (β := fun (x : PowerSeries ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) ↦ P.R.BdR) ev f : P.R.BdR) (∑ k ∈ Finset.range M, HMul.hMul (α := P.R.BdR) (DFunLike.coe (α := ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) (β := fun (x : ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) ↦ P.R.BdR) ι (DFunLike.coe (F := LinearMap (R := ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) (RingHom.id ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) (PowerSeries ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) (β := fun (x : PowerSeries ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) ↦ ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) (PowerSeries.coeff k) f : ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) : P.R.BdR) (GlobalTheory.NL.tS P s ^ k) : P.R.BdR) ∈ (P.PD K).Fil M.cast) ∧ (∀ (f : PowerSeries ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) (M : ℕ), Membership.mem (α := P.R.BdR) ((P.PD K).Fil M.cast) (DFunLike.coe (β := fun (x : PowerSeries ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) ↦ P.R.BdR) ev f : P.R.BdR) ↔ HPow.hPow (α := PowerSeries ↥(LL.val (p := fun (K : IntermediateField ℚ_[l] (Formalism.BasicNotions.Loc.Om l)) ↦ FiniteDimensional ℚ_[l] ↥K))) PowerSeries.X M ∣ f) ∧ IsUnit (GlobalTheory.NL.tS P s) ∧ (∀ (a : ℤ) (b : P.R.BdR), GlobalTheory.NL.tS P s * b ∈ (P.PD K).Fil (a + OfNat.ofNat 1) ↔ b ∈ (P.PD K).Fil a) ∧ ∀ (b : P.R.BdR), (∀ (a : ℤ), b ∈ (P.PD K).Fil a) → b = OfNat.ofNat 0 := by
  intro l _ P AI T K LL s ι
  have h1 := (P.PD K).mem_filtration_one
  have h2 := (P.PD K).not_mem_filtration_two
  rw [P.PD_ι, P.period_datum_t_eq] at h1 h2
  exact Bridge.TateSpanAlt.reduction' l P AI T K LL s ι h1 h2
end Bridge
