-- Prove2me | solution 1 for GlobalTheory.PstLaws.isCrys_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:35:24.096596+00:00
-- url     : https://prove2.me/submissions/9f5c3e2c-d712-4fc1-91dd-024874afd4f1

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonVEqZeroIffMemRangeCrisIncl
import Definitions.hex_f8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureMulVOfFinrankEq
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSstResToOfIsPst
import Definitions.hex_ed.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalClosureZpowersSupInertia
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Theorems.hex_5a.hex_73.Thm_GlobalTheory_PstLaws_isSst_of_ineTriv
import Theorems.hex_93.hex_97.Thm_GlobalTheory_PstLaws_isCrys_of_isSst
import Theorems.hex_97.hex_14.Thm_GlobalTheory_PstLaws_monV_eq_zero_of_isCrys
import Theorems.hex_a0.hex_c9.Thm_GlobalTheory_PstLaws_ineTriv_of_isCrys

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstLaws
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l) {K LL : FinExt l} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V)
variable [FiniteDimensional ↥LL.1 V]
namespace GlobalTheory.PstLaws
theorem _root_.solution (hV : IsPst P ρ) : IsCrys (P.PD K) ρ ↔ monD P ρ = 0 ∧ IneTriv P ρ :=
  ⟨fun hc => ⟨LinearMap.ext fun x => Subtype.ext (monV_eq_zero_of_isCrys P ρ hV hc x x.2),
      ineTriv_of_isCrys P ρ hV hc⟩,
    fun h => isCrys_of_isSst P ρ (isSst_of_ineTriv P ρ hV h.2) fun x hx =>
      congrArg Subtype.val (LinearMap.congr_fun h.1 ⟨x, hx⟩)⟩
end GlobalTheory.PstLaws
