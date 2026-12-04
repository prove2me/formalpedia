-- Prove2me | solution 1 for GlobalTheory.PstLaws.monV_eq_zero_of_isCrys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:44:20.563596+00:00
-- url     : https://prove2.me/submissions/e271a354-8c99-4850-a0d6-224604fe3f6e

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
import Theorems.hex_ba.hex_7a.Thm_GlobalTheory_PstLaws_mem_closure_of_isCrys
import Theorems.hex_9b.hex_db.Thm_GlobalTheory_Pst_mem_Dst_and_monV_eq_zero_iff
import Theorems.hex_a7.hex_7d.Thm_GlobalTheory_Pst_monV_mulV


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
theorem _root_.solution (hV : IsPst P ρ) (hc : IsCrys (P.PD K) ρ) (x : V ⊗[ℚ_[l]] Bst P)
    (hx : x ∈ Dpst P ρ) : monV P ↥LL.1 V x = 0 := by
  have hk := mem_Dst_and_monV_eq_zero_iff l P K LL V ρ
  refine AddSubgroup.closure_induction (p := fun y _ => monV P ↥LL.1 V y = 0) ?_ (map_zero _) ?_ ?_
    (mem_closure_of_isCrys P ρ hV hc x hx)
  · rintro _ ⟨c, s, hs, rfl⟩
    rw [← End.mul_apply, monV_mulV, End.mul_apply, ((hk s).mpr hs).2, map_zero]
  · intro y z _ _ hy hz; rw [map_add, hy, hz, add_zero]
  · intro y _ hy; rw [map_neg, hy, neg_zero]
end GlobalTheory.PstLaws
