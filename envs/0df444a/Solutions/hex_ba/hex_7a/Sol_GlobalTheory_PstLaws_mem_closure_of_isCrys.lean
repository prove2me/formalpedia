-- Prove2me | solution 1 for GlobalTheory.PstLaws.mem_closure_of_isCrys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:10:41.529327+00:00
-- url     : https://prove2.me/submissions/118c3af1-e909-4ea8-aace-d9e97c8287ed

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
import Theorems.hex_c9.hex_96.Thm_GlobalTheory_PstLaws_finrank_map_crisIncl
import Theorems.hex_9b.hex_db.Thm_GlobalTheory_Pst_mem_Dst_and_monV_eq_zero_iff
import Theorems.hex_4b.hex_70.Thm_GlobalTheory_Pst_mem_closure_mulV_of_finrank_eq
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
    (hx : x ∈ Dpst P ρ) : x ∈ AddSubgroup.closure {y | ∃ (c : ↥(MaximalUnramifiedExtension l)) (s : V ⊗[ℚ_[l]] Bst P),
      s ∈ (Dcris (P.PD K) ρ).map (crisIncl P ↥LL.1 V) ∧ y = mulV P ↥LL.1 V c s} := by
  have hk := mem_Dst_and_monV_eq_zero_iff l P K LL V ρ
  refine mem_closure_mulV_of_finrank_eq l P K LL V ρ hV _ (fun y hy => ((hk y).mpr hy).1)
    (fun c hc y hy => (hk _).mp ⟨(mem_Dst P ρ).mpr fun g => ?_, ?_⟩)
    ((finrank_map_crisIncl P ρ).trans hc) x hx
  · rw [← End.mul_apply, stRep_mulV P ρ g c c (mem_GK.mp g.2 _ hc), End.mul_apply,
      (mem_Dst P ρ).mp ((hk y).mpr hy).1 g]
  · rw [← End.mul_apply, monV_mulV, End.mul_apply, ((hk y).mpr hy).2, map_zero]
end GlobalTheory.PstLaws
