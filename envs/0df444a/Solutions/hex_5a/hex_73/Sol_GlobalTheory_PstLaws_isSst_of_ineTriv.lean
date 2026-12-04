-- Prove2me | solution 1 for GlobalTheory.PstLaws.isSst_of_ineTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:20:32.799119+00:00
-- url     : https://prove2.me/submissions/8f3a3059-0aea-4d74-ac96-ce910aebaed5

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
import Theorems.hex_c6.hex_c2.Thm_GlobalTheory_PstLaws_span_invariants_eq_top
import Theorems.hex_91.hex_3a.Thm_GlobalTheory_PstSst_finrank_dst
import Theorems.hex_8c.hex_e0.Thm_GlobalTheory_Pst_isPst_iff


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
theorem _root_.solution (hV : IsPst P ρ) (hI : IneTriv P ρ) : IsSst P ρ := by
  have := LL.2
  have : FiniteDimensional ℚ_[l] V := Module.Finite.trans ↥LL.1 V
  obtain ⟨_, hdim⟩ := (isPst_iff P ρ).mp hV
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent ↥(MaximalUnramifiedExtension l)
    {y : DpstUr P ρ | ∀ g, actD P ρ g ((toUr P ρ).symm y) = (toUr P ρ).symm y}
  rw [span_invariants_eq_top P ρ hI] at hsp
  have : Finite ↥s := hli.finite
  letI : Fintype ↥s := Fintype.ofFinite _
  let b₀ : Basis ↥s ↥(MaximalUnramifiedExtension l) (DpstUr P ρ) := Basis.mk hli (by rw [Subtype.range_coe, hsp])
  have h1 := GlobalTheory.PstSst.finrank_dst P ρ (b₀.reindex (Fintype.equivFin ↥s)) K le_rfl fun i g _ => by
    rw [Basis.reindex_apply, Basis.mk_apply]
    exact congrArg Subtype.val (hs ((Fintype.equivFin ↥s).symm i).2 g)
  rw [← finrank_eq_card_basis b₀, hdim, ← finrank_mul_finrank ℚ_[l] ↥LL.1 V,
    ← finrank_mul_finrank ℚ_[l] ↥LL.1, mul_assoc] at h1
  rw [IsSst, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left finrank_pos h1
end GlobalTheory.PstLaws
