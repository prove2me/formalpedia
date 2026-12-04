-- Prove2me | solution 1 for UpperTheory.weil_deligne_span_crystalline
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:58:21.962481+00:00
-- url     : https://prove2.me/submissions/bb273d09-5ca5-4b22-8957-8e2e34e5ebaa

import Definitions.hex_85.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiniteCohomology
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Definitions.hex_a3.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfJumpsBdd
import Definitions.hex_d7.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilDeligneSpanCrystalline
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ba.hex_7a.Thm_GlobalTheory_PstLaws_mem_closure_of_isCrys
import Theorems.hex_82.hex_ed.Thm_GlobalTheory_Pst_Dst_resTo_le
import Theorems.hex_9b.hex_db.Thm_GlobalTheory_Pst_mem_Dst_and_monV_eq_zero_iff
import Theorems.hex_60.hex_e0.Thm_GlobalTheory_Pst_wdMk_add
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Pst_wdMk_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain TensorProduct Module GlobalTheory.WeilDeligne GlobalTheory.Pst Polynomial
namespace UpperTheory
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) {K LL : FinExt l} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V] [FiniteDimensional ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V), IsPst P ρ → IsCrys (P.PD K) ρ → Submodule.span ℂ {z : WDSpace P ι ρ | ∃ (x : V ⊗[ℚ_[l]] P.R.B) (y : ↥(Dpst P ρ)), x ∈ Dcris (P.PD K) ρ ∧ (y : V ⊗[ℚ_[l]] Bst P) = crisIncl P ↥LL.1 V x ∧ z = wdMk P ι ρ y} = ⊤ := by
  intro l _ P ι K LL V _ _ _ _ _ ρ hV hc
  have hk := mem_Dst_and_monV_eq_zero_iff l P K LL V ρ
  set S := Submodule.span ℂ {z : WDSpace P ι ρ | ∃ (x : V ⊗[ℚ_[l]] P.R.B) (y : ↥(Dpst P ρ)), x ∈ Dcris (P.PD K) ρ ∧ (y : V ⊗[ℚ_[l]] Bst P) = crisIncl P ↥LL.1 V x ∧ z = wdMk P ι ρ y} with hS
  have key : ∀ (x : V ⊗[ℚ_[l]] Bst P), x ∈ Dpst P ρ → ∃ h : x ∈ Dpst P ρ, wdMk P ι ρ ⟨x, h⟩ ∈ S := by
    intro x hx
    refine AddSubgroup.closure_induction
      (p := fun y _ => ∃ h : y ∈ Dpst P ρ, wdMk P ι ρ ⟨y, h⟩ ∈ S) ?_ ?_ ?_ ?_
      (GlobalTheory.PstLaws.mem_closure_of_isCrys P ρ hV hc x hx)
    · rintro _ ⟨c, s, hs, rfl⟩
      have hsD : s ∈ Dpst P ρ := Dst_resTo_le P ρ le_rfl ((hk s).mpr hs).1
      obtain ⟨x₀, hx₀, e⟩ := hs
      refine ⟨mulV_mem_Dpst P ρ c s hsD, ?_⟩
      have h1 : wdMk P ι ρ ⟨s, hsD⟩ ∈ S := Submodule.subset_span ⟨x₀, ⟨s, hsD⟩, hx₀, e.symm, rfl⟩
      have h2 := S.smul_mem (ι (c : Om l)) h1
      rw [← wdMk_mul] at h2
      exact h2
    · refine ⟨zero_mem _, ?_⟩
      have h1 : wdMk P ι ρ 0 ∈ S := by rw [wdMk_zero]; exact zero_mem _
      exact h1
    · rintro y z _ _ ⟨hy, h1⟩ ⟨hz, h2⟩
      refine ⟨add_mem hy hz, ?_⟩
      have h3 := S.add_mem h1 h2
      rw [← wdMk_add] at h3
      exact h3
    · rintro y _ ⟨hy, h1⟩
      refine ⟨neg_mem hy, ?_⟩
      have h2 := S.smul_mem (ι (((-1 : ↥LL.1) : ↥LL.1) : Om l)) h1
      rw [← wdMk_smul, neg_one_smul] at h2
      exact h2
  rw [eq_top_iff, ← span_wdMk P ι ρ, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact (key x.1 x.2).2
end UpperTheory
