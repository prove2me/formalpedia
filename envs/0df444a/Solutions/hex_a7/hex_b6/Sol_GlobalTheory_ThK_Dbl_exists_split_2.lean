-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:30:30.354225+00:00
-- url     : https://prove2.me/submissions/b3a366aa-79ef-480a-919f-61963be662b0

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_84.hex_e9.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstHecke
import Definitions.hex_5b.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstIdele
import Theorems.hex_d8.hex_7c.Thm_GlobalTheory_ThK_Dbl_finite_badSet
import Theorems.hex_06.hex_a9.Thm_GlobalTheory_ThK_Dbl_splitsFully_of
import Theorems.hex_81.hex_26.Thm_GlobalTheory_ThK_Dbl_conjPrime_ne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c4.hex_1d.Thm_GlobalTheory_IdemSupport_exists_isPrimeIdem
import Theorems.hex_2c.hex_99.Thm_GlobalTheory_IdemSupport_of_isPrimeIdem
import Theorems.hex_c6.hex_01.Thm_GlobalTheory_IdemSupport_place_comp
import Theorems.hex_72.hex_15.Thm_GlobalTheory_IdemSupport_under_cP
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_18.hex_1b.Thm_GlobalTheory_ThK_Dbl_exists_prime_norm
import Theorems.hex_ec.hex_5c.Thm_GlobalTheory_UnitaryHeckeBaseChange_exists_isPrimeIdem
import Theorems.hex_cf.hex_e7.Thm_GlobalTheory_UnitaryHeckeBaseChange_isPlaceIdem_iff
import Theorems.hex_7c.hex_af.Thm_GlobalTheory_UnitaryHeckeBaseChange_of_isPrimeIdem
import Theorems.hex_7d.hex_1c.Thm_GlobalTheory_UnitaryHeckeBaseChange_place_comp
import Theorems.hex_25.hex_bf.Thm_GlobalTheory_UnitaryHeckeBaseChange_under_cP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.UnitaryHeckeBaseChange (toAdele adeleEquiv cP)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (H : GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne) (h : IsCMExt F E σ) [IsGalois ℚ E] (T : Finset (Pl F)) :
    ∃ v ∉ T, SplitsFully E v ∧ ∃ (ε : AF F) (e : AE F E), GlobalTheory.Published.IsPlacesIdem ∅ {v} ε ∧ e * e = e ∧
      e * sigR (AF F) σ e = 0 ∧ e + sigR (AF F) σ e = algebraMap (AF F) (AE F E) ε := by
  obtain ⟨w, hw, hp⟩ := exists_prime_norm H (finite_badSet (E := E) T)
  have he : w.asIdeal.ramificationIdx ℤ = 1 := not_not.1 fun x => hw (Or.inr x)
  obtain ⟨e, f, hi⟩ := GlobalTheory.UnitaryHeckeBaseChange.exists_isPrimeIdem h w
  obtain ⟨i1, i2⟩ := GlobalTheory.UnitaryHeckeBaseChange.of_isPrimeIdem h hi
  refine ⟨_, fun x => hw (Or.inl x), splitsFully_of he hp, ?_⟩
  rcases hi with ⟨⟨⟨h1, h2, v, ε, hε, h3⟩, -⟩, rfl⟩ | ⟨rfl, -⟩
  · have hv : w.under (𝓞 F) = v := by
      by_contra hv
      exact one_ne_zero ((i2.2.1 w rfl).symm.trans
        ((congrArg (fun z => (toAdele F E z).2 w) h3).trans ((GlobalTheory.UnitaryHeckeBaseChange.place_comp hε).2.2 w hv)))
    obtain ⟨j0, j1, j2⟩ := (GlobalTheory.UnitaryHeckeBaseChange.isPlaceIdem_iff v ε).1 hε
    exact ⟨ε, e, ⟨fun _ x => absurd x (Finset.notMem_empty _), fun u _ => congrFun j0 u,
      fun u x => j1 u ((Finset.mem_singleton.1 x).trans hv), fun u x => j2 u fun y => x (Finset.mem_singleton.2 (y.trans hv.symm))⟩,
      h1, h2, h3⟩
  · exact absurd ((i2.2.1 _ (GlobalTheory.UnitaryHeckeBaseChange.under_cP h w)).symm.trans (i1.2.2 _ (conjPrime_ne h he hp))) one_ne_zero
end GlobalTheory.ThK.Dbl
