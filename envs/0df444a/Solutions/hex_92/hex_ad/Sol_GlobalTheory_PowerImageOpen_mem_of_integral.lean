-- Prove2me | solution 1 for GlobalTheory.PowerImageOpen.mem_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:20:11.705365+00:00
-- url     : https://prove2.me/submissions/adee6785-2755-4cb3-9907-49e088e53a74

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_a2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfBounded
import Theorems.hex_60.hex_f8.Thm_GlobalTheory_PowerImageOpen_padicInt_mem_range
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter
open GlobalTheory GlobalTheory.PowerImageOpen
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  {O : Type} [CommRing O] [Algebra O LL]
namespace GlobalTheory.PowerImageOpen
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
    [IsModuleTopology ℚ_[l] LL] [IsTopologicalRing LL]
    (ho : IsOpen (Set.range (algebraMap O LL))) (x : LL)
    (hx : ((algebraMap ℚ_[l] LL).comp (algebraMap ℤ_[l] ℚ_[l])).IsIntegralElem x) :
    x ∈ Set.range (algebraMap O LL) := by
  have hinj : Function.Injective (algebraMap O LL) := IsFractionRing.injective O LL
  have hf : ∀ z : ℤ_[l], ((algebraMap ℚ_[l] LL).comp (algebraMap ℤ_[l] ℚ_[l])) z ∈ (algebraMap O LL).range :=
    fun z => padicInt_mem_range ho z
  let e₁ : O ≃+* (algebraMap O LL).range :=
    RingEquiv.ofBijective (algebraMap O LL).rangeRestrict
      ⟨fun a b hab => hinj (congrArg Subtype.val hab), (algebraMap O LL).rangeRestrict_surjective⟩
  let g : ℤ_[l] →+* O := e₁.symm.toRingHom.comp (((algebraMap ℚ_[l] LL).comp (algebraMap ℤ_[l] ℚ_[l])).codRestrict _ hf)
  have hg : (algebraMap O LL).comp g = (algebraMap ℚ_[l] LL).comp (algebraMap ℤ_[l] ℚ_[l]) := by
    ext z
    exact congrArg Subtype.val
      (e₁.apply_symm_apply (((algebraMap ℚ_[l] LL).comp (algebraMap ℤ_[l] ℚ_[l])).codRestrict _ hf z))
  obtain ⟨p, hpm, hp⟩ := hx
  have hint : IsIntegral O x := ⟨p.map g, hpm.map g, by rw [Polynomial.eval₂_map, hg]; exact hp⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := LL)).1 hint
  exact ⟨y, hy⟩
end GlobalTheory.PowerImageOpen
