-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SemilocMaxIdeals_proof_d3def448e861
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:23:28.757446+00:00
-- url     : https://prove2.me/submissions/8c482248-025b-462a-a7bf-a4d5f36c9edc

import Mathlib
import Definitions.hex_74.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocMaxIdeals
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StFibreOverFinite
import Definitions.hex_d6.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocIntegral
import Definitions.hex_04.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsLocRingDimOne
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_7d.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemilocMaxIdeals
import Theorems.hex_84.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocMaxIdeals_fracHom_ne_zero_e8d84d906420
import Theorems.hex_d7.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocMaxIdeals_exists_frac_7b843acc1ee2
import Theorems.hex_02.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocMaxIdeals_isUnit_of_83bfca58eca3
import Theorems.hex_a2.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocMaxIdeals_le_of_semiMaxIdeal_le_1e782bbf5444
import Theorems.hex_b8.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocMaxIdeals_isLocalization_64f7f4899928
import Theorems.hex_1f.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocMaxIdeals_exists_eq_of_isMaximal_8f112829d4e5
import Theorems.hex_3b.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Inter_locToSemiloc_coe_05d28c336456


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 IndefiniteRowSideFullHecke.Inter
open SemilocMaxIdeals regularityLocalFlat_holds
namespace GroundTheory.Heights₂.Heights.Inter
namespace SemilocMaxIdeals
theorem _root_.solution (hFin : FibreOverFinite.Statement) (hInc : FibreIncomp.Statement)
    (hInt : SemilocIntegral.Statement) (hDim : LocRingDimOne.Statement) : SemilocMaxIdeals.Statement := by
  intro K _ ι _ K' _ ι' _ κ v P' n s α W hv hP' hZ hs hsP hW
  have := hP'.2.1.1
  have hfin := hFin K ι K' ι' κ v P' n s α W hv hP' hZ hs hsP hW
  have h𝒲 : ∀ W' ∈ fibreOver v P' W, IsMultiProjPrime W' ∧ P' ≤ W' := fun W' h => ⟨h.1, h.2.1⟩
  have hcov : ∀ M : Ideal (semiLocRing P' (fibreOver v P' W)), M.IsMaximal →
      ∃ (W' : Ideal (MRing ι')) (hW' : W' ∈ fibreOver v P' W), ∀ [IsLocalRing (locRing P' W')],
        M = semiMaxIdeal P' (fibreOver v P' W) W' hW' := by
    intro M hM
    rcases (fibreOver v P' W).eq_empty_or_nonempty with he | hne
    · exfalso
      have hfield : IsField (semiLocRing P' (fibreOver v P' W)) := by
        refine ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩, mul_comm, fun {b} hb0 => ?_⟩
        obtain ⟨u, w, a, hu, hw, hwP, hwW, hb⟩ := exists_frac P' _ (fun W' h => (h𝒲 W' h).1.1) b
        have huP : u ∉ P' := by
          intro huP
          rw [(fracHom_eq_zero_iff (P := P')).mpr huP] at hb
          exact hb0 (Subtype.ext ((mul_eq_zero.mp hb).resolve_right (fracHom_ne_zero P' hwP)))
        exact (isUnit_of P' _ b hu hw huP (by simp [he]) hb).exists_right_inv
      have := imageZ_isPrime_of_prime v P'
      let := (locToSemiloc hv P' W).toAlgebra
      have := hInt K ι K' ι' κ v P' n s α W hv hP' hZ hs hsP hW
      have hinj : Function.Injective (algebraMap (locRing (imageZ v P') W) (semiLocRing P' (fibreOver v P' W))) := by
        intro x y hxy
        have := congrArg Subtype.val hxy
        rw [RingHom.algebraMap_toAlgebra, locToSemiloc_coe, locToSemiloc_coe] at this
        exact Subtype.ext ((fracMapZ v P').injective this)
      have hd := (hDim K ι (imageZ v P') s α W hZ.2.1 hs hsP hW).2.2
      rw [ringKrullDim_eq_zero_of_isField (isField_of_isIntegral_of_isField hinj hfield)] at hd
      exact zero_ne_one hd
    · exact exists_eq_of_isMaximal hfin h𝒲 hne M hM
  refine ⟨fun W' hW' _ => ⟨?_, isLocalization (P := P') hfin h𝒲 hW'⟩, ?_, hcov⟩
  swap
  · intro W₁ W₂ h₁ h₂ _ _ he
    have := (h𝒲 W₁ h₁).1.1
    have := (h𝒲 W₂ h₂).1.1
    exact le_antisymm (le_of_semiMaxIdeal_le (P := P') hfin h𝒲 h₁ h₂ he.le)
      (le_of_semiMaxIdeal_le (P := P') hfin h𝒲 h₂ h₁ he.ge)
  have := (h𝒲 W' hW').1.1
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _
    (Ideal.IsPrime.ne_top (semiMaxIdeal.isPrime P' (fibreOver v P' W) W' hW'))
  obtain ⟨W₂, h₂, hM₂⟩ := hcov M hM
  have := (h𝒲 W₂ h₂).1.1
  have := isLocalRing (h𝒲 W₂ h₂).2
  have e : M = semiMaxIdeal P' (fibreOver v P' W) W₂ h₂ := hM₂
  have hW₂ : W' = W₂ := hInc K ι K' ι' κ v P' n s α W hv hP' hZ hs hsP hW W' W₂ hW' h₂
    (le_of_semiMaxIdeal_le hfin h𝒲 hW' h₂ (hle.trans e.le))
  subst hW₂
  rw [e] at hM
  exact hM
end SemilocMaxIdeals
end GroundTheory.Heights₂.Heights.Inter
