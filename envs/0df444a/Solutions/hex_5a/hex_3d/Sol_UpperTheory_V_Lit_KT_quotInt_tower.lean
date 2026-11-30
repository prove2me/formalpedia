-- Prove2me | solution 1 for UpperTheory.V.Lit.KT.quotInt_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:54:15.774013+00:00
-- url     : https://prove2.me/submissions/b69024cc-0984-48ea-9789-62db8a33f63d

import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolMap
import Definitions.hex_36.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripIm
import Definitions.hex_0e.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_TailFin
import Definitions.hex_46.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_FdNull
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_FdCount
import Definitions.hex_1d.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_VolumeOpenPosUpperHalfPlane
import Definitions.hex_9e.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetAdjQuot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open MeasureTheory Set UpperHalfPlane CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ENNReal
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.KT
namespace UpperTheory.V.Lit.KT
theorem _root_.solution {H K : Subgroup SL(2, ℤ)} (hle : H ≤ K) [H.FiniteIndex] (φ : ℍ → ℂ)
    (hφ : ∀ γ ∈ K, ∀ z, φ (γ • z) = φ z) : quotInt H φ = (H.relIndex K : ℂ) * quotInt K φ := by
  haveI : K.FiniteIndex := Subgroup.finiteIndex_of_le hle
  haveI : Fintype (SL(2, ℤ) ⧸ H) := Fintype.ofFinite _
  haveI : Fintype (SL(2, ℤ) ⧸ K) := Fintype.ofFinite _
  haveI : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
  let F : SL(2, ℤ) → ℂ := fun γ => ∫ z in ModularGroup.fd, φ (γ⁻¹ • z)
  have hF : ∀ a b : SL(2, ℤ), (a : SL(2, ℤ) ⧸ K) = b → F a = F b := fun a b h => by
    simp only [F]
    congr 1
    funext z
    rw [← hφ _ (QuotientGroup.eq.1 h) (b⁻¹ • z), smul_smul, mul_inv_cancel_right]
  let e := Subgroup.quotientEquivProdOfLE hle
  have h1 : ∀ q : SL(2, ℤ) ⧸ H, F q.out = F (e q).1.out := fun q => by
    refine hF _ _ ?_
    rw [QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  simp only [quotInt, finsum_eq_sum_of_fintype]
  change ∑ q : SL(2, ℤ) ⧸ H, F q.out = _ * ∑ q : SL(2, ℤ) ⧸ K, F q.out
  simp only [h1]
  rw [e.sum_comp (fun x => F x.1.out), Fintype.sum_prod_type, Finset.mul_sum]
  simp [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
end UpperTheory.V.Lit.KT
