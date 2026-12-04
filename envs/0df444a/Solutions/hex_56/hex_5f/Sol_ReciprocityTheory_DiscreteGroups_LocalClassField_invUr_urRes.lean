-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.invUr_urRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:22.31198+00:00
-- url     : https://prove2.me/submissions/cecf00b3-b6cb-43a0-9d3a-87f7a7ff7686

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_cb.hex_4d.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InflationH2InjectiveOfSameRamification
import Definitions.hex_01.hex_02.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_InvRes
import Theorems.hex_99.hex_38.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_conn_trivPull
import Theorems.hex_24.hex_9c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_cocycle_pow
import Theorems.hex_b0.hex_b0.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_vLayerMap_urRes
import Theorems.hex_ad.hex_8d.Thm_ReciprocityTheory_Coh_Cx_H_ind
import Theorems.hex_a7.hex_90.Thm_ReciprocityTheory_Coh_Cx_cls_congr
import Theorems.hex_7d.hex_39.Thm_ReciprocityTheory_Coh_Cx_exists_cls
import Theorems.hex_9f.hex_ec.Thm_ReciprocityTheory_Coh_LongExactSequenceMaps_cls_congr
import Theorems.hex_01.hex_e2.Thm_ReciprocityTheory_Coh_ProjectiveLinePlaces_cls_congr
import Theorems.hex_6a.hex_12.Thm_ReciprocityTheory_Coh_admissibility_holds
import Theorems.hex_61.hex_13.Thm_ReciprocityTheory_Coh_lES_holds
import Theorems.hex_b7.hex_49.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_admissible_int_rat_sequence
import Theorems.hex_e9.hex_25.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_conn_int_rat_bijective
import Theorems.hex_72.hex_2d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_eLK_mul_fLK_eq_degLK
import Theorems.hex_3c.hex_e6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_invUr_eq
import Theorems.hex_d0.hex_cd.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_qK_eq_pow_fLK
import Theorems.hex_85.hex_a6.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_resGK_frobK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (hK : FiniteDimensional ℚ_[p] K) (hL : FiniteDimensional ℚ_[p] L) (h : K ≤ L)
    (P : Pair (urT p K) (urT p L)) (hφ : ∀ σ : GK p L, P.φ (QuotientGroup.mk σ) = QuotientGroup.mk (resGK h σ))
    (hu : ∀ x, (P.u x).1 = x.1) (x : (urT p K).H 2) :
    invUr p L (P.hom.H 2 x) = degLK p K L • invUr p K x := by
  obtain ⟨⟨δ, hδ, -⟩, -⟩ := lES_holds ℤ _ _ _ _ _
    (admissibility_holds ℤ (GalLK p K (MaximalUnramifiedExtension p K)) _ _ _ _ _ (admissible_int_rat_sequence (GalLK p K (MaximalUnramifiedExtension p K))))
  obtain ⟨⟨δ', hδ', -⟩, -⟩ := lES_holds ℤ _ _ _ _ _
    (admissibility_holds ℤ (GalLK p L (MaximalUnramifiedExtension p L)) _ _ _ _ _ (admissible_int_rat_sequence (GalLK p L (MaximalUnramifiedExtension p L))))
  obtain ⟨c, hc⟩ := (conn_int_rat_bijective _ δ hδ 1 one_pos).2 ((vLayer p K (MaximalUnramifiedExtension p K)).hom.H 2 x)
  obtain ⟨χ, hχ, rfl⟩ := Cx.exists_cls c
  have h1 := invUr_eq hK δ hδ x χ hχ hc.symm
  have hv : (vLayer p L (MaximalUnramifiedExtension p L)).hom.H 2 (P.hom.H 2 x) =
      (eLK p K L : ℤ) • (trivPull P.φ P.φ_cont ℤ).hom.H 2 ((vLayer p K (MaximalUnramifiedExtension p K)).hom.H 2 x) := by
    induction x using Cx.H_ind with
    | h z hz =>
      refine Cx.cls_congr _ _ (Subtype.ext (funext fun g => ?_))
      exact vLayerMap_urRes hK hL h _ _ (hu _)
  have hn := conn_trivPull P.φ P.φ_cont δ δ' hδ hδ' 1 (Cx.cls _ 1 χ hχ)
  rw [← hc] at hv
  have hd : (trivRep (GalLK p L (MaximalUnramifiedExtension p L)) QZ).coch.d 1
      ((eLK p K L : ℤ) • (trivPull P.φ P.φ_cont QZ).hom.f 1 χ) = 0 := by
    rw [map_smul, ← Cx.Hom.comm, hχ, map_zero, smul_zero]
  have h2 := invUr_eq hL δ' hδ' (P.hom.H 2 x) ((eLK p K L : ℤ) • (trivPull P.φ P.φ_cont QZ).hom.f 1 χ) hd
    (hv.trans ((congrArg ((eLK p K L : ℤ) • ·) hn.symm).trans (map_smul (δ' 1) _ _).symm))
  have h3 : ((eLK p K L : ℤ) • (trivPull P.φ P.φ_cont QZ).hom.f 1 χ).1 ![frobLK p L (MaximalUnramifiedExtension p L)] =
      eLK p K L • χ.1 ![P.φ (frobLK p L (MaximalUnramifiedExtension p L))] := by
    refine Eq.trans ?_ (natCast_zsmul _ _)
    refine congrArg ((eLK p K L : ℤ) • ·) (congrArg χ.1 (funext fun i => ?_))
    fin_cases i
    rfl
  have h4 : P.φ (frobLK p L (MaximalUnramifiedExtension p L)) = frobLK p K (MaximalUnramifiedExtension p K) ^ fLK p K L :=
    (hφ _).trans (resGK_frobK L hK hL h (qK_eq_pow_fLK p hL h))
  rw [h2, h3, h4, cocycle_pow χ hχ, h1, ← eLK_mul_fLK_eq_degLK p hL h]
  exact (mul_smul (eLK p K L) (fLK p K L) (χ.1 ![frobLK p K (MaximalUnramifiedExtension p K)] : QZ)).symm
end ReciprocityTheory.DiscreteGroups.LocalClassField
