-- Prove2me | solution 1 for GlobalTheory.GridWeil.isSBHalf_cosInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:28:43.333518+00:00
-- url     : https://prove2.me/submissions/65640802-4595-406f-b2ab-0ef851180ccf

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_aa.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterTrivialBaseFiniteIdeles
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Theorems.hex_ae.hex_a4.Thm_GlobalTheory_GridWeil_exists_nsmul_hatMx
import Theorems.hex_99.hex_7c.Thm_GlobalTheory_GridWeil_exists_nsmul_latO
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_5b.hex_df.Thm_GlobalTheory_ChiGrid_homLat_fg
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_PlaceIdem_adele_ext
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridWeil
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.GridWeil
theorem _root_.solution (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) {𝔪 : Ideal (𝓞 D.host.E)} (h𝔪 : 𝔪 ≠ ⊥)
    {e : AE D} (he : e * e = e) (hinf : infPart D e = 0) (κ : Cos ΛS ΛT 𝔪) :
    IsSBHalf e (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) fun _ => True)
      (cosInd e κ) := by
  obtain ⟨K, hK, h1⟩ := exists_nsmul_hatMx hS.1 hT.1 (homLat ΛS ΛT) (Module.Finite.iff_fg.1 (homLat_fg hS.1 hT.1.fg))
  obtain ⟨K', hK', h2⟩ := exists_nsmul_latO (T := T) (ΛT := ΛT) hS h𝔪
  have hne : ∀ t, cosInd e κ t ≠ 0 → t ∈ cosSet e κ := fun t ht => Set.mem_of_indicator_ne_zero ht
  refine ⟨fun t ht => (hne t ht).1, K * K', mul_pos hK hK', fun u hu hu' t => ?_, fun t ht => ?_⟩
  · have hm : (K * K') • u ∈ hatMx (𝔪 • homLat ΛS ΛT) := by
      rw [mul_smul]; exact nsmul_mem (h2 u hu) K
    have hh : IsHalf e (t + (K * K') • u) ↔ IsHalf e t := by
      rw [GlobalTheory.PlaceModel.isHalf_iff, GlobalTheory.PlaceModel.isHalf_iff]
      exact add_mem_cancel_right (nsmul_mem ((GlobalTheory.PlaceModel.isHalf_iff S T).1 hu') _)
    have hiff : t + (K * K') • u ∈ cosSet e κ ↔ t ∈ cosSet e κ := by
      refine and_congr hh (exists_congr fun x₀ => and_congr_right fun _ => ?_)
      rw [add_sub_right_comm]
      exact add_mem_cancel_right hm
    unfold cosInd
    by_cases ht : t ∈ cosSet e κ
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hiff.2 ht)]
      rfl
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem fun h => ht (hiff.1 h)]
  · obtain ⟨-, x₀, -, h⟩ := hne t ht
    have a1 := h1 _ (AddSubgroup.closure_mono (by
      rintro _ ⟨α, hα, x, hx, rfl⟩
      exact ⟨α, hα, x, Submodule.smul_le_right hx, rfl⟩) h)
    have a2 := GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ e
      (GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← RingHom.map_mul, he])) _
      (h1 _ (AddSubgroup.subset_closure ⟨1, one_mem (Formalism.UG.intAd D.host.F), x₀.1, x₀.2, rfl⟩))
    have e1 : e • (x₀ : Matrix (Fin T.rank) (Fin S.rank) D.host.E).map (incA D) =
        e • (Matrix.of fun i j => (pairA D.host.F 0 1) ⊗ₜ[D.host.F] x₀.1 i j : WO S T) := by
      ext i j
      show e * _ = e * _
      refine GlobalTheory.SplitScalar.adele_ext (by rw [RingHom.map_mul, RingHom.map_mul, hinf, zero_mul, zero_mul]) ?_
      rw [RingHom.map_mul, RingHom.map_mul]
      rfl
    rw [smul_comm, ← e1] at a2
    have a3 := add_mem a1 a2
    rw [← nsmul_add, sub_add_cancel] at a3
    rw [mul_comm, mul_smul]
    exact nsmul_mem a3 _
end GlobalTheory.GridWeil
