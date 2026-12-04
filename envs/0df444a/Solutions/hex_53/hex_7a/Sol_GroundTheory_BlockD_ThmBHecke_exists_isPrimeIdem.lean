-- Prove2me | solution 1 for GroundTheory.BlockD.ThmBHecke.exists_isPrimeIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:46.882401+00:00
-- url     : https://prove2.me/submissions/07549005-11b9-40bb-a179-0fff16fac977

import Mathlib
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Definitions.hex_42.hex_0b.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeIdem
import Theorems.hex_e8.hex_3a.Thm_GroundTheory_BlockD_ThmBHecke_idemAt_fst
import Theorems.hex_9e.hex_4e.Thm_GroundTheory_BlockD_ThmBHecke_idemAt_snd_self
import Theorems.hex_5c.hex_66.Thm_GroundTheory_BlockD_ThmBHecke_idemAt_snd_of_ne
import Theorems.hex_84.hex_c3.Thm_GroundTheory_BlockD_ThmBHecke_idemAt_mul_self
import Theorems.hex_f7.hex_a0.Thm_GroundTheory_BlockD_ThmBHecke_adele_fst_mul
import Theorems.hex_b6.hex_0b.Thm_GroundTheory_BlockD_ThmBHecke_adele_snd_mul
import Theorems.hex_70.hex_b7.Thm_GroundTheory_BlockD_ThmBHecke_adele_fst_add
import Theorems.hex_a0.hex_3c.Thm_GroundTheory_BlockD_ThmBHecke_adele_snd_add
import Theorems.hex_68.hex_51.Thm_GroundTheory_BlockD_ThmBHecke_isPlaceIdem_placeIdem
import Theorems.hex_29.hex_3f.Thm_GroundTheory_BlockD_ThmBHecke_adeleMap_snd_apply
import Theorems.hex_77.hex_6a.Thm_GroundTheory_BlockD_ThmBHecke_adeleMap_fst_of_isPlaceIdem
import Theorems.hex_8c.hex_3a.Thm_GroundTheory_BlockD_ThmBHecke_adeleMap_snd_of_isPlaceIdem
import Theorems.hex_fd.hex_91.Thm_GroundTheory_BlockD_ThmBHecke_char_of_adeleEquiv_eq_idemAt
import Theorems.hex_98.hex_38.Thm_GroundTheory_BlockD_ThmBHecke_cA_algebraMap
import Theorems.hex_e9.hex_61.Thm_GroundTheory_BlockD_ThmBHecke_cA_cA
import Theorems.hex_51.hex_f1.Thm_GroundTheory_BlockD_ThmBHecke_exists_eq_algebraMap_of_cA_eq
import Theorems.hex_1c.hex_de.Thm_GroundTheory_BlockD_ThmBHecke_adeleEquiv_injective
import Theorems.hex_50.hex_9b.Thm_GroundTheory_BlockD_ThmBHecke_adeleEquiv_algebraMap
import Theorems.hex_81.hex_19.Thm_GroundTheory_BlockD_ThmBHecke_coe_ideleEquiv
import Theorems.hex_de.hex_74.Thm_GroundTheory_BlockD_ThmBHecke_coe_ideleEquiv_symm
import Theorems.hex_1d.hex_2e.Thm_GroundTheory_Global_AdeleBaseChange_adeleMap_injective
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.BlockD.ThmBHecke.coe_ideleEquiv
attribute [local simp] GroundTheory.BlockD.ThmBHecke.coe_ideleEquiv_symm
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


attribute [local simp] GroundTheory.BlockD.ThmBHecke.idemAt_fst
attribute [local simp] GroundTheory.BlockD.ThmBHecke.idemAt_snd_self

set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped TensorProduct NumberField.AdeleRing
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  GroundTheory.Global.SemiLocal
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.ThmBHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GroundTheory.BlockD.ThmBHecke
theorem _root_.solution {σ : E →ₐ[F] E} (hσ : IsCMExt F E σ) (P : HeightOneSpectrum (𝓞 E)) :
    ∃ f, IsPrimeIdem σ P ((adeleEquiv F E).symm (idemAt P)) f := by
  set e := (adeleEquiv F E).symm (idemAt P) with he
  have heP : adeleEquiv F E e = idemAt P := by rw [he, AlgEquiv.apply_symm_apply]
  set v := below F P with hv
  set ε := placeIdem v with hεdef
  have hε : IsPlaceIdem F v ε := isPlaceIdem_placeIdem v
  have hchar := char_of_adeleEquiv_eq_idemAt heP
  have he2 : e * e = e := adeleEquiv_injective (by rw [map_mul, heP, idemAt_mul_self])
  have hPε : idemAt P * adeleMap F E ε = idemAt P := by
    refine Prod.ext (by change (idemAt P).1 * (adeleMap F E ε).1 = (idemAt P).1; rw [idemAt_fst, zero_mul])
      (FiniteAdeleRing.ext (K := E) fun w ↦ ?_)
    change (idemAt P).2 w * (adeleMap F E ε).2 w = (idemAt P).2 w
    by_cases hw : w = P
    · subst hw
      rw [adeleMap_snd_of_isPlaceIdem hε, if_pos hv.symm, mul_one]
    · rw [idemAt_snd_of_ne hw, zero_mul]
  have heε : e * algebraMap (AF F) (AE F E) ε = e :=
    adeleEquiv_injective (by rw [map_mul, adeleEquiv_algebraMap, heP, hPε])
  by_cases hB : ∃ Q : HeightOneSpectrum (𝓞 E), Q ≠ P ∧ below F Q = v
  ·
    obtain ⟨Q, hQP, hQv⟩ := hB
    set g := cA σ e with hg
    have hgε : g * algebraMap (AF F) (AE F E) ε = g := by
      rw [hg, ← cA_algebraMap (σ := σ), ← map_mul, heε]
    have hgfst : (adeleEquiv F E g).1 = 0 := by
      have h := congrArg (fun b : 𝔸[E] ↦ b.1) (congrArg (adeleEquiv F E) hgε)
      simp only [map_mul, adeleEquiv_algebraMap] at h
      change (adeleEquiv F E g).1 * (adeleMap F E ε).1 = _ at h
      rw [adeleMap_fst_of_isPlaceIdem hε, mul_zero] at h
      exact h.symm
    have hgsnd : ∀ w, below F w ≠ v → (adeleEquiv F E g).2 w = 0 := by
      intro w hw
      have h := congrArg (fun b : 𝔸[E] ↦ b.2 w) (congrArg (adeleEquiv F E) hgε)
      simp only [map_mul, adeleEquiv_algebraMap] at h
      change (adeleEquiv F E g).2 w * (adeleMap F E ε).2 w = _ at h
      rw [adeleMap_snd_of_isPlaceIdem hε, if_neg hw, mul_zero] at h
      exact h.symm

    have hprod : e * g = 0 := by
      obtain ⟨b, hb⟩ := exists_eq_algebraMap_of_cA_eq hσ (z := e * g)
        (by rw [map_mul, hg, cA_cA hσ, mul_comm])
      have himg : adeleEquiv F E (e * g) = adeleMap F E b := by rw [hb, adeleEquiv_algebraMap]
      have hbv : b.2 v = 0 := by
        have h := congrArg (fun c : 𝔸[E] ↦ c.2 Q) himg
        rw [map_mul, adele_snd_mul, heP, idemAt_snd_of_ne hQP, zero_mul, adeleMap_snd_apply] at h
        have h' : b.2 (below F Q) = 0 := (map_eq_zero_iff _ (completionMap _ _).injective).1 h.symm
        rwa [hQv] at h'
      refine (map_eq_zero_iff _ adeleEquiv_injective).1 ?_
      refine Prod.ext ?_ (FiniteAdeleRing.ext (K := E) fun w ↦ ?_)
      · rw [map_mul, adele_fst_mul, heP, idemAt_fst, zero_mul]
        rfl
      · change (adeleEquiv F E (e * g)).2 w = 0
        by_cases hw : w = P
        · subst hw
          rw [himg, adeleMap_snd_apply]
          have : b.2 (below F w) = 0 := hbv
          rw [this, map_zero]
        · rw [map_mul, adele_snd_mul, heP, idemAt_snd_of_ne hw, zero_mul]

    have hsum : e + g = algebraMap (AF F) (AE F E) ε := by
      obtain ⟨a, ha⟩ := exists_eq_algebraMap_of_cA_eq hσ (z := e + g)
        (by rw [map_add, hg, cA_cA hσ, add_comm])
      have himg : adeleEquiv F E (e + g) = adeleMap F E a := by rw [ha, adeleEquiv_algebraMap]
      have hgP : (adeleEquiv F E g).2 P = 0 := by
        have h := congrArg (fun c : 𝔸[E] ↦ c.2 P) (congrArg (adeleEquiv F E) hprod)
        rw [map_mul, adele_snd_mul, heP, idemAt_snd_self, one_mul, map_zero] at h
        exact h
      have hav : a.2 v = 1 := by
        have h := congrArg (fun c : 𝔸[E] ↦ c.2 P) himg
        rw [map_add, adele_snd_add, heP, idemAt_snd_self, hgP, add_zero, adeleMap_snd_apply] at h
        have h' : completionMap (below F P) P (a.2 (below F P)) = completionMap (below F P) P 1 := by
          rw [← h, map_one]
        exact (completionMap _ _).injective h'
      rw [ha]
      congr 1
      apply adeleMap_injective (K := F) (L := E)
      refine Prod.ext ?_ (FiniteAdeleRing.ext (K := E) fun w ↦ ?_)
      · rw [← himg, adeleMap_fst_of_isPlaceIdem hε]
        rw [map_add, adele_fst_add, heP, hgfst, idemAt_fst, add_zero]
      · change (adeleMap F E a).2 w = (adeleMap F E ε).2 w
        rw [adeleMap_snd_of_isPlaceIdem hε]
        split_ifs with hw
        · rw [adeleMap_snd_apply]
          have : a.2 (below F w) = 1 := by rw [hw]; exact hav
          rw [this, map_one]
        · rw [← himg]
          rw [map_add, adele_snd_add]
          have hwP : w ≠ P := fun h ↦ hw (h ▸ hv.symm)
          rw [heP, idemAt_snd_of_ne hwP, hgsnd w hw, add_zero]
    exact ⟨e + g, Or.inl ⟨⟨⟨he2, hprod, v, ε, hε, hsum⟩, hchar⟩, rfl⟩⟩
  ·
    push_neg at hB
    refine ⟨e, Or.inr ⟨rfl, ⟨v, ε, hε, ?_⟩, hchar⟩⟩
    apply adeleEquiv_injective
    rw [heP, adeleEquiv_algebraMap]
    refine Prod.ext (by rw [idemAt_fst, adeleMap_fst_of_isPlaceIdem hε]) (FiniteAdeleRing.ext (K := E) fun w ↦ ?_)
    change (idemAt P).2 w = (adeleMap F E ε).2 w
    rw [adeleMap_snd_of_isPlaceIdem hε]
    by_cases hw : w = P
    · subst hw; rw [idemAt_snd_self, if_pos hv.symm]
    · rw [idemAt_snd_of_ne hw, if_neg (hB w hw)]
end GroundTheory.BlockD.ThmBHecke
