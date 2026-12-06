-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirSides.sideOf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:21:29.585383+00:00
-- url     : https://prove2.me/submissions/ac1cc745-171c-48aa-b3e4-b6d19c2022dc

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Definitions.hex_7c.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermIdentity
import Theorems.hex_24.hex_16.Thm_GlobalTheory_CompanionTheory_CMMirror_cont_tInv
import Theorems.hex_04.hex_4a.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_mem_kGL
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_mem_stab
import Theorems.hex_a8.hex_c6.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_tInv
import Theorems.hex_05.hex_ce.Thm_GlobalTheory_CompanionTheory_MirSides_bdet_tInv_of_mem
import Theorems.hex_1c.hex_27.Thm_GlobalTheory_CompanionTheory_MirSides_kap_mem
import Theorems.hex_7a.hex_be.Thm_GlobalTheory_CompanionTheory_MirSides_kap_tInv
import Theorems.hex_29.hex_7b.Thm_GlobalTheory_CompanionTheory_MirSides_lg_inv
import Theorems.hex_9d.hex_d3.Thm_GlobalTheory_CompanionTheory_MirSides_modPow_one_eq
import Theorems.hex_d2.hex_a4.Thm_GlobalTheory_CompanionTheory_MirSides_tInv_dgl
import Theorems.hex_01.hex_09.Thm_GlobalTheory_CompanionTheory_MirSides_tInv_mem_ratGL
import Theorems.hex_70.hex_68.Thm_GlobalTheory_CompanionTheory_MirSides_toIdele_inv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.Reduction IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
end
end GroundTheory.Automorphic.GodementSection
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirSides
open Matrix PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory.CompanionTheory.CMMirror
open scoped NumberField.AdeleRing
open NumberField
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [Group G]
theorem solution : StdGood → BdetLaw → SideOf := by
  intro hS hB G _ _ _ _ K _ k _ _ ι _ _ π Γ i₀ i₁ ω d c η η' l h
  have hG := hS k
  have hmul := (hB k 𝔸[k] (adStd k) hG ι {i₁}).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      { two := h.two
        sq := h.sq
        cont := h.cont
        piK := kap_mem h
        piΓ := h.piΓ
        trans := h.trans _ (Or.inl rfl)
        mem := fun _ => Iff.rfl
        par := h.par
        ht := h.ht
        val := fun p hp => h.val p hp }
  · refine
      { two := h.two
        sq := h.sq
        cont := cont_tInv.comp h.cont
        piK := fun κ hκ => ?_
        piΓ := fun γ hγ => tInv_mem_ratGL _ _ (h.piΓ γ hγ)
        trans := fun g hg => ?_
        mem := fun g => (tInv_mem_stab (π g) {i₁}).symm
        par := h.par'
        ht := h.ht'
        val := fun p hp => ?_ }
    · rw [kap_tInv]
      exact tInv_mem_kGL _ _ (kap_mem h κ hκ)
    · obtain ⟨γ, hγ, e⟩ := h.trans {i₁}ᶜ (Or.inr rfl) (tInv g) (tInv_mem_ratGL _ _ hg)
      refine ⟨γ, hγ, ?_⟩
      have e' := (tInv_mem_stab _ {i₁}).2 e
      rw [map_mul, tInv_tInv, map_inv] at e'
      exact e'
    · have hp' : π p ∈ stab 𝔸[k] ({i₁}ᶜ : Set ι) := hp
      have hb := bdet_tInv_of_mem hmul (π p) hp'
      obtain ⟨v1, v2⟩ := h.val' p hp'
      refine ⟨?_, ?_⟩
      · show c p = ω.toIdele (bdet {i₁} (tInv (π p)))
        rw [hb, toIdele_inv h.sq]
        exact v1
      · show η' p = (adStd k).lg (bdet {i₁} (tInv (π p)))
        rw [hb, lg_inv hG]
        exact v2
  · intro g
    rw [map_mul, tInv_dgl]
    rfl
  · intro g
    rw [map_mul, modPow_mul, modPow_one_eq (Matrix.GeneralLinearGroup.det (π g)), ← h.vall g]
