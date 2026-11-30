-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.tb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:32:51.361611+00:00
-- url     : https://prove2.me/submissions/bd16a00b-d04a-43b6-b30d-c976131fff68

import Definitions.hex_60.hex_e2.Def_Formalism_WachLatticeTwists_HodgeTateChains_InvariantsCohomologyData
import Definitions.hex_0f.hex_09.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InverseOperatorFromInjectivity
import Definitions.hex_ca.hex_79.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_Imports
import Theorems.hex_12.hex_bc.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_aCount
import Theorems.hex_9c.hex_dc.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_cTBTable
import Theorems.hex_01.hex_8c.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_index_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatTB := by
  intro ℓ _ s m e d U D hd ⟨c1, c2, c3, c4, c5, c6, c7⟩ ⟨e1, e2, e3⟩ hdR hLL hH2 hK3 hF3 hR ⟨hcr, hcf⟩
  have hℓ : ℓ.Prime := Fact.out
  have hle := (cTBTable ℓ hℓ s m e (padicValNat ℓ d) U).2
  generalize cTB ℓ s m e (padicValNat ℓ d) U = N at hle ⊢
  generalize cLL ℓ m U 0 ((e : ℤ) + 1) (ℓ ^ (m - s)) = c at hle hLL
  unfold TBData.tateDualityKillsH2 at hH2
  generalize s + padicValNat ℓ (e + 1) = t at hle hH2
  obtain ⟨z, hz⟩ := (e1 (((ℓ : ℤ_[ℓ]) ^ t) • D.f1 D.y)).1 (by rw [map_smul]; exact hH2 _)
  have h1 : ((ℓ : ℤ_[ℓ]) ^ c) • D.iY D.y = 0 := hLL _ hdR
  have h2 : D.qL (((ℓ : ℤ_[ℓ]) ^ c) • D.iZ z) = 0 := by
    rw [map_smul, c2, hz, map_smul, c1, smul_comm, ← map_smul, h1, map_zero, smul_zero]
  obtain ⟨w, hw⟩ := (e2 _).1 h2
  have h3 : D.bW w = ((ℓ : ℤ_[ℓ]) ^ c) • D.ex (D.jZ z) := by rw [← c4, hw, map_smul, c3]
  obtain ⟨x, hx⟩ := (e3 (((ℓ : ℤ_[ℓ]) ^ cPrime ℓ s e) • w)).1 (by rw [map_smul]; exact hK3 _)
  have h4 : ((ℓ : ℤ_[ℓ]) ^ (cPrime ℓ s e + 1 + s + ceilE ℓ e)) • D.bW w ∈ D.La0 := by
    have h := hF3 x
    rw [hx, map_smul, smul_smul, ← pow_add] at h
    have hexp : cPrime ℓ s e + 1 + s + ceilE ℓ e = 1 + s + ceilE ℓ e + cPrime ℓ s e := by ring
    rw [hexp]; exact h
  obtain ⟨z1, hz1⟩ := hR (D.bW w) _ (aTB ℓ s e) h4 ((aCount ℓ hℓ s e).2.1).symm
  have h5 : D.ex (((ℓ : ℤ_[ℓ]) ^ (aTB ℓ s e + c)) • D.jZ z - D.jW z1) = 0 := by
    rw [map_sub, map_smul, ← hz1, h3, smul_smul, ← pow_add, sub_self]
  have h6 := hcf _ h5
  have h6' : D.pr (((ℓ : ℤ_[ℓ]) ^ (aTB ℓ s e + c)) • D.jZ z - D.jW z1)
      = ((ℓ : ℤ_[ℓ]) ^ (aTB ℓ s e + c + t)) • D.res D.yK := by
    rw [map_sub, c5, sub_zero, map_smul, ← c6, hz, map_smul, ← c7, smul_smul, ← pow_add]
  rw [h6', map_smul, hcr, smul_comm] at h6
  have h8 := index_smul_mem D.HfK d hd _ h6
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  have h9 : ((ℓ : ℤ_[ℓ]) ^ N) • D.yK
      = ((ℓ : ℤ_[ℓ]) ^ j) • (((ℓ : ℤ_[ℓ]) ^ padicValNat ℓ d) • (((ℓ : ℤ_[ℓ]) ^ (aTB ℓ s e + c + t)) • D.yK)) := by
    rw [smul_smul, smul_smul, ← pow_add, ← pow_add, hj]
    congr 2
    ring
  rw [h9]
  exact D.HfK.smul_mem _ h8
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
