-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.mapsTo_je_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:54:24.436103+00:00
-- url     : https://prove2.me/submissions/78c79110-a739-4c7f-a9e0-aa4ef8ccdc01

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_f9.hex_2b.Thm_Formalism_MainNotions_G_LatticeSystems_nt_map_inv
import Theorems.hex_b0.hex_a3.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_nt_map_inv__589a6d1dcd10
import Theorems.hex_e2.hex_2f.Thm_Formalism_MainNotions_G_LatticeSystems_nt_edge_map
import Theorems.hex_9a.hex_aa.Thm_Formalism_MainNotions_G_LatticeSystems_je_H_ext
import Theorems.hex_a5.hex_3d.Thm_Formalism_MainNotions_G_LatticeSystems_je_HL
import Theorems.hex_89.hex_48.Thm_Formalism_MainNotions_G_LatticeSystems_je_HLe
import Theorems.hex_dd.hex_5e.Thm_Formalism_MainNotions_G_LatticeSystems_je_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (tv : ℕ) (s : Slot) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (Lv : Lat G v) (hLv : IsLattice (G.P.W v) Lv) (z : Pol G v) (hz : z ∈ piLattice₂ G v tv s Lv) :
    je_loc G v A z ∈ piLattice₂ G v tv s (Lv.map (nt_phi (G.P.W v) A)) := by
  cases s with
  | base => exact je_H_ext G v A Lv hLv z hz
  | ball =>
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨je_locV G v A x, ?_, rfl⟩
    obtain ⟨h1, h2⟩ := hx
    refine ⟨je_scale _ _ _ (je_locV G v A) (fun y hy => je_HL G v A Lv hLv y hy) x h1, ?_⟩
    refine (Submodule.mem_iInf _).2 fun e' => (Submodule.mem_iInf _).2 ?_
    rintro ⟨he', hs'⟩
    have he : IsEdge p (G.P.n' v) G.P.r (⟨e'.src.map (nt_phi (G.P.W v) A⁻¹), e'.tgt.map (nt_phi (G.P.W v) A⁻¹)⟩ :
        Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) := nt_edge_map p _ _ A⁻¹ e'.src e'.tgt he'
    have hsrc : e'.src.map (nt_phi (G.P.W v) A⁻¹) = Lv := by rw [hs']; exact nt_map_inv A Lv
    have hx2 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h2 _) ⟨he, hsrc⟩
    unfold Re at hx2 ⊢
    have h3 := je_scale _ _ _ (je_locV G v A) (fun y hy => je_HLe G v A _ _ he y hy) x hx2
    rw [nt_map_inv', nt_map_inv'] at h3
    exact h3
  | dual =>
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨je_locV G v A x, ?_, rfl⟩
    intro φ hφ
    obtain ⟨h1, h2⟩ := hφ
    refine hx ((je_locV G v A).dualMap φ) ⟨?_, ?_⟩
    · refine je_scale _ _ _ (je_locV G v A).dualMap (fun ψ hψ => ?_) φ h1
      intro y hy
      exact hψ _ (je_HL G v A Lv hLv y hy)
    · refine (Submodule.mem_iInf _).2 fun e => (Submodule.mem_iInf _).2 ?_
      rintro ⟨he, ht⟩
      have he' : IsEdge p (G.P.n' v) G.P.r (⟨e.src.map (nt_phi (G.P.W v) A), e.tgt.map (nt_phi (G.P.W v) A)⟩ :
          Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) := nt_edge_map p _ _ A e.src e.tgt he
      have htg : e.tgt.map (nt_phi (G.P.W v) A) = Lv.map (nt_phi (G.P.W v) A) := by rw [ht]
      have hφ2 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h2 _) ⟨he', htg⟩
      unfold Re' at hφ2 ⊢
      refine je_scale _ _ _ (je_locV G v A).dualMap (fun ψ hψ => ?_) φ hφ2
      intro y hy
      exact hψ _ (je_HLe G v A e.src e.tgt he y hy)
end Formalism.MainNotions.G.LatticeSystems
