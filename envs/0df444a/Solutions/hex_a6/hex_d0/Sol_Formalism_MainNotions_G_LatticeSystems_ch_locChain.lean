-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.ch_locChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:44:50.944019+00:00
-- url     : https://prove2.me/submissions/bbeb4c5c-e761-4878-a23a-8498b54a6bd1

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_c1.hex_c1.Thm_Formalism_MainNotions_G_LatticeSystems_ch_w_smul
import Theorems.hex_85.hex_ca.Thm_Formalism_MainNotions_G_LatticeSystems_ch_cancel
import Theorems.hex_44.hex_4e.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_ch_cancel__ce8078b86b01
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (tv : ℕ) (h : LocalLatticeChain G v tv) :
    RestLocChain G v tv := by
  intro Lv hLv
  obtain ⟨ha, hb, hc⟩ := h Lv hLv
  refine ⟨?_, hc, ?_, ?_⟩
  · intro z hz
    have hz' : (⟨z, ha z hz⟩ : Vsp G.Kf (G.P.lam0 v)) ∈
        HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv := hz
    refine ⟨⟨z, ha z hz⟩, ⟨?_, ?_⟩, rfl⟩
    · refine ⟨G.P.w ^ tv • ⟨z, ha z hz⟩, Submodule.smul_mem _ _ hz', ?_⟩
      rw [ch_w_smul]
      exact ch_cancel' G v tv _
    · refine (Submodule.mem_iInf _).2 fun e => (Submodule.mem_iInf _).2 fun he => ?_
      exact hb e he.1 he.2 hz'
  · rintro _ ⟨n, hn, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hn.1
    have hx' : (x : MvPolynomial (Fin (G.P.n' v) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) G.Kf) ∈
        piLattice₂ G v tv Slot.base Lv := hx
    have e1 : G.P.w ^ tv • ((Vsp G.Kf (G.P.lam0 v)).subtype.restrictScalars G.O)
        (((LinearMap.lsmul G.Kf (Vsp G.Kf (G.P.lam0 v))
          (algebraMap G.O G.Kf G.P.w ^ (-(tv : ℤ)))).restrictScalars G.O) x) =
        (x : MvPolynomial (Fin (G.P.n' v) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) G.Kf) := by
      rw [ch_w_smul]
      exact ch_cancel G v tv _
    rw [e1]
    exact hx'
  · intro z hz
    have hz' : (⟨z, ha z hz⟩ : Vsp G.Kf (G.P.lam0 v)) ∈
        HL (O := G.O) (G.P.ι v) (G.P.σ v) (G.P.lam0 v) Lv := hz
    refine ⟨G.P.w ^ tv • ⟨z, ha z hz⟩, ?_, rfl⟩
    intro φ hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ.1
    have e2 : (((LinearMap.lsmul G.Kf (Module.Dual G.Kf (Vsp G.Kf (G.P.lam0 v)))
          (algebraMap G.O G.Kf G.P.w ^ (-(tv : ℤ)))).restrictScalars G.O) ψ)
        (G.P.w ^ tv • (⟨z, ha z hz⟩ : Vsp G.Kf (G.P.lam0 v))) = ψ ⟨z, ha z hz⟩ := by
      rw [ch_w_smul, map_smul]
      show (algebraMap G.O G.Kf G.P.w ^ (tv : ℤ)) • ((algebraMap G.O G.Kf G.P.w ^ (-(tv : ℤ))) • ψ ⟨z, ha z hz⟩) = _
      exact ch_cancel G v tv _
    rw [e2]
    exact hψ _ hz'
end Formalism.MainNotions.G.LatticeSystems
