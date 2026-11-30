-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.nt_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:04:21.080118+00:00
-- url     : https://prove2.me/submissions/f847ab64-4091-4b35-857c-509c215faa7b

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_9f.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_nt_scal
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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (tv : ℕ) (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1))
    (he : IsEdge p (G.P.n' v) G.P.r e)
    (z : MvPolynomial (Fin (G.P.n' v) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) G.Kf)
    (hz : z ∈ piLattice₂ G v tv Slot.ball e.src) :
    ((p : G.Kf) ^ G.P.ArV v) • z ∈ piLattice₂ G v tv Slot.dual e.tgt := by
  obtain ⟨n, hn, rfl⟩ := hz
  have hn2 : n ∈ Re p (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) e :=
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hn.2 e) ⟨he, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hn2
  refine ⟨((p : G.Kf) ^ G.P.ArV v) • ((algebraMap G.O G.Kf G.P.w ^ (-Ar G.P.r (G.P.lam0 v))) • x), ?_, rfl⟩
  intro φ hφ
  have hφ2 : φ ∈ Re' p (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) e :=
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hφ.2 e) ⟨he, rfl⟩
  obtain ⟨ψ, hψ, rfl⟩ := hφ2
  have e2 : ((algebraMap G.O G.Kf G.P.w ^ (-Ar G.P.r (G.P.lam0 v))) • ψ)
      (((p : G.Kf) ^ G.P.ArV v) • ((algebraMap G.O G.Kf G.P.w ^ (-Ar G.P.r (G.P.lam0 v))) • x)) = ψ x := by
    rw [LinearMap.smul_apply, map_smul, map_smul, smul_smul, smul_smul]
    unfold Places.ArV
    rw [mul_assoc, nt_scal G v, one_smul]
  have e3 := hψ x hx
  rw [← e2] at e3
  exact e3
end Formalism.MainNotions.G.LatticeSystems
