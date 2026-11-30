-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.nt_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:34:25.123505+00:00
-- url     : https://prove2.me/submissions/5784f30e-e8fc-44e3-bc33-3068ae146b9d

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_48.hex_ee.Thm_Formalism_MainNotions_G_LatticeSystems_nt_local
import Theorems.hex_a2.hex_77.Thm_Formalism_MainNotions_G_LatticeSystems_nt_tenV_smulK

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
theorem _root_.solution (G : GAtP p) (VV : Finset (Fin G.P.nV)) (t : Fin G.P.nV → ℕ)
    (h : ∀ v ∈ VV, RestEquiv G v) : RestNat G VV t := by
  classical
  intro σ v hv x hx
  unfold latSys GAtP.funMod at hx ⊢
  rw [Submodule.mem_pi] at hx ⊢
  intro i hi
  have h0 := hx i hi
  unfold Level.funMod at h0 ⊢
  rw [Submodule.mem_inf, Submodule.mem_inf] at h0 ⊢
  obtain ⟨⟨hA, hB⟩, hC⟩ := h0
  have hA' := fun L hL => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hA L) hL
  have hB' : ∀ L : G.P.Tup, ¬ G.P.IsLatTup L → x i L = 0 :=
    fun L hL => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hB L) hL
  have hne : ∀ (L : G.P.Tup) (L'' : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) (u : Fin G.P.nV),
      u ≠ v → Function.update (β := fun v => Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) L v L'' u = L u :=
    fun L L'' u hu => Function.update_of_ne hu L'' L
  have hself : ∀ (L : G.P.Tup) (L'' : Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)),
      Function.update (β := fun v => Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) L v L'' v = L'' :=
    fun L L'' => Function.update_self v L'' L
  refine ⟨⟨?_, ?_⟩, h v hv i _ hC⟩
  · refine (Submodule.mem_iInf _).2 fun L => (Submodule.mem_iInf _).2 fun hL => ?_
    change Level.yv (P := G.P) v (x i) L ∈
      G.P.sys (fun u => piLattice₂ G u (t u) (Function.update σ v Slot.dual u)) L
    rw [ef_yv_eq, Finset.smul_sum]
    refine Submodule.sum_mem _ fun L'' hL'' => ?_
    have hE : IsEdge p (G.P.n' v) G.P.r ⟨L'', L v⟩ :=
      (Set.Finite.mem_toFinset (ef_places_finite G.P v (L v))).1 hL''
    have hlat : G.P.IsLatTup
        (Function.update (β := fun v => Submodule (G.P.W v) (Fin (G.P.m + 1) → G.P.Qq v)) L v L'') := by
      intro u
      by_cases huv : u = v
      · subst huv
        rw [hself]
        exact hE.1
      · rw [hne L L'' u huv]
        exact hL u
    have hval := hA' _ hlat
    refine nt_tenV_smulK G v _ _ _ ?_ ?_ _ hval
    · intro z hz
      rw [hself] at hz
      have hz2 : z ∈ piLattice₂ G v (t v) (Function.update σ v Slot.ball v) L'' := hz
      rw [Function.update_self] at hz2
      show _ ∈ piLattice₂ G v (t v) (Function.update σ v Slot.dual v) (L v)
      rw [Function.update_self]
      exact nt_local G v (t v) ⟨L'', L v⟩ hE z hz2
    · intro u hu
      rw [hne L L'' u hu]
      show piLattice₂ G u (t u) (Function.update σ v Slot.ball u) (L u) ≤
        piLattice₂ G u (t u) (Function.update σ v Slot.dual u) (L u)
      rw [Function.update_of_ne hu, Function.update_of_ne hu]
  · refine (Submodule.mem_iInf _).2 fun L => (Submodule.mem_iInf _).2 fun hL => ?_
    change Level.yv (P := G.P) v (x i) L = 0
    rw [ef_yv_eq, Finset.sum_eq_zero, smul_zero]
    intro L'' hL''
    have hE : IsEdge p (G.P.n' v) G.P.r ⟨L'', L v⟩ :=
      (Set.Finite.mem_toFinset (ef_places_finite G.P v (L v))).1 hL''
    apply hB'
    intro hlat
    apply hL
    intro u
    by_cases huv : u = v
    · subst huv
      exact hE.2.1
    · have := hlat u
      rw [hne L L'' u huv] at this
      exact this
end Formalism.MainNotions.G.LatticeSystems
