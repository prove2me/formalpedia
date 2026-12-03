-- Prove2me | solution 1 for Formalism.L2.G.Model.yv_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:12:18.264735+00:00
-- url     : https://prove2.me/submissions/17d8414e-2aa0-4e1b-a08c-46e3a35dc97b

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
import Definitions.hex_fc.hex_4f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LEhwLemmas
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Theorems.hex_9c.hex_b5.Thm_Formalism_MainNotions_G_LatticeSystems_nt_equiv
import Theorems.hex_a2.hex_77.Thm_Formalism_MainNotions_G_LatticeSystems_nt_tenV_smulK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV)
    (Φ : ∀ u, Submodule (G.P.W u) (Fin (G.P.m + 1) → G.P.Qq u) →
      Submodule G.O (MvPolynomial (Fin (G.P.n' u) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) G.Kf))
    (hloc : ∀ e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1), IsEdge p (G.P.n' v) G.P.r e →
      ∀ z ∈ Φ v e.src, ((p : G.Kf) ^ G.P.ArV v) • z ∈ Φ v e.tgt) :
    ∀ x ∈ G.funMod (G.P.sys Φ), G.yv v x ∈ G.funMod (G.P.sys Φ) := by
  classical
  intro x hx
  unfold GAtP.funMod at hx ⊢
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
  refine ⟨⟨?_, ?_⟩, nt_equiv G v i _ hC⟩
  · refine (Submodule.mem_iInf _).2 fun L => (Submodule.mem_iInf _).2 fun hL => ?_
    change Level.yv (P := G.P) v (x i) L ∈ G.P.sys Φ L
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
      exact hloc ⟨L'', L v⟩ hE z hz
    · intro u hu
      rw [hne L L'' u hu]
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
end Formalism.L2.G.Model
