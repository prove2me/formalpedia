-- Prove2me | solution 1 for Formalism.L2.map_psiO_MtIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:00:57.062603+00:00
-- url     : https://prove2.me/submissions/1407e181-e1e2-407a-8c40-e418a2a8e316

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Theorems.hex_d6.hex_1f.Thm_Formalism_L2_NCov_disjoint_part_off
import Theorems.hex_79.hex_45.Thm_Formalism_L2_castMt_mem
import Theorems.hex_92.hex_9d.Thm_Formalism_L2_castMtInv_mem
import Theorems.hex_31.hex_ff.Thm_Formalism_L2_psiO_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_20.hex_ae.Thm_Formalism_L2_castMt_castMtInv
import Theorems.hex_b3.hex_56.Thm_Formalism_L2_finrank_V
import Theorems.hex_ce.hex_88.Thm_Formalism_L2_gens_hypsTw
import Theorems.hex_3e.hex_9d.Thm_Formalism_L2_locPl_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hstd : HeckeStdTw T.B) {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc}
    (h : i ∈ D.nd.locs j w) :
    haveI := RingHomInvPair.of_ringEquiv (T.phO j w i h)
    (D.nd.MtIn i).map (psiO T h) = NCov.latPart (heckeAlg T.B j w) (latC T.B j w) (T.mx j w i) := by
  haveI := RingHomInvPair.of_ringEquiv (T.phO j w i h)
  obtain ⟨e1, -⟩ := (D.nd.locs_mem j w i).1 h
  have h1 : 1 ≤ j := e1 ▸ (D.nd.j_range i).1
  have h2 : j ≤ D.R.m := e1 ▸ (D.nd.j_range i).2
  obtain ⟨hfd, -⟩ := finrank_V T.B j w
  haveI := hfd
  obtain ⟨hS, -, -⟩ := gens_hypsTw T.B hstd h1 h2 (locPl_of_mem D h)
  have hinj := IsFractionRing.injective (T.B.Oc j w) (FractionRing (T.B.Oc j w))
  have hdisj := NCov.disjoint_part_off hinj hS (T.mx j w i)
  set gi := {x | D.what₂.jMt (D.nd.mu i) (D.nd.j i) x ∈ (D.what₂.MtLat (D.nd.mu i) (D.nd.j i)).gen}
  have hIn : D.nd.MtIn i = Submodule.span (D.nd.O i) (D.nd.prMt i '' gi) := (D.nd.prMt_lat i).symm
  rw [hIn, Submodule.map_span]
  set L' := Submodule.span (T.B.Oc j w) (psiO T h '' (D.nd.prMt i '' gi))
  set P := (NCov.part (heckeAlg T.B j w) (T.mx j w i)).restrictScalars (T.B.Oc j w)
  set Q := (NCov.off (heckeAlg T.B j w) (T.mx j w i)).restrictScalars (T.B.Oc j w)
  have hL'P : L' ≤ P := Submodule.span_le.2 <| by
    rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    exact (T.Psi_range j w i h _).2 ⟨_, rfl⟩
  have hL'lat : L' ≤ latC T.B j w ⊔ Q := Submodule.span_le.2 <| by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have e : psiO T h (D.nd.prMt i x) = T.B.iV j w (castMt D h x) +
        (T.Psi j w i h (D.nd.prMt i x) - T.B.iV j w (castMt D h x)) := by
      rw [psiO_apply]; abel
    rw [e]
    refine Submodule.add_mem_sup (Submodule.subset_span ⟨castMt D h x, (castMt_mem h x).2 hx, rfl⟩) ?_
    exact T.Psi_pr j w i h x
  have hlat : latC T.B j w ≤ L' ⊔ Q := Submodule.span_le.2 <| by
    rintro _ ⟨y, hy, rfl⟩
    have e : T.B.iV j w y = psiO T h (D.nd.prMt i (castMtInv D h y)) -
        (T.Psi j w i h (D.nd.prMt i (castMtInv D h y)) - T.B.iV j w (castMt D h (castMtInv D h y))) := by
      rw [castMt_castMtInv, psiO_apply]; abel
    rw [e]
    refine Submodule.sub_mem_sup (Submodule.subset_span ⟨_, ⟨castMtInv D h y, (castMtInv_mem h y).2 hy, rfl⟩, rfl⟩) ?_
    exact T.Psi_pr j w i h _
  have hPQ : Q ⊓ P = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    exact (Submodule.mem_bot _).2 (Submodule.disjoint_def.1 hdisj z hz.2 hz.1)
  apply le_antisymm
  · exact le_inf hL'P hL'lat
  · calc NCov.latPart (heckeAlg T.B j w) (latC T.B j w) (T.mx j w i) = P ⊓ (latC T.B j w ⊔ Q) := rfl
      _ ≤ P ⊓ (L' ⊔ Q) := inf_le_inf_left _ (sup_le hlat le_sup_right)
      _ = L' ⊔ Q ⊓ P := by rw [inf_comm, sup_inf_assoc_of_le Q hL'P]
      _ = L' := by rw [hPQ, sup_bot_eq]
end Formalism.L2
