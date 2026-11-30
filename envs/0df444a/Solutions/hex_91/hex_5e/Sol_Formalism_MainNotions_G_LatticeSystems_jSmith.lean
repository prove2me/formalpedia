-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jSmith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:49:34.613903+00:00
-- url     : https://prove2.me/submissions/63c12e2a-7ecc-4b0f-899a-41a89ef12231

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_69.hex_29.Thm_Formalism_MainNotions_G_LatticeSystems_kp_p_ne_zero
import Theorems.hex_8d.hex_69.Thm_Formalism_MainNotions_G_LatticeSystems_ch_w_ne_zero
import Theorems.hex_a6.hex_d0.Thm_Formalism_MainNotions_G_LatticeSystems_ch_locChain
import Theorems.hex_cf.hex_22.Thm_Formalism_MainNotions_G_LatticeSystems_local_lattice_chain_of_local
import Theorems.hex_63.hex_d8.Thm_Formalism_MainNotions_G_LatticeSystems_restLocD
import Theorems.hex_b1.hex_09.Thm_Formalism_MainNotions_G_LatticeSystems_jm_core
import Theorems.hex_18.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_jm_HL_basis
import Theorems.hex_5d.hex_a0.Thm_Formalism_MainNotions_G_LatticeSystems_jm_Re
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (tv Dd cStar : ℕ) (κ : ℝ)
    (h : LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v) (G.P.σ v)
      G.P.w G.P.r (G.P.lam0 v) tv Dd κ cStar) : JSmith G v tv Dd cStar κ := by
  intro Lv hLv
  obtain ⟨K, e, F, he, hFN, hFo, n, hn, u, M, hu⟩ := h.2 Lv hLv
  have := (G.P.setting v).frac_O
  obtain ⟨I, hI, b0, hb0⟩ := jm_HL_basis G v Lv hLv
  obtain ⟨-, c2, -, c4⟩ := ch_locChain G v tv (local_lattice_chain_of_local G v tv (restLocD G v)) Lv hLv
  have hPH : predual (Ntgt (O := G.O) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) tv Lv) ≤
      Submodule.span G.O (Set.range b0) := by
    rw [← hb0]
    intro x hx
    exact c2 ⟨x, hx, rfl⟩
  have hHP : ∀ x ∈ Submodule.span G.O (Set.range b0), G.P.w ^ tv • x ∈
      predual (Ntgt (O := G.O) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) tv Lv) := by
    rw [← hb0]
    intro x hx
    obtain ⟨y, hy, hyx⟩ := c4 _ hx
    have : y = G.P.w ^ tv • x := Subtype.ext hyx
    rw [← this]
    exact hy
  have hf : ∀ k, ((p : G.Kf) ^ G.P.ArV v) • F k ∈
      predual (Ntgt (O := G.O) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) tv Lv) := by
    intro k
    have h1 : F k ∈ Re (O := G.O) p (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) (e k) :=
      (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hFN k).2 (e k)) ⟨(he k).1, rfl⟩
    have h2 := jm_Re G v tv (e k) (he k).1 (F k) h1
    rwa [(he k).2] at h2
  have hw : G.P.w ^ tv ≠ 0 := by
    apply pow_ne_zero
    intro h0
    exact ch_w_ne_zero G v (by rw [h0, map_zero])
  have hq : (p : G.O) ^ Dd ≠ 0 := by
    apply pow_ne_zero
    intro h0
    exact kp_p_ne_zero G v (by rw [h0, map_zero])
  obtain ⟨b, bad, hb1, hb2, hb3⟩ := jm_core b0 (G.P.w ^ tv) hw _ hPH hHP
    (Ntgt (O := G.O) p (G.P.n' v) (G.P.ι v) (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) tv Lv)
    (fun φ hφ x hx => hx φ hφ) (fun k => ((p : G.Kf) ^ G.P.ArV v) • F k) hf ((p : G.O) ^ Dd) hq u M hu
  refine ⟨K, fun k => (e k).src, fun k => (F k : Pol G v), fun a => (b a : Pol G v), bad, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have := (he k).1
    rw [← (he k).2]
    exact this
  · intro k
    exact ⟨F k, hFN k, rfl⟩
  · intro k L' hE' hne
    have h3 := hFo k ⟨(e k).src, L'⟩ hE' rfl (by
      intro h0
      apply hne
      rw [← (he k).2, ← h0])
    obtain ⟨y, hy, hyF⟩ := h3
    refine ⟨((((p : G.Kf) ^ G.P.ArV v) • y : Vsp G.Kf (G.P.lam0 v)) : Pol G v),
      ⟨_, jm_Re G v tv ⟨(e k).src, L'⟩ hE' y hy, rfl⟩, ?_⟩
    have hyF' : (F k : Pol G v) = (algebraMap G.O G.Kf G.P.w ^ (cStar : ℤ)) • (y : Pol G v) := by
      rw [← hyF]; rfl
    show G.P.w ^ cStar • (((p : G.Kf) ^ G.P.ArV v) • (y : Pol G v)) = ((p : G.Kf) ^ G.P.ArV v) • (F k : Pol G v)
    rw [hyF', ← algebraMap_smul G.Kf (G.P.w ^ cStar), map_pow, zpow_natCast, smul_comm]
  · show ofV _ = _
    unfold ofV
    rw [hb1, Submodule.map_span, ← Set.range_comp]
    rfl
  · have h0 : Finset.card (α := Fin (dimV G.Kf (G.P.lam0 v))) bad + n ≤ dimV G.Kf (G.P.lam0 v) := hb2
    have h1 : ((Finset.card (α := Fin (dimV G.Kf (G.P.lam0 v))) bad : ℕ) : ℝ) + n ≤
        (dimV G.Kf (G.P.lam0 v) : ℝ) := by
      exact_mod_cast h0
    linarith
  · intro a ha
    have h1 := Submodule.mem_map_of_mem (f := (Vsp G.Kf (G.P.lam0 v)).subtype.restrictScalars G.O) (hb3 a ha)
    rw [Submodule.map_span, ← Set.range_comp] at h1
    exact h1
end Formalism.MainNotions.G.LatticeSystems
