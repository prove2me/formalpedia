-- Prove2me | solution 1 for GlobalTheory.ParabolicCoord.isCompact_coord_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:49:28.415721+00:00
-- url     : https://prove2.me/submissions/ddde69c3-b4a1-461d-b54a-8c16a42dd9af

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_de.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientFubini

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.ParabolicCoord
namespace GlobalTheory.ParabolicCoord
theorem _root_.solution {G T : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T]
    [SecondCountableTopology T] [T2Space T]
    (Q : Subgroup G) (m : T →* G) (hQ : IsClosed (Q : Set G)) (hm : Continuous m)
    (hinj : ∀ t, m t ∈ Q → t = 1) (hP : IsClosed {x : G | ∃ q ∈ Q, ∃ t, x = q * m t})
    (D : Set G) (hD : IsCompact D) :
    IsCompact {p : T × Q | (p.2 : G) * (m p.1)⁻¹ ∈ D} := by
  let Pset := coordSet Q m
  change IsClosed (coordSet Q m) at hP
  haveI : SecondCountableTopology Q := TopologicalSpace.Subtype.secondCountableTopology (Q : Set G)
  haveI : LocallyCompactSpace Q := hQ.locallyCompactSpace
  haveI : SigmaCompactSpace Q := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaCompactSpace T := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : LocallyCompactSpace Pset := hP.locallyCompactSpace
  haveI : BaireSpace Pset := BaireSpace.of_t2Space_locallyCompactSpace
  letI := coordAct Q m
  haveI : ContinuousSMul (Q × T) Pset := by
    refine ⟨continuous_induced_rng.2 ?_⟩
    show Continuous fun z : (Q × T) × Pset => (z.1.1 : G) * (z.2 : G) * (m z.1.2)⁻¹
    fun_prop
  let o : Pset := ⟨1, 1, Q.one_mem, 1, by simp⟩
  have hact : ∀ g : Q × T, ((g • o : Pset) : G) = (g.1 : G) * (m g.2)⁻¹ := fun g => by
    show (g.1 : G) * 1 * (m g.2)⁻¹ = _; simp
  have hsurj : ∀ x : Pset, ∃ g : Q × T, g • o = x := by
    intro x
    obtain ⟨q, hq, t, ht⟩ := x.2
    exact ⟨(⟨q, hq⟩, t⁻¹), Subtype.ext (by rw [hact, ht]; simp)⟩
  haveI : MulAction.IsPretransitive (Q × T) Pset := ⟨fun x y => by
    obtain ⟨g, rfl⟩ := hsurj x
    obtain ⟨h, rfl⟩ := hsurj y
    exact ⟨h * g⁻¹, by rw [smul_smul, inv_mul_cancel_right]⟩⟩
  have hO : IsOpenMap fun g : Q × T => g • o := isOpenMap_smul_of_sigmaCompact o
  have hinj' : Function.Injective fun g : Q × T => g • o := by
    intro g h hgh
    have e : (g.1 : G) * (m g.2)⁻¹ = (h.1 : G) * (m h.2)⁻¹ := by
      rw [← hact, ← hact]; exact congrArg Subtype.val hgh
    have h2 : m (g.2 * h.2⁻¹) ∈ Q := by
      have : m (g.2 * h.2⁻¹) = ((h.1 : G))⁻¹ * g.1 := by
        rw [map_mul, map_inv]
        calc m g.2 * (m h.2)⁻¹ = (m h.2)⁻¹ * m g.2 := by
                rw [← map_inv, ← map_mul, ← map_mul, mul_comm]
          _ = _ := by
                have := congrArg (fun x => ((h.1 : G))⁻¹ * x * m g.2) e
                rw [show ((h.1 : G))⁻¹ * ((g.1 : G) * (m g.2)⁻¹) * m g.2 = ((h.1 : G))⁻¹ * g.1 by group,
                  show ((h.1 : G))⁻¹ * ((h.1 : G) * (m h.2)⁻¹) * m g.2 = (m h.2)⁻¹ * m g.2 by group]
                  at this
                exact this.symm
      rw [this]; exact Q.mul_mem (Q.inv_mem h.1.2) g.1.2
    have ht : g.2 = h.2 := by
      have := hinj _ h2; rwa [mul_inv_eq_one] at this
    have hq : g.1 = h.1 := by
      apply Subtype.ext; rw [ht] at e; simpa using e
    exact Prod.ext hq ht
  have hcont : Continuous fun g : Q × T => g • o := continuous_id.smul continuous_const
  let e : (Q × T) ≃ₜ Pset :=
    (Equiv.ofBijective _ ⟨hinj', fun x => hsurj x⟩).toHomeomorphOfContinuousOpen hcont hO
  have hemb : Topology.IsClosedEmbedding (Subtype.val : Pset → G) := hP.isClosedEmbedding_subtypeVal
  have h1 : IsCompact ((Subtype.val : Pset → G) ⁻¹' D) := hemb.isCompact_preimage hD
  have h2 : IsCompact (e ⁻¹' ((Subtype.val : Pset → G) ⁻¹' D)) := e.isCompact_preimage.2 h1
  have h3 := h2.image (continuous_swap)
  convert h3 using 1
  ext ⟨t, q⟩
  simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage, Prod.exists, Prod.swap_prod_mk]
  constructor
  · intro h; exact ⟨q, t, by
      show ((e (q, t) : Pset) : G) ∈ D
      show (((q, t) : Q × T) • o : Pset).1 ∈ D
      rw [hact]; exact h, rfl⟩
  · rintro ⟨a, b, hab, hh⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    have : (((a, b) : Q × T) • o : Pset).1 ∈ D := hab
    rwa [hact] at this
end GlobalTheory.ParabolicCoord
