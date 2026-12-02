-- Prove2me | solution 1 for LateralTheory.EtaleTrace.torsion_h0_point_of_local_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:43:41.24344+00:00
-- url     : https://prove2.me/submissions/244b35d7-6f8e-4df5-9c6d-1c3530516b7e

import Definitions.hex_a6.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionsDeterminedByPointsOfProper
import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
import Definitions.hex_63.hex_77.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointOfLocalTwist
import Theorems.hex_c4.hex_80.Thm_LateralTheory_EtaleTrace_exists_prim
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_52.hex_80.Thm_LateralTheory_EtaleTrace_base_gives_h0_locally_constant
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.EtaleTrace
namespace LateralTheory.EtaleTrace
theorem _root_.solution (hTw : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.TwLoc) (hC : PtCover) (hZ : TwZero) (hE : EvNat) (hQ : CocEq) : TorsionH0PointGenerated := by
  intro hB l _ k _ _ hl j
  haveI : NeZero (l ^ j) := ⟨(pow_pos (Fact.out : l.Prime).pos j).ne'⟩
  obtain ⟨ζ⟩ := exists_prim l k hl j
  obtain ⟨-, e, he, hα⟩ := base_gives_h0_locally_constant hB (ZMod (l ^ j)) (tw (l ^ j) 0)
  obtain ⟨T1, T2, T3⟩ := hTw (l ^ j) 0

  have hone : one (l ^ j) (sch.obj (S k)) = e _ (twGen 0 ζ) := by
    obtain ⟨α, hαc, hαev⟩ := hα (S k) (twGen 0 ζ)
    have hprop : ∀ (U : Scheme.{0}) (x : Sx (sch.obj (S k)) 0 U) (ξ : Prim (l ^ j) Γ(U, ⊤)),
        ev α.1 0 0 (by simp) U x = resGen 0 ξ := by
      intro U x ξ
      have h1 := hE (ZMod (l ^ j)) (tw (l ^ j) 0) (S k) U α.1 x
      rw [h1, hαev]
      change Sec.res x (Sec.map (resι _ (tw (l ^ j) 0)) (twGen 0 ζ)) = Sec.map (resι _ (tw (l ^ j) 0)) (twGen 0 ξ)
      have h2 : Sec.res x (Sec.map (resι _ (tw (l ^ j) 0)) (twGen 0 ζ)) =
          Sec.map (resι _ (tw (l ^ j) 0)) (Sec.res x (twGen 0 ζ)) := by
        simp only [Sec.res, Sec.map]
        rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, NatTrans.naturality]
      rw [h2]
      exact (congrArg (Sec.map (resι _ (tw (l ^ j) 0))) (T3 U (S k) x ζ)).trans (congrArg (Sec.map (resι _ (tw (l ^ j) 0))) (hZ _ U _ ξ))
    have hex : ∃ c, ∃ α' : CochainComplex.HomComplex.Cocycle _ _ 0, CohomologyClass.mk α' = c ∧
        ∀ (U : Scheme.{0}) (x : Sx (sch.obj (S k)) 0 U) (ξ : Prim (l ^ j) Γ(U, ⊤)),
          ev α'.1 0 0 (by simp) U x = resGen 0 ξ := ⟨_, α, rfl, hprop⟩
    obtain ⟨α', hα'c, hα'ev⟩ := pick_spec hex
    have : α' = α := hQ _ _ (S k) α' α fun U x => by
      obtain ⟨ξ⟩ : Nonempty (Prim (l ^ j) Γ(U, ⊤)) := ⟨ζ.map (Scheme.Hom.appTop x).hom⟩
      rw [hα'ev U x ξ, hprop U x ξ]
    unfold one
    rw [← hα'c, this, hαc]

  have hsec : ∀ s : Sec (tw (l ^ j) 0) (S k), ∃ c : ℕ, s = c • twGen 0 ζ := by
    intro s
    obtain ⟨T, hT, hP⟩ := T1 (S k) ζ s
    obtain ⟨c, hc⟩ := hP (S k) (𝟙 _) (hC k T hT)
    refine ⟨c, ?_⟩
    have hid : Sec.res (𝟙 (S k)) s = s := by simp [Sec.res]
    rw [← hid, hc, hZ _ _ _ ζ]
  refine ⟨fun z => ?_, fun a ha => ?_⟩
  · obtain ⟨s, rfl⟩ := (e _).surjective z
    obtain ⟨c, rfl⟩ := hsec s
    exact ⟨c, by rw [map_nsmul, hone]⟩
  · rw [hone, ← map_nsmul, (e _).map_eq_zero_iff] at ha
    exact T2 (S k) ζ a ha
end LateralTheory.EtaleTrace
