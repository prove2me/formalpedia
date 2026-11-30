-- Prove2me | solution 1 for LateralTheory.E.L_prim_locPf.loc_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:02:08.841252+00:00
-- url     : https://prove2.me/submissions/acbc22e7-dc12-44c7-ab78-c178b3da8f33

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf
namespace LateralTheory.E.L_prim_locPf
theorem _root_.solution {U : Scheme.{0}} (s : Set Γ(U, ⊤)) (hs : Ideal.span s = ⊤) {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop}
    (h : ∀ f ∈ s, ∀ (V : Scheme.{0}) (g : V ⟶ U), IsUnit (g.appTop.hom f) → P V g) : Loc U P := by
  let O : s → U.Opens := fun f => U.basicOpen f.1
  have hO : TopologicalSpace.IsOpenCover O := by
    unfold TopologicalSpace.IsOpenCover
    have h := iSup_basicOpen_of_span_eq_top ⊤ s hs
    show ⨆ f : s, U.basicOpen f.1 = ⊤
    rw [iSup_subtype]
    exact h
  let 𝒰 := U.openCoverOfIsOpenCover O hO
  let S : Sieve U := {
    arrows := fun V g => ∃ f ∈ s, IsUnit (g.appTop.hom f)
    downward_closed := by
      rintro V W g ⟨f, hf, hu⟩ k
      exact ⟨f, hf, (show IsUnit (k.appTop.hom (g.appTop.hom f)) from hu.map _)⟩ }
  have hgen : Sieve.generate (Presieve.ofArrows 𝒰.X 𝒰.f) ≤ S := by
    rintro W g ⟨Y, k, _, ⟨i⟩, rfl⟩
    refine (S.downward_closed ?_ k)
    refine ⟨i.1, i.2, ?_⟩
    have hle : (O i).ι ''ᵁ ⊤ ≤ U.basicOpen i.1 := by simp [O]
    have := (U.toRingedSpace.isUnit_res_basicOpen i.1).map (U.presheaf.map (homOfLE hle).op).hom
    have e : U.presheaf.map (homOfLE (x := (O i).ι ''ᵁ ⊤) (y := ⊤) le_top).op =
        U.presheaf.map (homOfLE (U.basicOpen_le i.1)).op ≫ U.presheaf.map (homOfLE hle).op := by
      rw [← Functor.map_comp]; rfl
    show IsUnit ((O i).ι.appTop.hom i.1)
    rw [Scheme.Opens.ι_appTop, e]
    exact this
  refine ⟨S, Scheme.etaleTopology.superset_covering hgen
    (Scheme.zariskiTopology_le_etaleTopology _ (Scheme.mem_grothendieckTopology_iff.2 ⟨𝒰, Sieve.le_generate _⟩)), ?_⟩
  rintro V g ⟨f, hf, hu⟩
  exact h f hf V g hu
end LateralTheory.E.L_prim_locPf
