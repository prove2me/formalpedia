-- Prove2me | solution 1 for UpperTheory.sections_bijective_disjoint_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:39:18.282246+00:00
-- url     : https://prove2.me/submissions/0a69bd15-b65d-487c-b201-e7ce2cb71d4b

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_fd.hex_49.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SlopeTestRemainingChoices
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecSigmaBijectiveStatement
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SectionsBijectiveDisjointCover
import Theorems.hex_5f.hex_cf.Thm_GlobalTheory_EtC_ClsSpec_map_comp
import Theorems.hex_fa.hex_27.Thm_GlobalTheory_T_sec_sigma_res_bijective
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Et
namespace UpperTheory
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (G : Shv R) {Y : Scheme.{0}} {ι : Type} (V : ι → Scheme.{0}) (j : ∀ a, V a ⟶ Y) [∀ a, IsOpenImmersion (j a)],
      (∀ a b, a ≠ b → Disjoint (Set.range (j a)) (Set.range (j b))) → (∀ y : Y, ∃ a, y ∈ Set.range (j a)) → Function.Bijective fun (x : Sec G Y) (a : ι) => Sec.res (j a) x := by
  intro R _ G Y ι V j _ hd hc
  have hop : IsOpenImmersion (Sigma.desc j) :=
    isOpenImmersion_sigmaDesc V j (fun a b hab => hd a b hab)
  have htop : (Sigma.desc j).opensRange = ⊤ := by
    refine top_unique fun y _ => ?_
    obtain ⟨a, z, rfl⟩ := hc y
    refine ⟨(Sigma.ι V a) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
  have hiso : IsIso (Sigma.desc j) := isIso_of_isOpenImmersion_of_opensRange_eq_top _ htop
  have hb : Function.Bijective (fun x : Sec G Y => Sec.res (Sigma.desc j) x) := by
    have h1 : ∀ x : Sec G Y, Sec.res (inv (Sigma.desc j)) (Sec.res (Sigma.desc j) x) = x := by
      intro x
      have := congrArg (fun f => (G.obj.map f.op).hom x) (IsIso.inv_hom_id (Sigma.desc j))
      simpa [Sec.res] using this
    have h2 : ∀ x : Sec G (∐ V), Sec.res (Sigma.desc j) (Sec.res (inv (Sigma.desc j)) x) = x := by
      intro x
      have := congrArg (fun f => (G.obj.map f.op).hom x) (IsIso.hom_inv_id (Sigma.desc j))
      simpa [Sec.res] using this
    exact Function.bijective_iff_has_inverse.2 ⟨_, h1, h2⟩
  have heq : (fun (x : Sec G Y) (a : ι) => Sec.res (j a) x) =
      (fun (b : Sec G (∐ V)) (a : ι) => Sec.res (Sigma.ι V a) b) ∘
        (fun x : Sec G Y => Sec.res (Sigma.desc j) x) := by
    funext x a
    have e : G.obj.map (j a).op = G.obj.map (Sigma.desc j).op ≫ G.obj.map (Sigma.ι V a).op := by
      rw [← Functor.map_comp, ← op_comp, Sigma.ι_desc]
    show (G.obj.map (j a).op).hom x = _
    rw [e]
    rfl
  rw [heq]
  exact (GlobalTheory.T.sec_sigma_res_bijective R G V).comp hb
end UpperTheory
