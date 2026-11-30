-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:04.377424+00:00
-- url     : https://prove2.me/submissions/ac9e83a2-2f99-43ac-bf0a-b30b8b5b847b

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Theorems.hex_ee.hex_a6.Thm_LateralTheory_CohomologicalPurity_Cl_off_map
import Theorems.hex_96.hex_4f.Thm_LateralTheory_CohomologicalPurity_Cl_unit_B
import Theorems.hex_fd.hex_f0.Thm_LateralTheory_CohomologicalPurity_Cl_span_comp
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
attribute [instance] Frame.cr
variable {d q : ℕ}
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution [NeZero q] (hT : IsThom d (thom d)) (hC : LeafCmp) {P : SP d} (hq : IsUnit (q : Γ(P.X, ⊤))) (F F₀ : Frame P)
    (h₀ : IsOpenImmersion F₀.w) (y) (hy : F.w y ∈ Set.range F₀.w) :
    ∃ (t : Pc (off F.B F.I)) (u : t.Y ⟶ Spec (CommRingCat.of F₀.B)) (h : t.V ≤ u ⁻¹ᵁ off F₀.B F₀.I),
      t.j ≫ F.w = u ≫ F₀.w ∧ y ∈ Set.range t.j ∧
      t.res q _ _ (F.th q) = Hs.pull q (opnMap u t.V _ h) _ _ (F₀.th q) := by
  obtain ⟨C, _, φ, ψ, M, ho, hyr, e, hI, hM, hx⟩ := hC d P F F₀ h₀ y hy
  obtain ⟨h1, h2, -, -⟩ := hT q
  have hB := unit_B hq F.w
  have a1 : Ideal.span (Set.range (φ ∘ F.x)) = F.I.map φ := by rw [span_comp, F.hx]
  have a2 : Ideal.span (Set.range (ψ ∘ F₀.x)) = F.I.map φ := by rw [span_comp, F₀.hx, hI]
  refine ⟨⟨_, _, ho, off C (F.I.map φ), off_map φ F.I⟩, Spec.map (CommRingCat.ofHom ψ),
    (hI ▸ off_map ψ F₀.I).le, e, hyr, ?_⟩
  refine (h1 _ _ φ _ _ _ _ a1 _ hB).trans (Eq.trans ?_ (h1 _ _ ψ _ _ _ _ a2 _ (unit_B hq F₀.w)).symm)
  have := h2 C _ (ψ ∘ F₀.x) M a2 (hx ▸ a1) (by simpa using hB.map φ) hM
  rw [← this]
  congr 1
end LateralTheory.CohomologicalPurity.Cl
