-- Prove2me | solution 1 for GlobalTheory.FitHecke.sep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:42:34.693913+00:00
-- url     : https://prove2.me/submissions/869599be-fa67-480d-ae34-83126306e3a5

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_49.hex_e7.Thm_GlobalTheory_FitHecke_exists_unit_of_cls_ne
import Theorems.hex_89.hex_79.Thm_GlobalTheory_FitHecke_mem_locs_self
import Theorems.hex_cd.hex_0c.Thm_GlobalTheory_FitHecke_splitOut_of_genAt
import Theorems.hex_61.hex_55.Thm_GlobalTheory_FitHecke_commute_gens
import Theorems.hex_92.hex_7d.Thm_GlobalTheory_FitHecke_phO_of_iota
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
variable {D : D7} {M : MtFam D}
namespace GlobalTheory.FitHecke
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hstd : HeckeStd T.B) (i i' : D.nd.Loc) (φ : D.nd.O i ≃+* D.nd.O i')
    (hφ : ∀ z, iotaOC D i z = iotaOC D i' (φ z)) (hj : D.nd.j i = D.nd.j i') (hw : D.nd.w i = D.nd.w i')
    (hne : i ≠ i') (x : D.nd.X i) (x' : D.nd.X i') :
    ∃ (v : PlE D.host) (k : ℕ), SplitOut D.nd i v ∧ SplitOut D.nd i' v ∧ 1 ≤ k ∧ k ≤ D.R.nV ∧
      IsUnit (φ ((D.nd.hT i v k : D.nd.X i → D.nd.O i) x) - (D.nd.hT i' v k : D.nd.X i' → D.nd.O i') x') := by
  have hi := mem_locs_self (D := D) i
  have hi' : i' ∈ D.nd.locs (D.nd.j i) (D.nd.w i) := (D.nd.locs_mem _ _ i').2 ⟨hj.symm, hw.symm⟩
  have hS := commute_gens T hstd (D.nd.w i) (D.nd.j_range i).1 (D.nd.j_range i).2
  have hcls : NCov.cls (T.ptX _ _ i hi x).1 ≠ NCov.cls (T.ptX _ _ i' hi' x').1 := by
    rw [(T.ptX _ _ i hi x).2.1, (T.ptX _ _ i' hi' x').2.1]
    exact fun e => hne (T.mx_inj _ _ hi hi' e)
  obtain ⟨s, ⟨v, k, hg, rfl⟩, hu⟩ := exists_unit_of_cls_ne _ _ hcls
  have e1 := T.ptX_hT _ _ i hi x v k hg
  have e2 := T.ptX_hT _ _ i' hi' x' v k hg
  refine ⟨v, k, splitOut_of_genAt T hi hg, splitOut_of_genAt T hi' hg, hg.2.2.2.2.1, hg.2.2.2.2.2, ?_⟩
  rw [← e1, ← e2, ← phO_of_iota T hi hi' φ hφ, ← map_sub] at hu
  exact (isUnit_map_iff (T.phO _ _ i' hi') _).1 hu
end GlobalTheory.FitHecke
