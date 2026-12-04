-- Prove2me | solution 1 for GlobalTheory.Cartier.Presents.ratioField_resPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:52:36.34936+00:00
-- url     : https://prove2.me/submissions/564eb86e-3733-44c4-a66f-394e578b0473

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Theorems.hex_0c.hex_dd.Thm_GlobalTheory_Adelic_LinSys_mem_chartAt
import Theorems.hex_82.hex_cb.Thm_GlobalTheory_Adelic_LinSys_valR_algebraMap
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_7e.hex_af.Thm_GlobalTheory_Adelic_projSys_valR_resPt
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic
open GlobalTheory GlobalTheory.Cartier
open GlobalTheory.Cartier.Presents
open CartierDiv
variable {k : Type} [Field k] {S : LinSys k} [IsIntegral S.Y] [Algebra k S.Y.functionField]
  [IsScalarTower k Γ(S.Y, ⊤) S.Y.functionField] {D : CartierDiv S.Y}
  {r : S.L.ι → S.Y.functionFieldˣ} (h : Presents D S.L r)
namespace GlobalTheory.Cartier.Presents
theorem _root_.solution : S.ratioField (resPt (genericPoint S.Y)) =
    (ratioField k h.ratSet).toSubfield.map (S.Y.residue (genericPoint S.Y)).hom := by
  set ρ : S.Y.functionField →+* S.Y.residueField (genericPoint S.Y) :=
    (S.Y.residue (genericPoint S.Y)).hom
  have hi := gen_mem (S.mem_chartAt (ptOf (resPt (genericPoint S.Y))))
  have e₁ (a : k) : S.baseHom (resPt (genericPoint S.Y)) a = ρ (algebraMap k _ a) := by
    rw [← S.valR_algebraMap, projSys.valR_resPt _ ⊤ trivial,
      IsScalarTower.algebraMap_apply k Γ(S.Y, ⊤) S.Y.functionField]
    rfl
  have e₂ (i j : Fin S.N) : S.coords (resPt (genericPoint S.Y)) i /
      S.coords (resPt (genericPoint S.Y)) j = ρ (h.rat (S.b i) / h.rat (S.b j)) := by
    rw [← mul_div_mul_right _ _ (r _).ne_zero, h.rat_mul _ _ hi, h.rat_mul _ _ hi, map_div₀]
    exact congrArg₂ (· / ·) (projSys.valR_resPt _ _ hi _) (projSys.valR_resPt _ _ hi _)
  refine le_antisymm (Subfield.closure_le.2 ?_) (Subfield.gc_map_comap ρ _ _ |>.2
    (Subfield.closure_le.2 ?_))
  · rintro _ (⟨a, rfl⟩ | ⟨i, j, rfl⟩)
    · exact ⟨_, (ratioField k h.ratSet).algebraMap_mem a, (e₁ a).symm⟩
    · refine ⟨_, ?_, (e₂ i j).symm⟩
      by_cases h0 : h.rat (S.b j) = 0
      · rw [h0, div_zero]
        exact (ratioField k h.ratSet).zero_mem
      · exact IntermediateField.subset_adjoin _ _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h0, rfl⟩
  · rintro _ (⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, -, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨a, e₁ a⟩)
    · exact Subfield.subset_closure (Or.inr ⟨i, j, (e₂ i j).symm⟩)
end GlobalTheory.Cartier.Presents
